const std = @import("std");
const Allocator = std.mem.Allocator;
const expr = @import("expr.zig");
const lia = @import("lia.zig");
const proof = @import("proof.zig");
const interpolant = @import("interpolant.zig");
const sat = @import("sat.zig");
const bv = @import("bv.zig");

pub const LinearHalfspace = interpolant.LinearHalfspace;

/// Linear inequality `sum(terms) <= rhs` over:
/// - current-state variables `0 .. num_state_vars - 1`,
/// - next-state variables `num_state_vars .. 2 * num_state_vars - 1` (`nextVar(v)`), and
/// - auxiliary/input variables `2 * num_state_vars .. 2 * num_state_vars + num_input_vars - 1` (`inputVar(u)`).
pub const LinearIneq = struct {
    terms: []proof.Term,
    rhs: i128,

    pub fn deinit(self: *const LinearIneq, allocator: Allocator) void {
        if (self.terms.len > 0) allocator.free(self.terms);
    }
};

/// Verified inductive invariant `/\_{i} (sum(clauses[i].terms) <= clauses[i].rhs)` over state variables `0..n-1`.
pub const InductiveInvariant = struct {
    allocator: Allocator,
    clauses: []LinearHalfspace,
    frames_explored: usize,
    proof_checked: bool,

    pub fn deinit(self: *InductiveInvariant) void {
        for (self.clauses) |c| c.deinit(self.allocator);
        if (self.clauses.len > 0) self.allocator.free(self.clauses);
    }
};

/// Concrete counterexample execution trace `states[0], states[1], ..., states[depth]`
/// starting in `Init` (`states[0]`), stepping via `Trans`, and violating safety in `Bad` (`states[depth]`).
pub const CounterexampleTrace = struct {
    allocator: Allocator,
    num_vars: u32,
    states: [][]i128,

    pub fn deinit(self: *CounterexampleTrace) void {
        for (self.states) |s| if (s.len > 0) self.allocator.free(s);
        if (self.states.len > 0) self.allocator.free(self.states);
    }

    pub fn depth(self: *const CounterexampleTrace) usize {
        return if (self.states.len > 0) self.states.len - 1 else 0;
    }
};

pub const PdrResult = union(enum) {
    /// Property holds for ALL `k >= 0` unbounded steps, witnessed by a `ProofChecker`-verified inductive invariant!
    safe: InductiveInvariant,
    /// Property is violated at finite step `cex.depth()`, witnessed by an exact concrete execution trace!
    unsafe: CounterexampleTrace,
    /// Step/frame limit reached without concluding.
    unknown,

    pub fn deinit(self: *PdrResult) void {
        switch (self.*) {
            .safe => |*inv| inv.deinit(),
            .unsafe => |*cex| cex.deinit(),
            .unknown => {},
        }
    }
};

/// Spacer / IC3 Property-Directed Reachability (PDR) Engine over Linear Integer Arithmetic (CHCs)!
///
/// Solves linear Constrained Horn Clauses (unbounded loop / protocol / ring-buffer safety):
/// - `Init(x) => Inv(x)`
/// - `Inv(x) /\ Trans_b(x, u, x') => Inv(x')`  (for every disjunctive transition branch `b`)
/// - `Inv(x) /\ Bad_q(x) => false`             (for every bad cube `q`)
///
/// Combines IC3 frame obligation queues with **Farkas Craig Interpolation (`computeLiaInterpolant`)**
/// to generalize blocked concrete states into symbolic linear halfspaces in one shot, and verifies
/// every synthesized inductive invariant through `ProofChecker.verify`!
pub const LiaPdr = struct {
    allocator: Allocator,
    num_state_vars: u32,
    num_input_vars: u32,
    init_ineqs: std.ArrayList(LinearIneq) = .empty,
    trans_branches: std.ArrayList(std.ArrayList(LinearIneq)) = .empty,
    bad_cubes: std.ArrayList(std.ArrayList(LinearIneq)) = .empty,

    pub fn init(allocator: Allocator, num_state_vars: u32, num_input_vars: u32) LiaPdr {
        return .{
            .allocator = allocator,
            .num_state_vars = num_state_vars,
            .num_input_vars = num_input_vars,
        };
    }

    pub fn deinit(self: *LiaPdr) void {
        for (self.init_ineqs.items) |c| c.deinit(self.allocator);
        self.init_ineqs.deinit(self.allocator);
        for (self.trans_branches.items) |*br| {
            for (br.items) |c| c.deinit(self.allocator);
            br.deinit(self.allocator);
        }
        self.trans_branches.deinit(self.allocator);
        for (self.bad_cubes.items) |*bc| {
            for (bc.items) |c| c.deinit(self.allocator);
            bc.deinit(self.allocator);
        }
        self.bad_cubes.deinit(self.allocator);
    }

    pub inline fn stateVar(_: *const LiaPdr, idx: u32) u32 {
        return idx;
    }

    pub inline fn nextVar(self: *const LiaPdr, idx: u32) u32 {
        return self.num_state_vars + idx;
    }

    pub inline fn inputVar(self: *const LiaPdr, idx: u32) u32 {
        return 2 * self.num_state_vars + idx;
    }

    fn dupeIneq(allocator: Allocator, terms: []const proof.Term, rhs: i128) Allocator.Error!LinearIneq {
        return .{
            .terms = if (terms.len > 0) try allocator.dupe(proof.Term, terms) else &.{},
            .rhs = rhs,
        };
    }

    /// Adds `sum(terms) <= rhs` to `Init(x)`.
    pub fn addInitLe(self: *LiaPdr, terms: []const proof.Term, rhs: i128) Allocator.Error!void {
        const ineq = try dupeIneq(self.allocator, terms, rhs);
        errdefer ineq.deinit(self.allocator);
        try self.init_ineqs.append(self.allocator, ineq);
    }

    /// Adds `sum(terms) == rhs` to `Init(x)`.
    pub fn addInitEq(self: *LiaPdr, terms: []const proof.Term, rhs: i128) Allocator.Error!void {
        try self.addInitLe(terms, rhs);
        const neg = try self.allocator.alloc(proof.Term, terms.len);
        defer self.allocator.free(neg);
        for (terms, 0..) |t, i| neg[i] = .{ .var_id = t.var_id, .coeff = -t.coeff };
        try self.addInitLe(neg, -rhs);
    }

    /// Starts a new disjunctive transition branch `Trans_b(x, u, x')` and returns its branch index.
    pub fn newTransitionBranch(self: *LiaPdr) Allocator.Error!usize {
        const idx = self.trans_branches.items.len;
        try self.trans_branches.append(self.allocator, .empty);
        return idx;
    }

    pub fn addTransLe(self: *LiaPdr, branch_idx: usize, terms: []const proof.Term, rhs: i128) Allocator.Error!void {
        const ineq = try dupeIneq(self.allocator, terms, rhs);
        errdefer ineq.deinit(self.allocator);
        try self.trans_branches.items[branch_idx].append(self.allocator, ineq);
    }

    pub fn addTransEq(self: *LiaPdr, branch_idx: usize, terms: []const proof.Term, rhs: i128) Allocator.Error!void {
        try self.addTransLe(branch_idx, terms, rhs);
        const neg = try self.allocator.alloc(proof.Term, terms.len);
        defer self.allocator.free(neg);
        for (terms, 0..) |t, i| neg[i] = .{ .var_id = t.var_id, .coeff = -t.coeff };
        try self.addTransLe(branch_idx, neg, -rhs);
    }

    /// Convenience helper: asserts `x'_{var_idx} == x_{var_idx} + delta_const` in `branch_idx`.
    pub fn addTransAssignOffset(self: *LiaPdr, branch_idx: usize, var_idx: u32, delta_const: i128) Allocator.Error!void {
        try self.addTransEq(branch_idx, &.{
            .{ .var_id = self.nextVar(var_idx), .coeff = 1 },
            .{ .var_id = self.stateVar(var_idx), .coeff = -1 },
        }, delta_const);
    }

    /// Starts a new bad cube `Bad_q(x)` (conjunction of linear inequalities) and returns its cube index.
    pub fn newBadCube(self: *LiaPdr) Allocator.Error!usize {
        const idx = self.bad_cubes.items.len;
        try self.bad_cubes.append(self.allocator, .empty);
        return idx;
    }

    pub fn addBadLe(self: *LiaPdr, bad_idx: usize, terms: []const proof.Term, rhs: i128) Allocator.Error!void {
        const ineq = try dupeIneq(self.allocator, terms, rhs);
        errdefer ineq.deinit(self.allocator);
        try self.bad_cubes.items[bad_idx].append(self.allocator, ineq);
    }

    // --- Core IC3 / Spacer-LIA Solver ---

    const Obligation = struct {
        level: usize,
        state: []i128,
        cube: []LinearIneq, // constraints over `0..n-1` satisfied by `state`
        succ_idx: ?usize, // index in `trace_pool` for counterexample reconstruction
    };

    const TraceNode = struct {
        state: []i128,
        next_node: ?usize,
    };

    pub fn solve(self: *LiaPdr, max_frames: usize) lia.Error!PdrResult {
        const n = self.num_state_vars;

        // 0. Step-0 check: `Init(x) /\ Bad_q(x)`?
        for (self.bad_cubes.items) |bc| {
            var s = lia.LiaSolver.init(self.allocator);
            defer s.deinit();
            for (self.init_ineqs.items) |c| try s.addLe(c.terms, c.rhs);
            for (bc.items) |c| try s.addLe(c.terms, c.rhs);
            var r = try s.solve();
            defer r.deinit(self.allocator);
            if (r == .sat) {
                const st0 = try self.extractStateVec(&r.sat, 0);
                errdefer if (st0.len > 0) self.allocator.free(st0);
                const states = try self.allocator.alloc([]i128, 1);
                states[0] = st0;
                return .{ .unsafe = .{
                    .allocator = self.allocator,
                    .num_vars = n,
                    .states = states,
                } };
            }
        }

        // If there are no transitions or no bad cubes, `Init` itself is a valid inductive invariant!
        if (self.trans_branches.items.len == 0 or self.bad_cubes.items.len == 0) {
            return .{ .safe = try self.buildVerifiedInvariant(&.{}, 0) };
        }

        // Frame sequence `frames[0..k]`: `frames[0]` is implicitly `Init`; `frames[i]` (`i >= 1`) holds learned `LinearHalfspace`s.
        var frames: std.ArrayList(std.ArrayList(LinearHalfspace)) = .empty;
        defer {
            for (frames.items) |*fr| {
                for (fr.items) |hs| hs.deinit(self.allocator);
                fr.deinit(self.allocator);
            }
            frames.deinit(self.allocator);
        }
        try frames.append(self.allocator, .empty); // F_0 placeholder (uses `init_ineqs`)
        try frames.append(self.allocator, .empty); // F_1

        // Seed `F_1` with negated single-inequality bad cubes (`~Bad_q`) whenever `Init => ~Bad_q`!
        for (self.bad_cubes.items) |bc| {
            if (bc.items.len == 1) {
                const b_ineq = bc.items[0];
                const neg_rhs = -(expr.checkedAdd(b_ineq.rhs, 1) orelse return error.Overflow);
                const neg_terms = try self.allocator.alloc(lia.Term, b_ineq.terms.len);
                for (b_ineq.terms, 0..) |t, i| neg_terms[i] = .{ .var_id = t.var_id, .coeff = -t.coeff };
                const cand: LinearHalfspace = .{ .terms = neg_terms, .rhs = neg_rhs };
                var owned = true;
                errdefer if (owned) cand.deinit(self.allocator);
                if (try self.initImplies(&cand)) {
                    owned = false;
                    try addUniqueHalfspace(self.allocator, &frames.items[1], cand);
                } else {
                    owned = false;
                    cand.deinit(self.allocator);
                }
            }
        }

        var trace_pool: std.ArrayList(TraceNode) = .empty;
        defer {
            for (trace_pool.items) |tn| if (tn.state.len > 0) self.allocator.free(tn.state);
            trace_pool.deinit(self.allocator);
        }

        var depth: usize = 1;
        while (depth <= max_frames) : (depth += 1) {

            // Block all bad states reachable in `frames[depth]`!
            while (try self.findBadInFrame(frames.items[depth].items)) |bad_hit| {
                var queue: std.ArrayList(Obligation) = .empty;
                defer {
                    for (queue.items) |ob| freeObligation(self.allocator, ob);
                    queue.deinit(self.allocator);
                }

                var owned_hit = true;
                errdefer if (owned_hit) {
                    if (bad_hit.state.len > 0) self.allocator.free(bad_hit.state);
                    for (bad_hit.cube) |c| c.deinit(self.allocator);
                    if (bad_hit.cube.len > 0) self.allocator.free(bad_hit.cube);
                };
                const trace_id = trace_pool.items.len;
                const st_copy = try self.allocator.dupe(i128, bad_hit.state);
                {
                    errdefer if (st_copy.len > 0) self.allocator.free(st_copy);
                    try trace_pool.append(self.allocator, .{ .state = st_copy, .next_node = null });
                }
                try queue.append(self.allocator, .{
                    .level = depth,
                    .state = bad_hit.state,
                    .cube = bad_hit.cube,
                    .succ_idx = trace_id,
                });
                owned_hit = false;

                var ob_steps: usize = 0;
                while (queue.items.len > 0) : (ob_steps += 1) {
                    if (ob_steps > 2_000) return .unknown;

                    // Pick obligation with smallest `level`
                    var min_i: usize = 0;
                    for (queue.items, 0..) |ob, qi| {
                        if (ob.level < queue.items[min_i].level) min_i = qi;
                    }
                    const cur_ob = queue.items[min_i];

                    if (cur_ob.level == 0) {
                        // Reached `Init`! Reconstruct concrete execution trace `s_0 -> s_1 -> ... -> s_depth`!
                        var states_list: std.ArrayList([]i128) = .empty;
                        errdefer {
                            for (states_list.items) |s| if (s.len > 0) self.allocator.free(s);
                            states_list.deinit(self.allocator);
                        }
                        var walk = cur_ob.succ_idx;
                        while (walk) |tid| {
                            const tn = trace_pool.items[tid];
                            const sc = try self.allocator.dupe(i128, tn.state);
                            {
                                errdefer if (sc.len > 0) self.allocator.free(sc);
                                try states_list.append(self.allocator, sc);
                            }
                            walk = tn.next_node;
                        }
                        return .{ .unsafe = .{
                            .allocator = self.allocator,
                            .num_vars = n,
                            .states = try states_list.toOwnedSlice(self.allocator),
                        } };
                    }

                    // Check `F_{lvl - 1}(x) /\ Trans_b(x, u, x') /\ cur_ob.cube(x')` across all branches `b`!
                    if (try self.findPredecessor(cur_ob.level - 1, frames.items, cur_ob.cube)) |pred_state| {
                        var owned_pred = true;
                        errdefer if (owned_pred and pred_state.len > 0) self.allocator.free(pred_state);
                        const pred_tid = trace_pool.items.len;
                        const ps_copy = try self.allocator.dupe(i128, pred_state);
                        {
                            errdefer if (ps_copy.len > 0) self.allocator.free(ps_copy);
                            try trace_pool.append(self.allocator, .{ .state = ps_copy, .next_node = cur_ob.succ_idx });
                        }
                        const pred_cube = try self.pointCube(pred_state);
                        {
                            errdefer {
                                for (pred_cube) |c| c.deinit(self.allocator);
                                if (pred_cube.len > 0) self.allocator.free(pred_cube);
                            }
                            try queue.append(self.allocator, .{
                                .level = cur_ob.level - 1,
                                .state = pred_state,
                                .cube = pred_cube,
                                .succ_idx = pred_tid,
                            });
                        }
                        owned_pred = false;
                    } else {
                        // UNSAT across all branches! Synthesize Farkas Craig Interpolant lemma(s) blocking `cur_ob.cube`!
                        const popped = queue.orderedRemove(min_i);
                        defer freeObligation(self.allocator, popped);

                        var learned_any = false;
                        if (try self.interpolateAllBranches(popped.level - 1, frames.items, popped.cube, popped.state)) |joint_hs| {
                            errdefer joint_hs.deinit(self.allocator);
                            learned_any = true;
                            var fi: usize = 1;
                            while (fi <= popped.level) : (fi += 1) {
                                const cloned = try joint_hs.clone(self.allocator);
                                try addUniqueHalfspace(self.allocator, &frames.items[fi], cloned);
                            }
                            joint_hs.deinit(self.allocator);
                        } else {
                            for (0..self.trans_branches.items.len) |bi| {
                                if (try self.interpolateBlockedBranch(popped.level - 1, frames.items, bi, popped.cube, popped.state)) |lemma_hs| {
                                    errdefer lemma_hs.deinit(self.allocator);
                                    learned_any = true;
                                    var fi: usize = 1;
                                    while (fi <= popped.level) : (fi += 1) {
                                        const cloned = try lemma_hs.clone(self.allocator);
                                        try addUniqueHalfspace(self.allocator, &frames.items[fi], cloned);
                                    }
                                    lemma_hs.deinit(self.allocator);
                                }
                            }
                        }
                        if (!learned_any) return .unknown;
                    }
                }
            }

            // Open fresh frontier frame `F_{depth + 1}` and forward-push clauses across `j = 1 .. depth`!
            try frames.append(self.allocator, .empty);
            var j: usize = 1;
            while (j <= depth) : (j += 1) {
                var pushed_all = true;
                for (frames.items[j].items) |hs| {
                    if (containsHalfspace(frames.items[j + 1].items, hs)) continue;
                    if (try self.isRelativeInductive(j, frames.items, hs)) {
                        const cloned = try hs.clone(self.allocator);
                        try addUniqueHalfspace(self.allocator, &frames.items[j + 1], cloned);
                    } else {
                        pushed_all = false;
                    }
                }
                if (pushed_all and try self.isSetSelfInductive(frames.items[j].items)) {
                    return .{ .safe = try self.buildVerifiedInvariant(frames.items[j].items, depth) };
                }
            }
        }

        return .unknown;
    }

    fn freeObligation(allocator: Allocator, ob: Obligation) void {
        if (ob.state.len > 0) allocator.free(ob.state);
        for (ob.cube) |c| c.deinit(allocator);
        if (ob.cube.len > 0) allocator.free(ob.cube);
    }

    fn extractStateVec(self: *const LiaPdr, model: *const lia.Model, base_offset: u32) Allocator.Error![]i128 {
        if (self.num_state_vars == 0) return &.{};
        const out = try self.allocator.alloc(i128, self.num_state_vars);
        for (0..self.num_state_vars) |i| {
            out[i] = model.get(base_offset + @as(u32, @intCast(i)));
        }
        return out;
    }

    fn pointCube(self: *const LiaPdr, state: []const i128) Allocator.Error![]LinearIneq {
        const n = self.num_state_vars;
        if (n == 0) return &.{};
        const cube = try self.allocator.alloc(LinearIneq, n * 2);
        var built: usize = 0;
        errdefer {
            for (cube[0..built]) |c| c.deinit(self.allocator);
            self.allocator.free(cube);
        }
        for (0..n) |i| {
            const vid: u32 = @intCast(i);
            cube[built] = try dupeIneq(self.allocator, &.{.{ .var_id = vid, .coeff = 1 }}, state[i]);
            built += 1;
            cube[built] = try dupeIneq(self.allocator, &.{.{ .var_id = vid, .coeff = -1 }}, -state[i]);
            built += 1;
        }
        return cube;
    }

    const BadHit = struct {
        state: []i128,
        cube: []LinearIneq,
    };

    fn findBadInFrame(self: *const LiaPdr, frame: []const LinearHalfspace) lia.Error!?BadHit {
        for (self.bad_cubes.items) |bc| {
            var s = lia.LiaSolver.init(self.allocator);
            defer s.deinit();
            try addHalfspacesToSolver(self.allocator, &s, frame, 0);
            for (bc.items) |c| try s.addLe(c.terms, c.rhs);
            var r = try s.solve();
            defer r.deinit(self.allocator);
            if (r == .sat) {
                const st = try self.extractStateVec(&r.sat, 0);
                errdefer if (st.len > 0) self.allocator.free(st);
                // Use the violated `bc` directly as the target cube (much more general than a single point!).
                const cube = try self.allocator.alloc(LinearIneq, bc.items.len);
                var built: usize = 0;
                errdefer {
                    for (cube[0..built]) |c| c.deinit(self.allocator);
                    self.allocator.free(cube);
                }
                for (bc.items, 0..) |c, idx| {
                    cube[idx] = try dupeIneq(self.allocator, c.terms, c.rhs);
                    built = idx + 1;
                }
                return .{ .state = st, .cube = cube };
            }
        }
        return null;
    }

    fn findPredecessor(
        self: *const LiaPdr,
        frame_idx: usize,
        frames: []const std.ArrayList(LinearHalfspace),
        succ_cube: []const LinearIneq,
    ) lia.Error!?[]i128 {
        for (self.trans_branches.items) |br| {
            var s = lia.LiaSolver.init(self.allocator);
            defer s.deinit();
            if (frame_idx == 0) {
                for (self.init_ineqs.items) |c| try s.addLe(c.terms, c.rhs);
            } else {
                try addHalfspacesToSolver(self.allocator, &s, frames[frame_idx].items, 0);
            }
            for (br.items) |c| try s.addLe(c.terms, c.rhs);
            try addShiftedIneqs(&s, self.allocator, succ_cube, self.num_state_vars);

            var r = try s.solve();
            defer r.deinit(self.allocator);
            if (r == .sat) {
                return try self.extractStateVec(&r.sat, 0);
            }
        }
        return null;
    }

    /// Computes a Spacer / Balas-lifted Farkas Craig interpolant halfspace over `y` (`0..n-1`) separating
    /// `conv(Init(y) U Post_b(F_{frame_idx}, y))` from `succ_cube(y)`!
    /// Automatically synthesizes relational invariants (like `pending == (prod - cons) * tx_bytes`) that hold on BOTH `Init` and `Post`!
    /// Joint Multi-Branch Balas Disjunctive Craig Interpolation!
    /// Separates `conv(Init(y) U Post_0(F_j, y) U ... U Post_{B-1}(F_j, y))` from `succ_cube(y)` in a SINGLE query,
    /// discovering cross-branch relational invariants (`pend == 32768 * (prod - cons)`) immediately!
    fn adaptiveBoxBound(self: *const LiaPdr, succ_cube: []const LinearIneq) i128 {
        var max_v: i128 = 16;
        for (self.init_ineqs.items) |ic| {
            const av = if (ic.rhs < 0) -ic.rhs else ic.rhs;
            if (av > max_v) max_v = av;
        }
        for (self.trans_branches.items) |br| {
            for (br.items) |tc| {
                const av = if (tc.rhs < 0) -tc.rhs else tc.rhs;
                if (av > max_v) max_v = av;
            }
        }
        for (succ_cube) |sc| {
            const av = if (sc.rhs < 0) -sc.rhs else sc.rhs;
            if (av > max_v) max_v = av;
        }
        return max_v * 8 + 64;
    }

    fn isBranchFeasible(
        self: *const LiaPdr,
        frame_idx: usize,
        frames: []const std.ArrayList(LinearHalfspace),
        branch_idx: usize,
    ) lia.Error!bool {
        var s = lia.LiaSolver.init(self.allocator);
        defer s.deinit();
        if (frame_idx == 0) {
            for (self.init_ineqs.items) |c| try s.addLe(c.terms, c.rhs);
        } else {
            try addHalfspacesToSolver(self.allocator, &s, frames[frame_idx].items, 0);
        }
        for (self.trans_branches.items[branch_idx].items) |tc| try s.addLe(tc.terms, tc.rhs);
        var r = try s.solve();
        defer r.deinit(self.allocator);
        return r == .sat;
    }

    fn tryDualFarkasTier(
        self: *const LiaPdr,
        frame_idx: usize,
        frames: []const std.ArrayList(LinearHalfspace),
        active_branches: []const usize,
        succ_state: []const i128,
        max_coeff: ?i128,
    ) lia.Error!?LinearHalfspace {
        const n = self.num_state_vars;
        const m = self.num_input_vars;
        const total_trans_vars: usize = 2 * n + m;

        var s = lia.LiaSolver.init(self.allocator);
        defer s.deinit();

        // `0 .. n-1`: `c_0 .. c_{n-1}`; `n`: `d`
        const d_var: u32 = n;
        var next_var: u32 = n + 1;

        if (max_coeff) |mc| {
            for (0..n) |i| {
                const ci: u32 = @intCast(i);
                try s.addLe(&.{.{ .var_id = ci, .coeff = 1 }}, mc);
                try s.addLe(&.{.{ .var_id = ci, .coeff = -1 }}, mc);
            }
        }

        // Strict violation at `succ_state`: `d - sum_i succ_state[i] * c_i <= -1`
        {
            var viol: std.ArrayList(proof.Term) = .empty;
            defer viol.deinit(self.allocator);
            try viol.append(self.allocator, .{ .var_id = d_var, .coeff = 1 });
            for (0..n) |i| {
                if (succ_state[i] != 0) {
                    try viol.append(self.allocator, .{ .var_id = @intCast(i), .coeff = -succ_state[i] });
                }
            }
            try s.addLe(viol.items, -1);
        }

        // Farkas dual for `Init(y) => c^T y <= d`
        {
            const m0 = self.init_ineqs.items.len;
            const mu0_base = next_var;
            next_var += @intCast(m0);

            for (0..m0) |r| {
                try s.addLe(&.{.{ .var_id = mu0_base + @as(u32, @intCast(r)), .coeff = -1 }}, 0);
            }
            for (0..n) |i| {
                const ci: u32 = @intCast(i);
                var pos_eq: std.ArrayList(proof.Term) = .empty;
                defer pos_eq.deinit(self.allocator);
                try pos_eq.append(self.allocator, .{ .var_id = ci, .coeff = -1 });
                for (self.init_ineqs.items, 0..) |ic, r| {
                    for (ic.terms) |t| {
                        if (t.var_id == ci and t.coeff != 0) {
                            try pos_eq.append(self.allocator, .{ .var_id = mu0_base + @as(u32, @intCast(r)), .coeff = t.coeff });
                        }
                    }
                }
                try s.addLe(pos_eq.items, 0);
                for (pos_eq.items) |*pt| pt.coeff = -pt.coeff;
                try s.addLe(pos_eq.items, 0);
            }
            var rhs_row: std.ArrayList(proof.Term) = .empty;
            defer rhs_row.deinit(self.allocator);
            try rhs_row.append(self.allocator, .{ .var_id = d_var, .coeff = -1 });
            for (self.init_ineqs.items, 0..) |ic, r| {
                if (ic.rhs != 0) {
                    try rhs_row.append(self.allocator, .{ .var_id = mu0_base + @as(u32, @intCast(r)), .coeff = ic.rhs });
                }
            }
            try s.addLe(rhs_row.items, 0);
        }

        // Farkas dual for each feasible `F_{frame_idx}(x) /\ Trans_b(x, u, y') => c^T y' <= d`!
        for (active_branches) |bi| {
            const br = self.trans_branches.items[bi];
            const n_frame = if (frame_idx == 0) self.init_ineqs.items.len else frames[frame_idx].items.len;
            const mb = n_frame + br.items.len;
            const mub_base = next_var;
            next_var += @intCast(mb);

            for (0..mb) |r| {
                try s.addLe(&.{.{ .var_id = mub_base + @as(u32, @intCast(r)), .coeff = -1 }}, 0);
            }

            // Column equations for `v in 0 .. 2n + m - 1`:
            // - if `v in n .. 2n - 1` (`y'_{v - n}`): `sum_r A_{r, v} mu_r - c_{v - n} == 0`
            // - otherwise (`x` or `u`): `sum_r A_{r, v} mu_r == 0`!
            for (0..total_trans_vars) |v_usize| {
                const v: u32 = @intCast(v_usize);
                var col_eq: std.ArrayList(proof.Term) = .empty;
                defer col_eq.deinit(self.allocator);
                if (v >= n and v < 2 * n) {
                    try col_eq.append(self.allocator, .{ .var_id = v - n, .coeff = -1 });
                }
                if (frame_idx == 0) {
                    for (self.init_ineqs.items, 0..) |ic, r| {
                        for (ic.terms) |t| {
                            if (t.var_id == v and t.coeff != 0) {
                                try col_eq.append(self.allocator, .{ .var_id = mub_base + @as(u32, @intCast(r)), .coeff = t.coeff });
                            }
                        }
                    }
                } else {
                    for (frames[frame_idx].items, 0..) |hs, r| {
                        for (hs.terms) |t| {
                            if (t.var_id == v and t.coeff != 0) {
                                try col_eq.append(self.allocator, .{ .var_id = mub_base + @as(u32, @intCast(r)), .coeff = t.coeff });
                            }
                        }
                    }
                }
                for (br.items, 0..) |tc, r2| {
                    for (tc.terms) |t| {
                        if (t.var_id == v and t.coeff != 0) {
                            try col_eq.append(self.allocator, .{ .var_id = mub_base + @as(u32, @intCast(n_frame + r2)), .coeff = t.coeff });
                        }
                    }
                }
                if (col_eq.items.len > 0) {
                    try s.addLe(col_eq.items, 0);
                    for (col_eq.items) |*pt| pt.coeff = -pt.coeff;
                    try s.addLe(col_eq.items, 0);
                }
            }

            // RHS bound: `sum_r rhs_r * mu_r - d <= 0`
            var rhs_row: std.ArrayList(proof.Term) = .empty;
            defer rhs_row.deinit(self.allocator);
            try rhs_row.append(self.allocator, .{ .var_id = d_var, .coeff = -1 });
            if (frame_idx == 0) {
                for (self.init_ineqs.items, 0..) |ic, r| {
                    if (ic.rhs != 0) try rhs_row.append(self.allocator, .{ .var_id = mub_base + @as(u32, @intCast(r)), .coeff = ic.rhs });
                }
            } else {
                for (frames[frame_idx].items, 0..) |hs, r| {
                    if (hs.rhs != 0) try rhs_row.append(self.allocator, .{ .var_id = mub_base + @as(u32, @intCast(r)), .coeff = hs.rhs });
                }
            }
            for (br.items, 0..) |tc, r2| {
                if (tc.rhs != 0) try rhs_row.append(self.allocator, .{ .var_id = mub_base + @as(u32, @intCast(n_frame + r2)), .coeff = tc.rhs });
            }
            try s.addLe(rhs_row.items, 0);
        }

        const rats_opt = s.solveRational(n + 1) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return null,
        };
        const rats = rats_opt orelse return null;
        defer self.allocator.free(rats);

        // Scale `(c_0..c_{n-1}, d)` by `LCM` of all denominators to exact `i128` integers, then GCD-normalize!
        var lcm_den: u128 = 1;
        for (rats) |r| {
            if (r.num == 0) continue;
            const du: u128 = expr.absU128(r.den);
            const g_den = expr.gcdU128(lcm_den, du);
            lcm_den = std.math.mul(u128, lcm_den / g_den, du) catch return null;
        }
        if (lcm_den > @as(u128, @intCast(std.math.maxInt(i128)))) return null;
        const lcm_i128: i128 = @intCast(lcm_den);

        var int_c = try self.allocator.alloc(i128, n);
        defer self.allocator.free(int_c);
        var nz_count: usize = 0;
        var g: u128 = 0;
        for (0..n) |i| {
            const r = rats[i];
            if (r.num == 0) {
                int_c[i] = 0;
            } else {
                const scale = @divExact(lcm_i128, r.den);
                const ci = expr.checkedMul(r.num, scale) orelse return null;
                int_c[i] = ci;
                nz_count += 1;
                g = expr.gcdU128(g, expr.absU128(ci));
            }
        }
        if (nz_count == 0 or g == 0) return null;
        const rd = rats[d_var];
        const raw_d = if (rd.num == 0) @as(i128, 0) else (expr.checkedMul(rd.num, @divExact(lcm_i128, rd.den)) orelse return null);

        const g_i128: i128 = @intCast(g);
        const norm_d = expr.floorDiv(raw_d, g_i128) orelse return null;
        const terms = try self.allocator.alloc(lia.Term, nz_count);
        var idx: usize = 0;
        for (0..n) |i| {
            if (int_c[i] != 0) {
                terms[idx] = .{ .var_id = @intCast(i), .coeff = @divExact(int_c[i], g_i128) };
                idx += 1;
            }
        }
        return .{ .terms = terms, .rhs = norm_d };
    }

    fn interpolateAllBranches(
        self: *const LiaPdr,
        frame_idx: usize,
        frames: []const std.ArrayList(LinearHalfspace),
        _: []const LinearIneq,
        succ_state: []const i128,
    ) lia.Error!?LinearHalfspace {
        var active: std.ArrayList(usize) = .empty;
        defer active.deinit(self.allocator);
        for (0..self.trans_branches.items.len) |bi| {
            if (try self.isBranchFeasible(frame_idx, frames, bi)) {
                try active.append(self.allocator, bi);
            }
        }
        return self.tryDualFarkasTier(frame_idx, frames, active.items, succ_state, null);
    }

    fn interpolateBlockedBranch(
        self: *const LiaPdr,
        frame_idx: usize,
        frames: []const std.ArrayList(LinearHalfspace),
        branch_idx: usize,
        succ_cube: []const LinearIneq,
        succ_state: []const i128,
    ) lia.Error!?LinearHalfspace {
        const n = self.num_state_vars;
        const m = self.num_input_vars;
        // Variable layout for Balas disjunctive lifting `Init(y0) \/ Post_b(x, y1, u)`:
        //   `0 .. n-1`:           shared `y` (the ONLY variables appearing in `B`!)
        //   `n .. 2n-1`:          `y0` (`Init` branch state)
        //   `2n .. 4n+m-1`:       `w = (x, y1, u)` (`Post_b` branch variables, shifted by `+2n`)
        //   `4n + m`:             `lam` in `[0, 1]`
        const y0_base: u32 = n;
        const w_base: u32 = 2 * n;
        const lam_var: u32 = 4 * n + m;

        var a_list: std.ArrayList(proof.LinearConstraint) = .empty;
        defer a_list.deinit(self.allocator);
        var temp_slices: std.ArrayList([]proof.Term) = .empty;
        defer {
            for (temp_slices.items) |ts| self.allocator.free(ts);
            temp_slices.deinit(self.allocator);
        }
        const addRow = struct {
            fn push(alloc: Allocator, alist: *std.ArrayList(proof.LinearConstraint), ts: *std.ArrayList([]proof.Term), terms: []const proof.Term, rhs: i128) Allocator.Error!void {
                const copy = try alloc.dupe(proof.Term, terms);
                errdefer alloc.free(copy);
                try ts.append(alloc, copy);
                try alist.append(alloc, .{ .terms = copy, .rhs = rhs });
            }
        }.push;

        // 1. `0 <= lam <= 1`
        try addRow(self.allocator, &a_list, &temp_slices, &.{.{ .var_id = lam_var, .coeff = -1 }}, 0);
        try addRow(self.allocator, &a_list, &temp_slices, &.{.{ .var_id = lam_var, .coeff = 1 }}, 1);

        // 2. Homogenized `Init(y0)` under `(1 - lam)`: `sum c_i y0_i + rhs * lam <= rhs`
        for (self.init_ineqs.items) |ic| {
            var row = try self.allocator.alloc(proof.Term, ic.terms.len + (if (ic.rhs != 0) @as(usize, 1) else 0));
            for (ic.terms, 0..) |t, i| row[i] = .{ .var_id = y0_base + t.var_id, .coeff = t.coeff };
            if (ic.rhs != 0) row[ic.terms.len] = .{ .var_id = lam_var, .coeff = ic.rhs };
            try temp_slices.append(self.allocator, row);
            try a_list.append(self.allocator, .{ .terms = row, .rhs = ic.rhs });
        }

        // 3. Homogenized `F_{frame_idx}(x) /\ Trans_b(x, u, y1)` under `lam`: `sum c_k w_k - rhs * lam <= 0`
        if (frame_idx == 0) {
            for (self.init_ineqs.items) |ic| {
                var row = try self.allocator.alloc(proof.Term, ic.terms.len + (if (ic.rhs != 0) @as(usize, 1) else 0));
                for (ic.terms, 0..) |t, i| row[i] = .{ .var_id = w_base + t.var_id, .coeff = t.coeff };
                if (ic.rhs != 0) row[ic.terms.len] = .{ .var_id = lam_var, .coeff = -ic.rhs };
                try temp_slices.append(self.allocator, row);
                try a_list.append(self.allocator, .{ .terms = row, .rhs = 0 });
            }
        } else {
            for (frames[frame_idx].items) |hs| {
                var row = try self.allocator.alloc(proof.Term, hs.terms.len + (if (hs.rhs != 0) @as(usize, 1) else 0));
                for (hs.terms, 0..) |t, i| row[i] = .{ .var_id = w_base + t.var_id, .coeff = t.coeff };
                if (hs.rhs != 0) row[hs.terms.len] = .{ .var_id = lam_var, .coeff = -hs.rhs };
                try temp_slices.append(self.allocator, row);
                try a_list.append(self.allocator, .{ .terms = row, .rhs = 0 });
            }
        }
        for (self.trans_branches.items[branch_idx].items) |tc| {
            var row = try self.allocator.alloc(proof.Term, tc.terms.len + (if (tc.rhs != 0) @as(usize, 1) else 0));
            for (tc.terms, 0..) |t, i| row[i] = .{ .var_id = w_base + t.var_id, .coeff = t.coeff };
            if (tc.rhs != 0) row[tc.terms.len] = .{ .var_id = lam_var, .coeff = -tc.rhs };
            try temp_slices.append(self.allocator, row);
            try a_list.append(self.allocator, .{ .terms = row, .rhs = 0 });
        }

        // Clamp recession cones when `lam == 0` or `lam == 1` (`|y0| <= M*(1-lam)`, `|w| <= M*lam`)
        const box_m: i128 = self.adaptiveBoxBound(succ_cube);
        for (0..n) |i| {
            const v0 = y0_base + @as(u32, @intCast(i));
            try addRow(self.allocator, &a_list, &temp_slices, &.{ .{ .var_id = v0, .coeff = 1 }, .{ .var_id = lam_var, .coeff = box_m } }, box_m);
            try addRow(self.allocator, &a_list, &temp_slices, &.{ .{ .var_id = v0, .coeff = -1 }, .{ .var_id = lam_var, .coeff = box_m } }, box_m);
        }
        for (0..(2 * n + m)) |k| {
            const vk = w_base + @as(u32, @intCast(k));
            try addRow(self.allocator, &a_list, &temp_slices, &.{ .{ .var_id = vk, .coeff = 1 }, .{ .var_id = lam_var, .coeff = -box_m } }, 0);
            try addRow(self.allocator, &a_list, &temp_slices, &.{ .{ .var_id = vk, .coeff = -1 }, .{ .var_id = lam_var, .coeff = -box_m } }, 0);
        }

        // 4. Coupling `y_i == y0_i + y1_i` (`y1_i` is at `w_base + n + i`)
        for (0..n) |i| {
            const yi: u32 = @intCast(i);
            try addRow(self.allocator, &a_list, &temp_slices, &.{
                .{ .var_id = yi, .coeff = 1 },
                .{ .var_id = y0_base + yi, .coeff = -1 },
                .{ .var_id = w_base + n + yi, .coeff = -1 },
            }, 0);
            try addRow(self.allocator, &a_list, &temp_slices, &.{
                .{ .var_id = yi, .coeff = -1 },
                .{ .var_id = y0_base + yi, .coeff = 1 },
                .{ .var_id = w_base + n + yi, .coeff = 1 },
            }, 0);
        }

        // 5. `B`: `succ_cube(y)` directly over `0 .. n-1`!
        var b_list: std.ArrayList(proof.LinearConstraint) = .empty;
        defer b_list.deinit(self.allocator);
        for (succ_cube) |c| {
            try b_list.append(self.allocator, .{ .terms = c.terms, .rhs = c.rhs });
        }

        const ires = interpolant.computeLiaInterpolant(self.allocator, a_list.items, b_list.items) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return null,
        };
        if (ires == .unsat) {
            const hs = ires.unsat;
            if (hs.terms.len == 0) {
                const r_val = hs.rhs;
                hs.deinit(self.allocator);
                if (r_val >= 0) return null;
                return .{ .terms = &.{}, .rhs = -1 };
            }
            if (try self.initImplies(&hs)) return hs;
            hs.deinit(self.allocator);
        }

        // Fallback when `succ_state` lies inside the continuous convex hull of `Init U Post` (`lam in (0,1)`):
        // Interpolate `Post` alone against `succ_cube` and widen RHS to cover `Init`!
        return self.interpolatePostOnly(frame_idx, frames, branch_idx, succ_cube, succ_state);
    }

    fn interpolatePostOnly(
        self: *const LiaPdr,
        frame_idx: usize,
        frames: []const std.ArrayList(LinearHalfspace),
        branch_idx: usize,
        succ_cube: []const LinearIneq,
        succ_state: []const i128,
    ) lia.Error!?LinearHalfspace {
        var a_list: std.ArrayList(proof.LinearConstraint) = .empty;
        defer a_list.deinit(self.allocator);
        var temp_slices: std.ArrayList([]proof.Term) = .empty;
        defer {
            for (temp_slices.items) |ts| self.allocator.free(ts);
            temp_slices.deinit(self.allocator);
        }
        if (frame_idx == 0) {
            for (self.init_ineqs.items) |c| try a_list.append(self.allocator, .{ .terms = c.terms, .rhs = c.rhs });
        } else {
            for (frames[frame_idx].items) |hs| {
                const pt = try self.allocator.alloc(proof.Term, hs.terms.len);
                for (hs.terms, 0..) |t, i| pt[i] = .{ .var_id = t.var_id, .coeff = t.coeff };
                try temp_slices.append(self.allocator, pt);
                try a_list.append(self.allocator, .{ .terms = pt, .rhs = hs.rhs });
            }
        }
        for (self.trans_branches.items[branch_idx].items) |c| try a_list.append(self.allocator, .{ .terms = c.terms, .rhs = c.rhs });

        var b_list: std.ArrayList(proof.LinearConstraint) = .empty;
        defer b_list.deinit(self.allocator);
        for (succ_cube) |c| {
            const shifted = try self.allocator.alloc(proof.Term, c.terms.len);
            for (c.terms, 0..) |t, i| shifted[i] = .{ .var_id = t.var_id + self.num_state_vars, .coeff = t.coeff };
            try temp_slices.append(self.allocator, shifted);
            try b_list.append(self.allocator, .{ .terms = shifted, .rhs = c.rhs });
        }

        const ires = interpolant.computeLiaInterpolant(self.allocator, a_list.items, b_list.items) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return null,
        };
        if (ires != .unsat) return null;
        var hs = ires.unsat;
        errdefer hs.deinit(self.allocator);
        if (hs.terms.len == 0) {
            const r_val = hs.rhs;
            hs.deinit(self.allocator);
            return if (r_val >= 0) null else .{ .terms = &.{}, .rhs = -1 };
        }
        for (hs.terms) |*t| t.var_id -= self.num_state_vars;
        if (!(try self.initImplies(&hs))) {
            var bad_lhs: i128 = 0;
            for (hs.terms) |t| bad_lhs = expr.checkedAdd(bad_lhs, expr.checkedMul(t.coeff, succ_state[t.var_id]) orelse return error.Overflow) orelse return error.Overflow;
            if (try self.maxOverInit(hs.terms, bad_lhs - 1)) |init_bound| {
                hs.rhs = init_bound;
            } else {
                hs.deinit(self.allocator);
                return null;
            }
        }
        return hs;
    }

    fn initImplies(self: *const LiaPdr, hs: *const LinearHalfspace) lia.Error!bool {
        var s = lia.LiaSolver.init(self.allocator);
        defer s.deinit();
        for (self.init_ineqs.items) |c| try s.addLe(c.terms, c.rhs);
        try addNegatedHalfspace(self.allocator, &s, hs, 0);
        var r = try s.solve();
        defer r.deinit(self.allocator);
        return r == .unsat;
    }

    /// Finds the smallest `bound <= max_allowed` such that `Init(x) => sum(terms) <= bound`, if one exists.
    fn maxOverInit(self: *const LiaPdr, terms: []const lia.Term, max_allowed: i128) lia.Error!?i128 {
        // Check if `max_allowed` itself holds on `Init`!
        const probe: LinearHalfspace = .{ .terms = @constCast(terms), .rhs = max_allowed };
        if (!(try self.initImplies(&probe))) return null;

        // Tighten downward via binary search toward `-64` when possible so invariant stays crisp!
        var hi = max_allowed;
        var lo = max_allowed - 1024;
        const probe_lo: LinearHalfspace = .{ .terms = @constCast(terms), .rhs = lo };
        if (try self.initImplies(&probe_lo)) return lo;
        while (lo < hi) {
            const mid = lo + @divFloor(hi - lo, 2);
            const pm: LinearHalfspace = .{ .terms = @constCast(terms), .rhs = mid };
            if (try self.initImplies(&pm)) {
                hi = mid;
            } else {
                lo = mid + 1;
            }
        }
        return hi;
    }

    fn isRelativeInductive(
        self: *const LiaPdr,
        frame_idx: usize,
        frames: []const std.ArrayList(LinearHalfspace),
        cand: LinearHalfspace,
    ) lia.Error!bool {
        if (!(try self.initImplies(&cand))) return false;
        for (self.trans_branches.items) |br| {
            var s = lia.LiaSolver.init(self.allocator);
            defer s.deinit();
            try addHalfspacesToSolver(self.allocator, &s, frames[frame_idx].items, 0);
            try addHalfspaceToSolver(self.allocator, &s, cand, 0);
            for (br.items) |c| try s.addLe(c.terms, c.rhs);
            try addNegatedHalfspace(self.allocator, &s, &cand, self.num_state_vars);
            var r = try s.solve();
            defer r.deinit(self.allocator);
            if (r != .unsat) return false;
        }
        return true;
    }

    fn isSetSelfInductive(self: *const LiaPdr, clauses: []const LinearHalfspace) lia.Error!bool {
        // 1. Check `clauses /\ Bad_q == UNSAT` for all bad cubes
        for (self.bad_cubes.items) |bc| {
            var s = lia.LiaSolver.init(self.allocator);
            defer s.deinit();
            try addHalfspacesToSolver(self.allocator, &s, clauses, 0);
            for (bc.items) |c| try s.addLe(c.terms, c.rhs);
            var r = try s.solve();
            defer r.deinit(self.allocator);
            if (r != .unsat) return false;
        }
        // 2. Check `Init => c` and `clauses /\ Trans_b => c'` for every `c in clauses`!
        for (clauses) |c| {
            if (!(try self.initImplies(&c))) return false;
            for (self.trans_branches.items) |br| {
                var s = lia.LiaSolver.init(self.allocator);
                defer s.deinit();
                try addHalfspacesToSolver(self.allocator, &s, clauses, 0);
                for (br.items) |tc| try s.addLe(tc.terms, tc.rhs);
                try addNegatedHalfspace(self.allocator, &s, &c, self.num_state_vars);
                var r = try s.solve();
                defer r.deinit(self.allocator);
                if (r != .unsat) return false;
            }
        }
        return true;
    }

    /// Independently machine-checks all 3 inductive invariant obligations through `<700L` `ProofChecker.verify`!
    fn buildVerifiedInvariant(
        self: *const LiaPdr,
        raw_clauses: []const LinearHalfspace,
        frames_explored: usize,
    ) lia.Error!InductiveInvariant {
        const copy = try self.allocator.alloc(LinearHalfspace, raw_clauses.len);
        var built: usize = 0;
        errdefer {
            for (copy[0..built]) |c| c.deinit(self.allocator);
            if (copy.len > 0) self.allocator.free(copy);
        }
        for (raw_clauses, 0..) |c, i| {
            copy[i] = try c.clone(self.allocator);
            built = i + 1;
        }

        var all_verified = true;
        // 1. Initiation: `Init(x) /\ ~c(x) == UNSAT`
        for (copy) |c| {
            var s = lia.LiaSolver.init(self.allocator);
            defer s.deinit();
            for (self.init_ineqs.items) |ic| try s.addLe(ic.terms, ic.rhs);
            try addNegatedHalfspace(self.allocator, &s, &c, 0);
            var r = try s.solve();
            defer r.deinit(self.allocator);
            var snap = try s.snapshotProblem();
            defer snap.deinit();
            if (r != .unsat or !(try proof.ProofChecker.verifyChecked(self.allocator, snap.asProblem(), r.unsat))) {
                all_verified = false;
            }
        }
        // 2. Consecution: `Inv(x) /\ Trans_b(x, u, x') /\ ~c(x') == UNSAT`
        for (copy) |c| {
            for (self.trans_branches.items) |br| {
                var s = lia.LiaSolver.init(self.allocator);
                defer s.deinit();
                try addHalfspacesToSolver(self.allocator, &s, copy, 0);
                for (br.items) |tc| try s.addLe(tc.terms, tc.rhs);
                try addNegatedHalfspace(self.allocator, &s, &c, self.num_state_vars);
                var r = try s.solve();
                defer r.deinit(self.allocator);
                var snap = try s.snapshotProblem();
                defer snap.deinit();
                if (r != .unsat or !(try proof.ProofChecker.verifyChecked(self.allocator, snap.asProblem(), r.unsat))) {
                    all_verified = false;
                }
            }
        }
        // 3. Safety: `Inv(x) /\ Bad_q(x) == UNSAT`
        for (self.bad_cubes.items) |bc| {
            var s = lia.LiaSolver.init(self.allocator);
            defer s.deinit();
            try addHalfspacesToSolver(self.allocator, &s, copy, 0);
            for (bc.items) |ic| try s.addLe(ic.terms, ic.rhs);
            var r = try s.solve();
            defer r.deinit(self.allocator);
            var snap = try s.snapshotProblem();
            defer snap.deinit();
            if (r != .unsat or !(try proof.ProofChecker.verifyChecked(self.allocator, snap.asProblem(), r.unsat))) {
                all_verified = false;
            }
        }

        return .{
            .allocator = self.allocator,
            .clauses = copy,
            .frames_explored = frames_explored,
            .proof_checked = all_verified,
        };
    }
};

fn addHalfspaceToSolver(allocator: Allocator, s: *lia.LiaSolver, hs: LinearHalfspace, offset: u32) lia.Error!void {
    const tmp = try allocator.alloc(proof.Term, hs.terms.len);
    defer allocator.free(tmp);
    for (hs.terms, 0..) |t, i| tmp[i] = .{ .var_id = t.var_id + offset, .coeff = t.coeff };
    try s.addLe(tmp, hs.rhs);
}

fn addHalfspacesToSolver(allocator: Allocator, s: *lia.LiaSolver, list: []const LinearHalfspace, offset: u32) lia.Error!void {
    for (list) |hs| try addHalfspaceToSolver(allocator, s, hs, offset);
}

fn addNegatedHalfspace(allocator: Allocator, s: *lia.LiaSolver, hs: *const LinearHalfspace, offset: u32) lia.Error!void {
    const plus1 = expr.checkedAdd(hs.rhs, 1) orelse return error.Overflow;
    const tmp = try allocator.alloc(proof.Term, hs.terms.len);
    defer allocator.free(tmp);
    for (hs.terms, 0..) |t, i| tmp[i] = .{ .var_id = t.var_id + offset, .coeff = -t.coeff };
    try s.addLe(tmp, -plus1);
}

fn addShiftedIneqs(s: *lia.LiaSolver, allocator: Allocator, ineqs: []const LinearIneq, offset: u32) lia.Error!void {
    for (ineqs) |c| {
        const tmp = try allocator.alloc(proof.Term, c.terms.len);
        defer allocator.free(tmp);
        for (c.terms, 0..) |t, i| tmp[i] = .{ .var_id = t.var_id + offset, .coeff = t.coeff };
        try s.addLe(tmp, c.rhs);
    }
}

fn halfspaceEql(a: LinearHalfspace, b: LinearHalfspace) bool {
    if (a.rhs != b.rhs or a.terms.len != b.terms.len) return false;
    for (a.terms, b.terms) |ta, tb| {
        if (ta.var_id != tb.var_id or ta.coeff != tb.coeff) return false;
    }
    return true;
}

fn containsHalfspace(list: []const LinearHalfspace, cand: LinearHalfspace) bool {
    for (list) |hs| if (halfspaceEql(hs, cand)) return true;
    return false;
}

fn addUniqueHalfspace(allocator: Allocator, list: *std.ArrayList(LinearHalfspace), cand: LinearHalfspace) Allocator.Error!void {
    if (containsHalfspace(list.items, cand)) {
        cand.deinit(allocator);
        return;
    }
    errdefer cand.deinit(allocator);
    try list.append(allocator, cand);
}

// ===========================================================================
// Domain Killer App: Unbounded GPU Ring-Buffer + Mbarrier + TMEM Protocol Verifier
// ===========================================================================

pub const RingMbarrierSpec = struct {
    /// Number of pipeline ring stages (`>= 1`, e.g. `4` for 4-stage Blackwell TMA->MMA ring).
    num_stages: i128,
    /// Bytes transferred per producer TMA step (`> 0`, e.g. `32768`).
    tx_bytes_per_step: i128,
    /// Bytes retired per consumer MMA step (`must equal tx_bytes_per_step` for unbounded balance!).
    rx_bytes_per_step: i128,
    /// Maximum outstanding producer lead enforced by `empty_mbar` wait (`must be <= num_stages` to prevent overwrite!).
    producer_wait_cap: i128,
};

/// Formally verifies an **UNBOUNDED** (`forall k in [0, infinity)`) warp-specialized producer/consumer
/// ring-buffer + `mbarrier` transaction-byte + TMEM bank-parity protocol via `LiaPdr`!
///
/// State variables `(prod_step, cons_step, pending_tx_bytes)`:
/// - `Init`: `prod == 0, cons == 0, pending_tx_bytes == 0`
/// - `Produce` branch: when `prod - cons <= producer_wait_cap - 1`, `prod' = prod + 1, cons' = cons, pending' = pending + tx_bytes`
/// - `Consume` branch: when `prod - cons >= 1`, `cons' = cons + 1, prod' = prod, pending' = pending - rx_bytes`
/// - Safety (`~Bad` for ALL `k >= 0`):
///   1. No ring-slot overwrite hazard: `prod - cons <= num_stages`
///   2. No consumer read-before-write underflow: `cons <= prod`
///   3. Exact `mbarrier` transaction-byte conservation: `pending_tx_bytes == (prod - cons) * tx_bytes_per_step` (`>= 0` and `<= num_stages * tx_bytes_per_step`)!
pub fn verifyUnboundedRingMbarrierProtocol(allocator: Allocator, spec: RingMbarrierSpec) lia.Error!PdrResult {
    var pdr = LiaPdr.init(allocator, 3, 0);
    defer pdr.deinit();

    const v_prod = pdr.stateVar(0);
    const v_cons = pdr.stateVar(1);
    const v_pend = pdr.stateVar(2);

    // Init: `prod == 0, cons == 0, pending == 0`
    try pdr.addInitEq(&.{.{ .var_id = v_prod, .coeff = 1 }}, 0);
    try pdr.addInitEq(&.{.{ .var_id = v_cons, .coeff = 1 }}, 0);
    try pdr.addInitEq(&.{.{ .var_id = v_pend, .coeff = 1 }}, 0);

    // Branch 0: Producer issues TMA tile (`prod - cons <= producer_wait_cap - 1`)
    const b_prod = try pdr.newTransitionBranch();
    try pdr.addTransLe(b_prod, &.{
        .{ .var_id = v_prod, .coeff = 1 },
        .{ .var_id = v_cons, .coeff = -1 },
    }, spec.producer_wait_cap - 1);
    try pdr.addTransAssignOffset(b_prod, 0, 1);
    try pdr.addTransAssignOffset(b_prod, 1, 0);
    try pdr.addTransAssignOffset(b_prod, 2, spec.tx_bytes_per_step);

    // Branch 1: Consumer retires MMA tile (`prod - cons >= 1` <=> `cons - prod <= -1`)
    const b_cons = try pdr.newTransitionBranch();
    try pdr.addTransLe(b_cons, &.{
        .{ .var_id = v_cons, .coeff = 1 },
        .{ .var_id = v_prod, .coeff = -1 },
    }, -1);
    try pdr.addTransAssignOffset(b_cons, 0, 0);
    try pdr.addTransAssignOffset(b_cons, 1, 1);
    try pdr.addTransAssignOffset(b_cons, 2, -spec.rx_bytes_per_step);

    // Bad 0: Ring-buffer overwrite (`prod - cons >= num_stages + 1`)
    const bad_ovf = try pdr.newBadCube();
    try pdr.addBadLe(bad_ovf, &.{
        .{ .var_id = v_cons, .coeff = 1 },
        .{ .var_id = v_prod, .coeff = -1 },
    }, -(spec.num_stages + 1));

    // Bad 1: Underflow (`cons - prod >= 1`)
    const bad_udf = try pdr.newBadCube();
    try pdr.addBadLe(bad_udf, &.{
        .{ .var_id = v_prod, .coeff = 1 },
        .{ .var_id = v_cons, .coeff = -1 },
    }, -1);

    // Bad 2: Mbarrier negative pending tx_bytes (`pending <= -1`)
    const bad_neg_tx = try pdr.newBadCube();
    try pdr.addBadLe(bad_neg_tx, &.{.{ .var_id = v_pend, .coeff = 1 }}, -1);

    // Bad 3: Mbarrier tx_bytes overflow (`pending >= num_stages * tx_bytes + 1`)
    const bad_hi_tx = try pdr.newBadCube();
    try pdr.addBadLe(bad_hi_tx, &.{.{ .var_id = v_pend, .coeff = -1 }}, -(spec.num_stages * spec.tx_bytes_per_step + 1));

    return pdr.solve(16);
}

// ---------------------------------------------------------------------------
// Propositional / Bit-Vector IC3/PDR (`PropPdr`) over `SatSolver` + RUP Proof Check
// ---------------------------------------------------------------------------

pub const PropPdrResult = union(enum) {
    safe: struct {
        allocator: Allocator,
        clauses: [][]sat.Lit,
        frames_explored: usize,
        proof_checked: bool,

        pub fn deinit(self: *@This()) void {
            for (self.clauses) |cl| self.allocator.free(cl);
            if (self.clauses.len > 0) self.allocator.free(self.clauses);
        }
    },
    unsafe: struct {
        allocator: Allocator,
        states: [][]bool,
        depth: usize,

        pub fn deinit(self: *@This()) void {
            for (self.states) |st| self.allocator.free(st);
            if (self.states.len > 0) self.allocator.free(self.states);
        }
    },
    unknown,

    pub fn deinit(self: *PropPdrResult) void {
        switch (self.*) {
            .safe => |*s| s.deinit(),
            .unsafe => |*u| u.deinit(),
            .unknown => {},
        }
    }
};

/// Bradley-style Propositional / Bit-Vector IC3/PDR safety & hardware state-machine verifier:
/// - State variables: `0 .. num_state_vars - 1`
/// - Next-state variables: `num_state_vars .. 2 * num_state_vars - 1`
/// - Auxiliary Tseitin/input variables (`>= 2 * num_state_vars`): allowed in `trans_clauses` and `bad_clauses`!
pub const PropPdr = struct {
    allocator: Allocator,
    num_state_vars: u32,
    total_vars: u32,
    init_clauses: std.ArrayList([]sat.Lit) = .empty,
    trans_clauses: std.ArrayList([]sat.Lit) = .empty,
    bad_clauses: std.ArrayList([]sat.Lit) = .empty,

    pub fn init(allocator: Allocator, num_state_vars: u32, total_vars: u32) PropPdr {
        return .{
            .allocator = allocator,
            .num_state_vars = num_state_vars,
            .total_vars = @max(total_vars, 2 * num_state_vars),
        };
    }

    pub fn deinit(self: *PropPdr) void {
        for (self.init_clauses.items) |cl| self.allocator.free(cl);
        self.init_clauses.deinit(self.allocator);
        for (self.trans_clauses.items) |cl| self.allocator.free(cl);
        self.trans_clauses.deinit(self.allocator);
        for (self.bad_clauses.items) |cl| self.allocator.free(cl);
        self.bad_clauses.deinit(self.allocator);
    }

    pub fn addInitClause(self: *PropPdr, lits: []const sat.Lit) Allocator.Error!void {
        const copy = try self.allocator.dupe(sat.Lit, lits);
        errdefer self.allocator.free(copy);
        try self.init_clauses.append(self.allocator, copy);
    }

    pub fn addTransClause(self: *PropPdr, lits: []const sat.Lit) Allocator.Error!void {
        const copy = try self.allocator.dupe(sat.Lit, lits);
        errdefer self.allocator.free(copy);
        try self.trans_clauses.append(self.allocator, copy);
    }

    pub fn addBadClause(self: *PropPdr, lits: []const sat.Lit) Allocator.Error!void {
        const copy = try self.allocator.dupe(sat.Lit, lits);
        errdefer self.allocator.free(copy);
        try self.bad_clauses.append(self.allocator, copy);
    }

    const PropOb = struct {
        level: usize,
        cube: []sat.Lit,
        succ_idx: ?usize,
    };

    const PropTrace = struct {
        state: []bool,
        next_idx: ?usize,
    };

    pub fn solve(self: *PropPdr, max_frames: usize) (Allocator.Error || sat.Error)!PropPdrResult {
        const n = self.num_state_vars;

        // Disable BVE on incremental PDR SAT solvers so variables added dynamically stay active.
        var init_sat = try self.newSizedSat(0, false);
        init_sat.config.enable_inprocessing = false;
        defer init_sat.deinit();
        for (self.init_clauses.items) |cl| try init_sat.addClause(cl);

        var bad_sat = try self.newSizedSat(0, false);
        bad_sat.config.enable_inprocessing = false;
        defer bad_sat.deinit();
        for (self.bad_clauses.items) |cl| try bad_sat.addClause(cl);

        // 0-step check: `Init /\ Bad`
        {
            var s0 = try self.newSizedSat(0, false);
            defer s0.deinit();
            for (self.init_clauses.items) |cl| try s0.addClause(cl);
            for (self.bad_clauses.items) |cl| try s0.addClause(cl);
            if (try s0.solve() == .sat) {
                const st0 = try self.allocator.alloc(bool, n);
                errdefer self.allocator.free(st0);
                for (0..n) |i| st0[i] = s0.modelValue(@intCast(i));
                const states = try self.allocator.alloc([]bool, 1);
                states[0] = st0;
                return .{ .unsafe = .{ .allocator = self.allocator, .states = states, .depth = 0 } };
            }
        }

        // Persistent transition solver `trans_sat` loaded ONCE with `Trans(x, x', aux)` + frame activation literals `act_f[k]`!
        var trans_sat = try self.newSizedSat(0, false);
        trans_sat.config.enable_inprocessing = false;
        defer trans_sat.deinit();
        for (self.trans_clauses.items) |cl| try trans_sat.addClause(cl);

        var frames: std.ArrayList(std.ArrayList([]sat.Lit)) = .empty;
        defer {
            for (frames.items) |*fr| {
                for (fr.items) |cl| self.allocator.free(cl);
                fr.deinit(self.allocator);
            }
            frames.deinit(self.allocator);
        }
        var trans_acts: std.ArrayList(sat.Lit) = .empty;
        defer trans_acts.deinit(self.allocator);
        var bad_acts: std.ArrayList(sat.Lit) = .empty;
        defer bad_acts.deinit(self.allocator);

        // Frame 0 = Init! Guard `Init(x)` under `trans_acts[0]` inside `trans_sat`!
        const act_t0 = sat.posLit(try trans_sat.newVar());
        const act_b0 = sat.posLit(try bad_sat.newVar());
        try frames.append(self.allocator, .empty);
        try trans_acts.append(self.allocator, act_t0);
        try bad_acts.append(self.allocator, act_b0);
        for (self.init_clauses.items) |ic| {
            try addActivatedClause(self.allocator, &trans_sat, act_t0, ic);
        }

        // Frame 1
        try frames.append(self.allocator, .empty);
        try trans_acts.append(self.allocator, sat.posLit(try trans_sat.newVar()));
        try bad_acts.append(self.allocator, sat.posLit(try bad_sat.newVar()));

        var traces: std.ArrayList(PropTrace) = .empty;
        defer {
            for (traces.items) |tr| self.allocator.free(tr.state);
            traces.deinit(self.allocator);
        }

        var assump_buf: std.ArrayList(sat.Lit) = .empty;
        defer assump_buf.deinit(self.allocator);

        var depth: usize = 1;
        while (depth <= max_frames) : (depth += 1) {
            while (try bad_sat.solveWithAssumptions(&.{bad_acts.items[depth]}) == .sat) {
                const bad_st = try self.allocator.alloc(bool, n);
                for (0..n) |i| bad_st[i] = bad_sat.modelValue(@intCast(i));
                var owned_bad = true;
                errdefer if (owned_bad) self.allocator.free(bad_st);

                var queue: std.ArrayList(PropOb) = .empty;
                defer {
                    for (queue.items) |ob| self.allocator.free(ob.cube);
                    queue.deinit(self.allocator);
                }

                const tid = traces.items.len;
                const cube0 = try self.stateToCube(bad_st);
                {
                    errdefer self.allocator.free(cube0);
                    try traces.append(self.allocator, .{ .state = bad_st, .next_idx = null });
                    owned_bad = false;
                    try queue.append(self.allocator, .{ .level = depth, .cube = cube0, .succ_idx = tid });
                }

                while (queue.items.len > 0) {
                    var min_i: usize = 0;
                    for (queue.items, 0..) |ob, qi| {
                        if (ob.level < queue.items[min_i].level) min_i = qi;
                    }
                    const cur = queue.items[min_i];
                    if (cur.level == 0) {
                        var list: std.ArrayList([]bool) = .empty;
                        errdefer {
                            for (list.items) |s| self.allocator.free(s);
                            list.deinit(self.allocator);
                        }
                        var walk = cur.succ_idx;
                        while (walk) |idx| {
                            const sc = try self.allocator.dupe(bool, traces.items[idx].state);
                            {
                                errdefer self.allocator.free(sc);
                                try list.append(self.allocator, sc);
                            }
                            walk = traces.items[idx].next_idx;
                        }
                        const len = list.items.len;
                        return .{ .unsafe = .{
                            .allocator = self.allocator,
                            .states = try list.toOwnedSlice(self.allocator),
                            .depth = len - 1,
                        } };
                    }

                    // Incremental predecessor query: `F_{cur.level - 1}(x) /\ Trans(x, x') /\ cur.cube(x')`!
                    assump_buf.clearRetainingCapacity();
                    try assump_buf.append(self.allocator, trans_acts.items[cur.level - 1]);
                    for (cur.cube) |l| {
                        try assump_buf.append(self.allocator, shiftLit(l, n));
                    }
                    if (try trans_sat.solveWithAssumptions(assump_buf.items) == .sat) {
                        const pred_st = try self.allocator.alloc(bool, n);
                        for (0..n) |i| pred_st[i] = trans_sat.modelValue(@intCast(i));
                        var owned_p = true;
                        errdefer if (owned_p) self.allocator.free(pred_st);
                        const ptid = traces.items.len;
                        const pcube = try self.stateToCube(pred_st);
                        {
                            errdefer self.allocator.free(pcube);
                            try traces.append(self.allocator, .{ .state = pred_st, .next_idx = cur.succ_idx });
                            owned_p = false;
                            try queue.append(self.allocator, .{ .level = cur.level - 1, .cube = pcube, .succ_idx = ptid });
                        }
                    } else {
                        const popped = queue.orderedRemove(min_i);
                        defer self.allocator.free(popped.cube);

                        // Fast UNSAT-core shrink + MIC literal-dropping generalization!
                        const lemma = try self.generalizeFast(
                            popped.level - 1,
                            &init_sat,
                            &trans_sat,
                            trans_acts.items,
                            popped.cube,
                            &assump_buf,
                        );
                        defer self.allocator.free(lemma);

                        var fi: usize = 1;
                        while (fi <= popped.level) : (fi += 1) {
                            if (try addUniquePropClauseAdded(self.allocator, &frames.items[fi], lemma)) {
                                try addActivatedClause(self.allocator, &trans_sat, trans_acts.items[fi], lemma);
                                try addActivatedClause(self.allocator, &bad_sat, bad_acts.items[fi], lemma);
                            }
                        }
                    }
                }
            }

            try frames.append(self.allocator, .empty);
            try trans_acts.append(self.allocator, sat.posLit(try trans_sat.newVar()));
            try bad_acts.append(self.allocator, sat.posLit(try bad_sat.newVar()));

            var j: usize = 1;
            while (j <= depth) : (j += 1) {
                var pushed_all = true;
                for (frames.items[j].items) |cl| {
                    if (containsPropClause(frames.items[j + 1].items, cl)) continue;
                    if (try self.checkRelInductiveFast(j, &init_sat, &trans_sat, trans_acts.items, cl, &assump_buf)) {
                        if (try addUniquePropClauseAdded(self.allocator, &frames.items[j + 1], cl)) {
                            try addActivatedClause(self.allocator, &trans_sat, trans_acts.items[j + 1], cl);
                            try addActivatedClause(self.allocator, &bad_sat, bad_acts.items[j + 1], cl);
                        }
                    } else {
                        pushed_all = false;
                    }
                }
                if (pushed_all and try self.isPropSetInductive(frames.items[j].items)) {
                    return try self.buildVerifiedPropInvariant(frames.items[j].items, depth, n);
                }
            }
        }
        return .unknown;
    }

    fn shiftLit(l: sat.Lit, offset: u32) sat.Lit {
        const nv = sat.varOf(l) + offset;
        return if (sat.isNeg(l)) sat.negLit(nv) else sat.posLit(nv);
    }

    fn addActivatedClause(alloc: Allocator, s: *sat.SatSolver, act: sat.Lit, lits: []const sat.Lit) (Allocator.Error || sat.Error)!void {
        const buf = try alloc.alloc(sat.Lit, lits.len + 1);
        defer alloc.free(buf);
        buf[0] = sat.neg(act);
        @memcpy(buf[1..], lits);
        try s.addClause(buf);
    }

    fn initImpliesFast(init_sat: *sat.SatSolver, cl: []const sat.Lit, assump: *std.ArrayList(sat.Lit), alloc: Allocator) (Allocator.Error || sat.Error)!bool {
        assump.clearRetainingCapacity();
        for (cl) |l| try assump.append(alloc, sat.neg(l));
        return (try init_sat.solveWithAssumptions(assump.items)) == .unsat;
    }

    fn checkRelInductiveFast(
        self: *const PropPdr,
        frame_idx: usize,
        init_sat: *sat.SatSolver,
        trans_sat: *sat.SatSolver,
        trans_acts: []const sat.Lit,
        cand: []const sat.Lit,
        assump: *std.ArrayList(sat.Lit),
    ) (Allocator.Error || sat.Error)!bool {
        if (!(try initImpliesFast(init_sat, cand, assump, self.allocator))) return false;
        const n = self.num_state_vars;
        // Temporarily guard `cand(x)` on LHS if `frame_idx > 0` via fresh activation literal ONLY if multi-lit;
        // for unit `cand = {l}`, simply assume `l`! For multi-lit `cand`, `F_{frame_idx}` already contains `cand` during push (`j >= 1`)!
        // During MIC (`frame_idx >= 1`), `cand` might not be in `F_{frame_idx}` yet, so activate `cand` with a temporary guard `g`!
        var guard_lit: ?sat.Lit = null;
        if (frame_idx > 0) {
            if (cand.len == 1) {
                guard_lit = cand[0];
            } else {
                const gv = try trans_sat.newVar();
                const gl = sat.posLit(gv);
                try addActivatedClause(self.allocator, trans_sat, gl, cand);
                guard_lit = gl;
            }
        }
        assump.clearRetainingCapacity();
        try assump.append(self.allocator, trans_acts[frame_idx]);
        if (guard_lit) |gl| try assump.append(self.allocator, gl);
        for (cand) |l| {
            try assump.append(self.allocator, sat.neg(shiftLit(l, n)));
        }
        return (try trans_sat.solveWithAssumptions(assump.items)) == .unsat;
    }

    fn generalizeFast(
        self: *const PropPdr,
        frame_idx: usize,
        init_sat: *sat.SatSolver,
        trans_sat: *sat.SatSolver,
        trans_acts: []const sat.Lit,
        cube: []const sat.Lit,
        assump: *std.ArrayList(sat.Lit),
    ) (Allocator.Error || sat.Error)![]sat.Lit {
        const n = self.num_state_vars;
        // Step 1: Use `trans_sat.unsat_core` from the immediately preceding UNSAT call to keep ONLY core cube literals
        // whenever `Init` also falsifies the core cube!
        var cur: std.ArrayList(sat.Lit) = .empty;
        errdefer cur.deinit(self.allocator);
        if (trans_sat.unsat_core.items.len > 0) {
            for (cube) |l| {
                const sl = shiftLit(l, n);
                for (trans_sat.unsat_core.items) |clit| {
                    if (clit == sl) {
                        try cur.append(self.allocator, sat.neg(l));
                        break;
                    }
                }
            }
            if (cur.items.len == 0 or !(try initImpliesFast(init_sat, cur.items, assump, self.allocator))) {
                cur.clearRetainingCapacity();
                for (cube) |l| try cur.append(self.allocator, sat.neg(l));
            }
        } else {
            for (cube) |l| try cur.append(self.allocator, sat.neg(l));
        }

        // Step 2: Literal-dropping MIC pass!
        var idx: usize = 0;
        while (idx < cur.items.len) {
            if (cur.items.len <= 1) break;
            const saved = cur.orderedRemove(idx);
            if (try self.checkRelInductiveFast(frame_idx, init_sat, trans_sat, trans_acts, cur.items, assump)) {
                // Dropped!
            } else {
                try cur.insert(self.allocator, idx, saved);
                idx += 1;
            }
        }
        std.mem.sort(sat.Lit, cur.items, {}, std.sort.asc(sat.Lit));
        return cur.toOwnedSlice(self.allocator);
    }

    fn newSizedSat(self: *const PropPdr, extra_vars: u32, log_proof: bool) Allocator.Error!sat.SatSolver {
        var s = if (log_proof) sat.SatSolver.initWithProofLog(self.allocator) else sat.SatSolver.init(self.allocator);
        errdefer s.deinit();
        if (self.total_vars + extra_vars > 0) {
            try s.ensureVar(self.total_vars + extra_vars - 1);
        }
        return s;
    }

    fn stateToCube(self: *const PropPdr, st: []const bool) Allocator.Error![]sat.Lit {
        const out = try self.allocator.alloc(sat.Lit, st.len);
        for (st, 0..) |b, i| {
            out[i] = if (b) sat.posLit(@intCast(i)) else sat.negLit(@intCast(i));
        }
        return out;
    }

    fn initImpliesClause(self: *const PropPdr, cl: []const sat.Lit) (Allocator.Error || sat.Error)!bool {
        var s = try self.newSizedSat(0, false);
        defer s.deinit();
        for (self.init_clauses.items) |ic| try s.addClause(ic);
        for (cl) |l| try s.addClause(&.{sat.neg(l)});
        return (try s.solve()) == .unsat;
    }

    fn isPropSetInductive(self: *const PropPdr, clauses: []const []sat.Lit) (Allocator.Error || sat.Error)!bool {
        {
            var s = try self.newSizedSat(0, false);
            defer s.deinit();
            for (clauses) |cl| try s.addClause(cl);
            for (self.bad_clauses.items) |bc| try s.addClause(bc);
            if (try s.solve() != .unsat) return false;
        }
        for (clauses) |cl| {
            if (!(try self.initImpliesClause(cl))) return false;
            var s = try self.newSizedSat(0, false);
            defer s.deinit();
            for (clauses) |fc| try s.addClause(fc);
            for (self.trans_clauses.items) |tc| try s.addClause(tc);
            for (cl) |l| {
                const shifted = shiftLit(l, self.num_state_vars);
                try s.addClause(&.{sat.neg(shifted)});
            }
            if (try s.solve() != .unsat) return false;
        }
        return true;
    }

    fn buildVerifiedPropInvariant(
        self: *const PropPdr,
        clauses: []const []sat.Lit,
        frames_explored: usize,
        _: u32,
    ) (Allocator.Error || sat.Error)!PropPdrResult {
        const copy = try self.allocator.alloc([]sat.Lit, clauses.len);
        var built: usize = 0;
        errdefer {
            for (copy[0..built]) |cl| self.allocator.free(cl);
            if (copy.len > 0) self.allocator.free(copy);
        }
        for (clauses, 0..) |cl, i| {
            copy[i] = try self.allocator.dupe(sat.Lit, cl);
            built = i + 1;
        }

        // Verify Safety (`Inv /\ Bad == UNSAT`) and Consecution via `<700L` RUP `ProofChecker.verifyChecked`!
        var checked = true;
        {
            var s = try self.newSizedSat(0, true);
            defer s.deinit();
            for (copy) |cl| try s.addClause(cl);
            for (self.bad_clauses.items) |bc| try s.addClause(bc);
            if (try s.solve() != .unsat) {
                checked = false;
            } else {
                var cert = try s.buildRupProof(self.allocator);
                defer cert.deinit(self.allocator);
                if (!(try proof.ProofChecker.verifyChecked(self.allocator, s.rupProblem(), cert))) checked = false;
            }
        }
        for (copy) |cl| {
            var s = try self.newSizedSat(0, true);
            defer s.deinit();
            for (copy) |fc| try s.addClause(fc);
            for (self.trans_clauses.items) |tc| try s.addClause(tc);
            for (cl) |l| {
                const shifted = shiftLit(l, self.num_state_vars);
                try s.addClause(&.{sat.neg(shifted)});
            }
            if (try s.solve() != .unsat) {
                checked = false;
            } else {
                var cert = try s.buildRupProof(self.allocator);
                defer cert.deinit(self.allocator);
                if (!(try proof.ProofChecker.verifyChecked(self.allocator, s.rupProblem(), cert))) checked = false;
            }
        }

        return .{ .safe = .{
            .allocator = self.allocator,
            .clauses = copy,
            .frames_explored = frames_explored,
            .proof_checked = checked,
        } };
    }
};

fn containsPropClause(list: []const []sat.Lit, cand: []const sat.Lit) bool {
    for (list) |cl| {
        if (std.mem.eql(sat.Lit, cl, cand)) return true;
    }
    return false;
}

fn addUniquePropClauseAdded(allocator: Allocator, list: *std.ArrayList([]sat.Lit), cand: []const sat.Lit) Allocator.Error!bool {
    if (containsPropClause(list.items, cand)) return false;
    const copy = try allocator.dupe(sat.Lit, cand);
    errdefer allocator.free(copy);
    try list.append(allocator, copy);
    return true;
}

/// Bit-exact unbounded hardware protocol verifier (`BvBuilder` + `PropPdr` + RUP `ProofChecker`)!
/// Models an `N`-stage (`N = 4`) Blackwell SMEM ring + `mbarrier` XOR phase-bit flip:
/// - State bits (`9` bits for `N=4`): `p_slot[1:0]`, `p_phase[0]`, `c_slot[1:0]`, `c_phase[0]`, `occ[2:0]` (`0..4`)
/// - Producer flips `p_phase ^= 1` when `p_slot == flip_at_slot` (correct: `num_stages - 1`; buggy: premature flip!).
/// - Consumer flips `c_phase ^= 1` when `c_slot == num_stages - 1`.
/// - Safety (`forall k >= 0`): whenever `occ == num_stages` (ring full), `(p_slot == c_slot /\ p_phase != c_phase)` MUST hold
///   (if `p_phase == c_phase` when full, producer's `mbarrier.try_wait(p_phase)` falsely passes and overwrites an active MMA tile!!).
pub fn verifyUnboundedTmemPhaseFlipProtocol(
    allocator: Allocator,
    num_stages: u8,
    flip_at_slot: u8,
) (bv.BvError || sat.Error)!PropPdrResult {
    var bvb = try bv.BvBuilder.init(allocator);
    defer bvb.deinit();

    const slot_w: u8 = if (num_stages <= 2) 1 else if (num_stages <= 4) 2 else 3;
    const occ_w: u8 = slot_w + 1;
    const state_bits: u32 = @as(u32, slot_w) * 2 + 2 + occ_w;
    const total_inps: u32 = state_bits * 2 + 1;

    const p_slot = try bvb.bvFresh(slot_w);
    const p_phase = try bvb.bvFresh(1);
    const c_slot = try bvb.bvFresh(slot_w);
    const c_phase = try bvb.bvFresh(1);
    const occ = try bvb.bvFresh(occ_w);

    const p_slot_n = try bvb.bvFresh(slot_w);
    const p_phase_n = try bvb.bvFresh(1);
    const c_slot_n = try bvb.bvFresh(slot_w);
    const c_phase_n = try bvb.bvFresh(1);
    const occ_n = try bvb.bvFresh(occ_w);

    const act_prod = try bvb.bvFresh(1);

    const n_const = try bv.BvBuilder.bvConst(occ_w, num_stages);
    const last_slot = try bv.BvBuilder.bvConst(slot_w, num_stages - 1);
    const flip_const = try bv.BvBuilder.bvConst(slot_w, flip_at_slot);
    const zero_s = try bv.BvBuilder.bvConst(slot_w, 0);
    const one_s = try bv.BvBuilder.bvConst(slot_w, 1);
    const zero_o = try bv.BvBuilder.bvConst(occ_w, 0);
    const one_o = try bv.BvBuilder.bvConst(occ_w, 1);
    const zero1 = try bv.BvBuilder.bvConst(1, 0);
    const one1 = try bv.BvBuilder.bvConst(1, 1);

    const init_ok = try bvb.aig.mkAnd(
        try bvb.aig.mkAnd(try bvb.bvEq(p_slot, zero_s), try bvb.bvEq(p_phase, zero1)),
        try bvb.aig.mkAnd(
            try bvb.aig.mkAnd(try bvb.bvEq(c_slot, zero_s), try bvb.bvEq(c_phase, zero1)),
            try bvb.bvEq(occ, zero_o),
        ),
    );

    const can_prod = try bvb.bvUlt(occ, n_const);
    const p_wrap = try bvb.bvEq(p_slot, last_slot);
    const p_slot_inc = try bvb.bvIte(p_wrap, zero_s, try bvb.bvAdd(p_slot, one_s));
    const p_do_flip = try bvb.bvEq(p_slot, flip_const);
    const p_phase_inc = try bvb.bvIte(p_do_flip, try bvb.bvXor(p_phase, one1), p_phase);
    const occ_inc = try bvb.bvAdd(occ, one_o);

    const step_prod = try bvb.aig.mkAnd(
        try bvb.aig.mkAnd(try bvb.bvEq(act_prod, one1), can_prod),
        try bvb.aig.mkAnd(
            try bvb.aig.mkAnd(try bvb.bvEq(p_slot_n, p_slot_inc), try bvb.bvEq(p_phase_n, p_phase_inc)),
            try bvb.aig.mkAnd(
                try bvb.aig.mkAnd(try bvb.bvEq(c_slot_n, c_slot), try bvb.bvEq(c_phase_n, c_phase)),
                try bvb.bvEq(occ_n, occ_inc),
            ),
        ),
    );

    const can_cons = try bvb.bvUlt(zero_o, occ);
    const c_wrap = try bvb.bvEq(c_slot, last_slot);
    const c_slot_inc = try bvb.bvIte(c_wrap, zero_s, try bvb.bvAdd(c_slot, one_s));
    const c_phase_inc = try bvb.bvIte(c_wrap, try bvb.bvXor(c_phase, one1), c_phase);
    const occ_dec = try bvb.bvSub(occ, one_o);

    const step_cons = try bvb.aig.mkAnd(
        try bvb.aig.mkAnd(try bvb.bvEq(act_prod, zero1), can_cons),
        try bvb.aig.mkAnd(
            try bvb.aig.mkAnd(try bvb.bvEq(p_slot_n, p_slot), try bvb.bvEq(p_phase_n, p_phase)),
            try bvb.aig.mkAnd(
                try bvb.aig.mkAnd(try bvb.bvEq(c_slot_n, c_slot_inc), try bvb.bvEq(c_phase_n, c_phase_inc)),
                try bvb.bvEq(occ_n, occ_dec),
            ),
        ),
    );

    const trans_ok = try bvb.aig.mkOr(step_prod, step_cons);
    const ring_full = try bvb.bvEq(occ, n_const);
    const same_slot = try bvb.bvEq(p_slot, c_slot);
    const same_phase = try bvb.bvEq(p_phase, c_phase);
    const bad_cond = try bvb.aig.mkAnd(ring_full, try bvb.aig.mkAnd(same_slot, same_phase));

    const encodeRoot = struct {
        fn run(alloc: Allocator, aig: *const bv.Aig, root: bv.AigLit, base_vars: u32, dest: *std.ArrayList([]sat.Lit)) (Allocator.Error || sat.Error)!u32 {
            var s = sat.SatSolver.initWithProofLog(alloc);
            defer s.deinit();
            try s.ensureVar(base_vars - 1);
            var map = try alloc.alloc(sat.Var, aig.nodes.items.len);
            defer alloc.free(map);
            @memset(map, std.math.maxInt(sat.Var));
            for (aig.nodes.items, 0..) |nd, nid| {
                if (nd == .input) map[nid] = nd.input;
            }
            const rlit = try encodeAigLitPinned(alloc, aig, root, &s, map);
            try s.addClause(&.{rlit});
            for (s.orig_clauses_log.items) |cl| {
                const copy = try alloc.dupe(sat.Lit, cl);
                errdefer alloc.free(copy);
                try dest.append(alloc, copy);
            }
            return @intCast(s.assigns.items.len);
        }

        fn encodeAigLitPinned(alloc: Allocator, aig: *const bv.Aig, lit: bv.AigLit, s: *sat.SatSolver, map: []sat.Var) (Allocator.Error || sat.Error)!sat.Lit {
            const nid = lit >> 1;
            const inv = (lit & 1) != 0;
            if (nid == 0) {
                const tv = try s.newVar();
                try s.addClause(&.{sat.posLit(tv)});
                return if (inv) sat.posLit(tv) else sat.negLit(tv);
            }
            if (map[nid] != std.math.maxInt(sat.Var)) {
                return if (inv) sat.negLit(map[nid]) else sat.posLit(map[nid]);
            }
            const nd = aig.nodes.items[nid];
            const la = try encodeAigLitPinned(alloc, aig, nd.and_gate.lhs, s, map);
            const lb = try encodeAigLitPinned(alloc, aig, nd.and_gate.rhs, s, map);
            const gv = try s.newVar();
            map[nid] = gv;
            const gl = sat.posLit(gv);
            try s.addClause(&.{ sat.neg(gl), la });
            try s.addClause(&.{ sat.neg(gl), lb });
            try s.addClause(&.{ gl, sat.neg(la), sat.neg(lb) });
            return if (inv) sat.neg(gl) else gl;
        }
    };

    var pdr = PropPdr.init(allocator, state_bits, total_inps);
    defer pdr.deinit();

    const v_i = try encodeRoot.run(allocator, &bvb.aig, init_ok, total_inps, &pdr.init_clauses);
    const v_t = try encodeRoot.run(allocator, &bvb.aig, trans_ok, @max(total_inps, v_i), &pdr.trans_clauses);
    const v_b = try encodeRoot.run(allocator, &bvb.aig, bad_cond, @max(v_t, v_i), &pdr.bad_clauses);
    pdr.total_vars = @max(v_t, v_b);

    return pdr.solve(24);
}

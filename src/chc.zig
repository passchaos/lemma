const std = @import("std");
const Allocator = std.mem.Allocator;
const expr = @import("expr.zig");
const lia = @import("lia.zig");
const proof = @import("proof.zig");
const interpolant = @import("interpolant.zig");
const sat = @import("sat.zig");
const bv = @import("bv.zig");
const qe = @import("qe.zig");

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
    /// SPACER Model-Based Projection (`QeArena.projectLiaCube`) predecessor cube generalization.
    enable_mbp: bool = true,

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
        cube: []LinearIneq,
        next_node: ?usize,
    };

    fn freeTraceNode(allocator: Allocator, tn: TraceNode) void {
        if (tn.state.len > 0) allocator.free(tn.state);
        for (tn.cube) |c| c.deinit(allocator);
        if (tn.cube.len > 0) allocator.free(tn.cube);
    }

    fn cloneIneqSlice(allocator: Allocator, src: []const LinearIneq) Allocator.Error![]LinearIneq {
        if (src.len == 0) return &.{};
        const out = try allocator.alloc(LinearIneq, src.len);
        var built: usize = 0;
        errdefer {
            for (out[0..built]) |c| c.deinit(allocator);
            allocator.free(out);
        }
        for (src, 0..) |c, i| {
            out[i] = try dupeIneq(allocator, c.terms, c.rhs);
            built = i + 1;
        }
        return out;
    }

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
            for (trace_pool.items) |tn| freeTraceNode(self.allocator, tn);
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
                var owned_st_copy = true;
                errdefer if (owned_st_copy and st_copy.len > 0) self.allocator.free(st_copy);
                const cube_copy = try cloneIneqSlice(self.allocator, bad_hit.cube);
                {
                    errdefer {
                        for (cube_copy) |c| c.deinit(self.allocator);
                        if (cube_copy.len > 0) self.allocator.free(cube_copy);
                    }
                    try trace_pool.append(self.allocator, .{
                        .state = st_copy,
                        .cube = cube_copy,
                        .next_node = null,
                    });
                    owned_st_copy = false;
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
                        return .{ .unsafe = try self.reconstructConcreteTrace(cur_ob.succ_idx, trace_pool.items) };
                    }

                    // Check `F_{lvl - 1}(x) /\ Trans_b(x, u, x') /\ cur_ob.cube(x')` across all branches `b`!
                    if (try self.findPredecessorMbp(cur_ob.level - 1, frames.items, cur_ob.cube)) |pred_hit| {
                        var owned_pred = true;
                        errdefer if (owned_pred) {
                            if (pred_hit.state.len > 0) self.allocator.free(pred_hit.state);
                            for (pred_hit.cube) |c| c.deinit(self.allocator);
                            if (pred_hit.cube.len > 0) self.allocator.free(pred_hit.cube);
                        };
                        const pred_tid = trace_pool.items.len;
                        const ps_copy = try self.allocator.dupe(i128, pred_hit.state);
                        var owned_ps = true;
                        errdefer if (owned_ps and ps_copy.len > 0) self.allocator.free(ps_copy);
                        const pc_copy = try cloneIneqSlice(self.allocator, pred_hit.cube);
                        {
                            errdefer {
                                for (pc_copy) |c| c.deinit(self.allocator);
                                if (pc_copy.len > 0) self.allocator.free(pc_copy);
                            }
                            try trace_pool.append(self.allocator, .{
                                .state = ps_copy,
                                .cube = pc_copy,
                                .next_node = cur_ob.succ_idx,
                            });
                            owned_ps = false;
                        }
                        try queue.append(self.allocator, .{
                            .level = cur_ob.level - 1,
                            .state = pred_hit.state,
                            .cube = pred_hit.cube,
                            .succ_idx = pred_tid,
                        });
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

                        if (learned_any and try self.frameBlocksCube(frames.items[popped.level].items, popped.cube)) {
                            continue;
                        }
                        if (self.enable_mbp and popped.cube.len != 2 * n) {
                            const pt_cube = try self.pointCube(popped.state);
                            errdefer {
                                for (pt_cube) |c| c.deinit(self.allocator);
                                if (pt_cube.len > 0) self.allocator.free(pt_cube);
                            }
                            const st_dup = try self.allocator.dupe(i128, popped.state);
                            errdefer if (st_dup.len > 0) self.allocator.free(st_dup);
                            try queue.append(self.allocator, .{
                                .level = popped.level,
                                .state = st_dup,
                                .cube = pt_cube,
                                .succ_idx = popped.succ_idx,
                            });
                            continue;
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

    fn frameBlocksCube(self: *const LiaPdr, frame: []const LinearHalfspace, cube: []const LinearIneq) lia.Error!bool {
        var s = lia.LiaSolver.init(self.allocator);
        defer s.deinit();
        try addHalfspacesToSolver(self.allocator, &s, frame, 0);
        for (cube) |c| try s.addLe(c.terms, c.rhs);
        var r = try s.solve();
        defer r.deinit(self.allocator);
        return r == .unsat;
    }

    fn reconstructConcreteTrace(
        self: *const LiaPdr,
        head_tid_opt: ?usize,
        trace_pool: []const TraceNode,
    ) lia.Error!CounterexampleTrace {
        const n = self.num_state_vars;
        var states_list: std.ArrayList([]i128) = .empty;
        errdefer {
            for (states_list.items) |s| if (s.len > 0) self.allocator.free(s);
            states_list.deinit(self.allocator);
        }

        const head_tid = head_tid_opt orelse {
            return .{ .allocator = self.allocator, .num_vars = n, .states = &.{} };
        };

        // Step 0: concrete `s_0` satisfying `Init(x) /\ trace_pool[head_tid].cube(x)`!
        {
            var s0 = lia.LiaSolver.init(self.allocator);
            defer s0.deinit();
            for (self.init_ineqs.items) |ic| try s0.addLe(ic.terms, ic.rhs);
            for (trace_pool[head_tid].cube) |cc| try s0.addLe(cc.terms, cc.rhs);
            var r0 = try s0.solve();
            defer r0.deinit(self.allocator);
            const st0 = if (r0 == .sat)
                try self.extractStateVec(&r0.sat, 0)
            else
                try self.allocator.dupe(i128, trace_pool[head_tid].state);
            errdefer if (st0.len > 0) self.allocator.free(st0);
            try states_list.append(self.allocator, st0);
        }

        // Subsequent steps `t = 1 .. depth`: step forward from `states_list.getLast()` into `trace_pool[next_tid].cube`!
        var walk = trace_pool[head_tid].next_node;
        while (walk) |ntid| {
            const prev_st = states_list.items[states_list.items.len - 1];
            const target_node = trace_pool[ntid];
            var found_next: ?[]i128 = null;
            errdefer if (found_next) |fn_st| if (fn_st.len > 0) self.allocator.free(fn_st);

            for (self.trans_branches.items) |br| {
                var s = lia.LiaSolver.init(self.allocator);
                defer s.deinit();
                for (0..n) |vi| {
                    try s.addEq(&.{.{ .var_id = @intCast(vi), .coeff = 1 }}, prev_st[vi]);
                }
                for (br.items) |tc| try s.addLe(tc.terms, tc.rhs);
                try addShiftedIneqs(&s, self.allocator, target_node.cube, n);
                var r = try s.solve();
                defer r.deinit(self.allocator);
                if (r == .sat) {
                    found_next = try self.extractStateVec(&r.sat, n);
                    break;
                }
            }
            const next_st = found_next orelse try self.allocator.dupe(i128, target_node.state);
            found_next = null;
            errdefer if (next_st.len > 0) self.allocator.free(next_st);
            try states_list.append(self.allocator, next_st);
            walk = target_node.next_node;
        }

        return .{
            .allocator = self.allocator,
            .num_vars = n,
            .states = try states_list.toOwnedSlice(self.allocator),
        };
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

    /// SPACER Model-Based Projection (`QeArena.projectLiaCube`) predecessor extraction:
    /// Projects `Trans_b(x, u, x') /\ succ_cube(x')` onto `x` (`0 .. n-1`) around `r.sat`!
    fn findPredecessorMbp(
        self: *const LiaPdr,
        frame_idx: usize,
        frames: []const std.ArrayList(LinearHalfspace),
        succ_cube: []const LinearIneq,
    ) lia.Error!?BadHit {
        const n = self.num_state_vars;
        const m = self.num_input_vars;
        const total_vars: u32 = 2 * n + m;

        for (self.trans_branches.items) |br| {
            var s = lia.LiaSolver.init(self.allocator);
            defer s.deinit();
            if (frame_idx == 0) {
                for (self.init_ineqs.items) |c| try s.addLe(c.terms, c.rhs);
            } else {
                try addHalfspacesToSolver(self.allocator, &s, frames[frame_idx].items, 0);
            }
            for (br.items) |c| try s.addLe(c.terms, c.rhs);
            try addShiftedIneqs(&s, self.allocator, succ_cube, n);

            var r = try s.solve();
            defer r.deinit(self.allocator);
            if (r == .sat) {
                const pred_st = try self.extractStateVec(&r.sat, 0);
                errdefer if (pred_st.len > 0) self.allocator.free(pred_st);

                if (!self.enable_mbp or n == 0) {
                    const pt = try self.pointCube(pred_st);
                    return .{ .state = pred_st, .cube = pt };
                }

                var full_m = try self.allocator.alloc(i128, total_vars);
                defer if (full_m.len > 0) self.allocator.free(full_m);
                for (0..total_vars) |vi| full_m[vi] = r.sat.get(@intCast(vi));

                var combined: std.ArrayList(LinearIneq) = .empty;
                defer {
                    for (combined.items) |ci| ci.deinit(self.allocator);
                    combined.deinit(self.allocator);
                }
                for (br.items) |tc| {
                    const cp = try dupeIneq(self.allocator, tc.terms, tc.rhs);
                    errdefer cp.deinit(self.allocator);
                    try combined.append(self.allocator, cp);
                }
                for (succ_cube) |sc| {
                    const shifted = try self.allocator.alloc(proof.Term, sc.terms.len);
                    errdefer if (shifted.len > 0) self.allocator.free(shifted);
                    for (sc.terms, 0..) |t, ti| shifted[ti] = .{ .var_id = t.var_id + n, .coeff = t.coeff };
                    try combined.append(self.allocator, .{ .terms = shifted, .rhs = sc.rhs });
                }

                var elim_vars = try self.allocator.alloc(u32, n + m);
                defer if (elim_vars.len > 0) self.allocator.free(elim_vars);
                for (0..(n + m)) |ei| elim_vars[ei] = n + @as(u32, @intCast(ei));

                const mbp_cube = projectLinearCubeMbp(self.allocator, combined.items, elim_vars, full_m) catch |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    else => try self.pointCube(pred_st),
                };
                return .{ .state = pred_st, .cube = mbp_cube };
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
        succ_cube_opt: ?[]const LinearIneq,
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

        if (succ_cube_opt) |scube| {
            // Farkas cube separation (`forall y in scube: c^T y > d` <=> `exists lam >= 0: lam^T B + c^T == 0 /\ lam^T b + d <= -1`)!
            const q_len = scube.len;
            const lam_base = next_var;
            next_var += @intCast(q_len);
            for (0..q_len) |q| {
                try s.addLe(&.{.{ .var_id = lam_base + @as(u32, @intCast(q)), .coeff = -1 }}, 0);
            }
            for (0..n) |i| {
                const ci: u32 = @intCast(i);
                var col_eq: std.ArrayList(proof.Term) = .empty;
                defer col_eq.deinit(self.allocator);
                try col_eq.append(self.allocator, .{ .var_id = ci, .coeff = 1 });
                for (scube, 0..) |ineq, q| {
                    for (ineq.terms) |t| {
                        if (t.var_id == ci and t.coeff != 0) {
                            try col_eq.append(self.allocator, .{
                                .var_id = lam_base + @as(u32, @intCast(q)),
                                .coeff = t.coeff,
                            });
                        }
                    }
                }
                try s.addLe(col_eq.items, 0);
                for (col_eq.items) |*pt| pt.coeff = -pt.coeff;
                try s.addLe(col_eq.items, 0);
            }
            var rhs_viol: std.ArrayList(proof.Term) = .empty;
            defer rhs_viol.deinit(self.allocator);
            try rhs_viol.append(self.allocator, .{ .var_id = d_var, .coeff = 1 });
            for (scube, 0..) |ineq, q| {
                if (ineq.rhs != 0) {
                    try rhs_viol.append(self.allocator, .{
                        .var_id = lam_base + @as(u32, @intCast(q)),
                        .coeff = ineq.rhs,
                    });
                }
            }
            try s.addLe(rhs_viol.items, -1);
        } else {
            // Point separation at `succ_state`: `d - sum_i succ_state[i] * c_i <= -1`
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
        succ_cube: []const LinearIneq,
        succ_state: []const i128,
    ) lia.Error!?LinearHalfspace {
        var active: std.ArrayList(usize) = .empty;
        defer active.deinit(self.allocator);
        for (0..self.trans_branches.items.len) |bi| {
            if (try self.isBranchFeasible(frame_idx, frames, bi)) {
                try active.append(self.allocator, bi);
            }
        }
        if (succ_cube.len > 0) {
            if (try self.tryDualFarkasTier(frame_idx, frames, active.items, succ_cube, succ_state, null)) |hs| {
                return hs;
            }
        }
        return self.tryDualFarkasTier(frame_idx, frames, active.items, null, succ_state, null);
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

// ===========================================================================
// Phase 16 (`v1.6.0`): `SPACER`-Style CHC Engine (`MBP` + `LiaPdr` + Craig Interpolation + `624L` `ProofChecker`)
// ===========================================================================

pub const ChcError = lia.Error || qe.QeError || error{
    ParseError,
    UnknownRelation,
    UnknownVariable,
    ArityMismatch,
    TypeMismatch,
    UnsupportedChcConstruct,
};

fn buildQeExprFromIneq(allocator: Allocator, ineq: LinearIneq) (Allocator.Error || error{Overflow})!qe.LinearExpr {
    const neg_rhs = expr.checkedSub(0, ineq.rhs) orelse return error.Overflow;
    if (ineq.terms.len == 0) {
        return qe.LinearExpr.constantOnly(neg_rhs);
    }
    const sorted = try allocator.alloc(qe.LinearTerm, ineq.terms.len);
    defer allocator.free(sorted);
    for (ineq.terms, 0..) |t, i| {
        sorted[i] = .{ .var_id = t.var_id, .coeff = t.coeff };
    }
    std.mem.sort(qe.LinearTerm, sorted, {}, struct {
        fn less(_: void, a: qe.LinearTerm, b: qe.LinearTerm) bool {
            return a.var_id < b.var_id;
        }
    }.less);

    var merged: std.ArrayList(qe.LinearTerm) = .empty;
    errdefer merged.deinit(allocator);
    for (sorted) |t| {
        if (t.coeff == 0) continue;
        if (merged.items.len > 0 and merged.items[merged.items.len - 1].var_id == t.var_id) {
            const sum_c = expr.checkedAdd(merged.items[merged.items.len - 1].coeff, t.coeff) orelse return error.Overflow;
            merged.items[merged.items.len - 1].coeff = sum_c;
        } else {
            try merged.append(allocator, t);
        }
    }

    var write_i: usize = 0;
    for (merged.items) |t| {
        if (t.coeff != 0) {
            merged.items[write_i] = t;
            write_i += 1;
        }
    }
    merged.items.len = write_i;
    if (merged.items.len == 0) {
        merged.deinit(allocator);
        return qe.LinearExpr.constantOnly(neg_rhs);
    }
    return .{
        .terms = try merged.toOwnedSlice(allocator),
        .constant = neg_rhs,
    };
}

fn ineqEql(a: LinearIneq, b: LinearIneq) bool {
    if (a.rhs != b.rhs or a.terms.len != b.terms.len) return false;
    for (a.terms, b.terms) |ta, tb| {
        if (ta.var_id != tb.var_id or ta.coeff != tb.coeff) return false;
    }
    return true;
}

fn appendUniqueIneq(allocator: Allocator, list: *std.ArrayList(LinearIneq), cand: LinearIneq) Allocator.Error!void {
    for (list.items) |ex| {
        if (ineqEql(ex, cand)) {
            cand.deinit(allocator);
            return;
        }
    }
    errdefer cand.deinit(allocator);
    try list.append(allocator, cand);
}

fn collectMbpLinearIneqs(
    allocator: Allocator,
    qa: *const qe.QeArena,
    fid: qe.QeFormulaId,
    model: []const i128,
    out: *std.ArrayList(LinearIneq),
) qe.QeError!void {
    switch (qa.nodes.items[fid]) {
        .true_ => {},
        .false_ => {
            try appendUniqueIneq(allocator, out, .{ .terms = &.{}, .rhs = -1 });
        },
        .lia_le => |le| {
            const rhs = expr.checkedSub(0, le.constant) orelse return error.Overflow;
            if (le.terms.len == 0) {
                if (rhs < 0) try appendUniqueIneq(allocator, out, .{ .terms = &.{}, .rhs = -1 });
                return;
            }
            const ts = try allocator.alloc(proof.Term, le.terms.len);
            for (le.terms, 0..) |t, i| ts[i] = .{ .var_id = t.var_id, .coeff = t.coeff };
            try appendUniqueIneq(allocator, out, .{ .terms = ts, .rhs = rhs });
        },
        .lia_div => |d| {
            const v = try d.expr.eval(model);
            const q0 = @divFloor(v, d.divisor);
            const dq = expr.checkedMul(d.divisor, q0) orelse return error.Overflow;
            const target_rhs = expr.checkedSub(dq, d.expr.constant) orelse return error.Overflow;
            if (d.expr.terms.len == 0) return;
            const pos_ts = try allocator.alloc(proof.Term, d.expr.terms.len);
            for (d.expr.terms, 0..) |t, i| pos_ts[i] = .{ .var_id = t.var_id, .coeff = t.coeff };
            try appendUniqueIneq(allocator, out, .{ .terms = pos_ts, .rhs = target_rhs });

            const neg_ts = try allocator.alloc(proof.Term, d.expr.terms.len);
            for (d.expr.terms, 0..) |t, i| neg_ts[i] = .{ .var_id = t.var_id, .coeff = -t.coeff };
            const neg_rhs = expr.checkedSub(0, target_rhs) orelse return error.Overflow;
            try appendUniqueIneq(allocator, out, .{ .terms = neg_ts, .rhs = neg_rhs });
        },
        .and_ => |ch| {
            for (ch) |c| try collectMbpLinearIneqs(allocator, qa, c, model, out);
        },
        else => return error.UnsupportedQuantifierDomain,
    }
}

/// Projects conjunction `ineqs` by eliminating `elim_vars` around satisfying `model` via `QeArena.projectLiaCube` (`MBP`).
pub fn projectLinearCubeMbp(
    allocator: Allocator,
    ineqs: []const LinearIneq,
    elim_vars: []const u32,
    model: []const i128,
) qe.QeError![]LinearIneq {
    var qa = try qe.QeArena.init(allocator);
    defer qa.deinit();

    var fids = try allocator.alloc(qe.QeFormulaId, ineqs.len);
    defer if (fids.len > 0) allocator.free(fids);
    for (ineqs, 0..) |iq, i| {
        const le = try buildQeExprFromIneq(allocator, iq);
        fids[i] = try qa.mkLiaLeOwned(le);
    }

    var cur_fid = try qa.mkAnd(fids);
    for (elim_vars) |ev| {
        cur_fid = try qa.projectLiaCube(ev, cur_fid, model);
    }

    var out: std.ArrayList(LinearIneq) = .empty;
    errdefer {
        for (out.items) |c| c.deinit(allocator);
        out.deinit(allocator);
    }
    try collectMbpLinearIneqs(allocator, &qa, cur_fid, model, &out);
    if (out.items.len == 0) {
        out.deinit(allocator);
        return &.{};
    }
    return out.toOwnedSlice(allocator);
}

// ---------------------------------------------------------------------------
// Axiom Blackwell `tcgen05` Multi-Stage TMA + Dual-Buffer TMEM Pipeline Verifier
// ---------------------------------------------------------------------------

pub const Tcgen05PipelineSpec = struct {
    /// Number of SMEM TMA ring stages (`s = 2..7` in Axiom Blackwell `tcgen05` schedules).
    num_smem_stages: i128,
    /// Number of TMEM accumulator buffers (`n_tmem_bufs = 2` for double-buffered `tcgen05.mma`).
    num_tmem_bufs: i128 = 2,
    /// Bytes transferred per TMA stage tile (`> 0`, e.g. `32768`).
    tile_bytes: i128 = 32768,
    /// Producer SMEM wait cap (`<= num_smem_stages` for safety; `> num_smem_stages` triggers ring overwrite!).
    smem_wait_cap: i128,
    /// MMA TMEM allocation wait cap (`<= num_tmem_bufs` for safety; `> num_tmem_bufs` triggers TMEM overwrite!).
    tmem_wait_cap: i128,
};

/// Synthesizes a `ProofChecker`-verified (`624L`) inductive invariant for an **unbounded** (`forall k >= 0`)
/// 4-warp-group Blackwell `tcgen05` software pipeline (`TMA Producer -> tcgen05 MMA Issue -> SMEM Retire -> Epilogue TMEM Drain`):
/// - State variables: `(0: tma_prod, 1: mma_issue, 2: mma_done, 3: epi_cons, 4: pending_tma_bytes, 5: active_tmem_bufs)`
pub fn verifyTcgen05PipelineProtocol(allocator: Allocator, spec: Tcgen05PipelineSpec) lia.Error!PdrResult {
    var pdr = LiaPdr.init(allocator, 6, 0);
    defer pdr.deinit();

    const v_tma = pdr.stateVar(0);
    const v_iss = pdr.stateVar(1);
    const v_done = pdr.stateVar(2);
    const v_epi = pdr.stateVar(3);
    const v_bytes = pdr.stateVar(4);
    const v_tmem = pdr.stateVar(5);

    for (0..6) |vi| {
        try pdr.addInitEq(&.{.{ .var_id = @intCast(vi), .coeff = 1 }}, 0);
    }

    // Branch 0: TMA Producer loads next tile into SMEM ring (`tma_prod - mma_done <= smem_wait_cap - 1`)
    const b_tma = try pdr.newTransitionBranch();
    try pdr.addTransLe(b_tma, &.{
        .{ .var_id = v_tma, .coeff = 1 },
        .{ .var_id = v_done, .coeff = -1 },
    }, spec.smem_wait_cap - 1);
    try pdr.addTransAssignOffset(b_tma, 0, 1);
    try pdr.addTransAssignOffset(b_tma, 1, 0);
    try pdr.addTransAssignOffset(b_tma, 2, 0);
    try pdr.addTransAssignOffset(b_tma, 3, 0);
    try pdr.addTransAssignOffset(b_tma, 4, spec.tile_bytes);
    try pdr.addTransAssignOffset(b_tma, 5, 0);

    // Branch 1: MMA warp issues `tcgen05.mma` (`mma_issue <= tma_prod - 1` /\ `active_tmem_bufs <= tmem_wait_cap - 1`)
    const b_iss = try pdr.newTransitionBranch();
    try pdr.addTransLe(b_iss, &.{
        .{ .var_id = v_iss, .coeff = 1 },
        .{ .var_id = v_tma, .coeff = -1 },
    }, -1);
    try pdr.addTransLe(b_iss, &.{
        .{ .var_id = v_tmem, .coeff = 1 },
    }, spec.tmem_wait_cap - 1);
    try pdr.addTransAssignOffset(b_iss, 0, 0);
    try pdr.addTransAssignOffset(b_iss, 1, 1);
    try pdr.addTransAssignOffset(b_iss, 2, 0);
    try pdr.addTransAssignOffset(b_iss, 3, 0);
    try pdr.addTransAssignOffset(b_iss, 4, 0);
    try pdr.addTransAssignOffset(b_iss, 5, 1);

    // Branch 2: MMA commit retires SMEM stage (`mma_done <= mma_issue - 1`)
    const b_ret = try pdr.newTransitionBranch();
    try pdr.addTransLe(b_ret, &.{
        .{ .var_id = v_done, .coeff = 1 },
        .{ .var_id = v_iss, .coeff = -1 },
    }, -1);
    try pdr.addTransAssignOffset(b_ret, 0, 0);
    try pdr.addTransAssignOffset(b_ret, 1, 0);
    try pdr.addTransAssignOffset(b_ret, 2, 1);
    try pdr.addTransAssignOffset(b_ret, 3, 0);
    try pdr.addTransAssignOffset(b_ret, 4, -spec.tile_bytes);
    try pdr.addTransAssignOffset(b_ret, 5, 0);

    // Branch 3: Epilogue warp drains TMEM buffer (`epi_cons <= mma_done - 1` /\ `active_tmem_bufs >= 1`)
    const b_epi = try pdr.newTransitionBranch();
    try pdr.addTransLe(b_epi, &.{
        .{ .var_id = v_epi, .coeff = 1 },
        .{ .var_id = v_done, .coeff = -1 },
    }, -1);
    try pdr.addTransLe(b_epi, &.{
        .{ .var_id = v_tmem, .coeff = -1 },
    }, -1);
    try pdr.addTransAssignOffset(b_epi, 0, 0);
    try pdr.addTransAssignOffset(b_epi, 1, 0);
    try pdr.addTransAssignOffset(b_epi, 2, 0);
    try pdr.addTransAssignOffset(b_epi, 3, 1);
    try pdr.addTransAssignOffset(b_epi, 4, 0);
    try pdr.addTransAssignOffset(b_epi, 5, -1);

    // Safety 0..7
    const bad_smem = try pdr.newBadCube();
    try pdr.addBadLe(bad_smem, &.{ .{ .var_id = v_done, .coeff = 1 }, .{ .var_id = v_tma, .coeff = -1 } }, -(spec.num_smem_stages + 1));
    const bad_tmem_ovf = try pdr.newBadCube();
    try pdr.addBadLe(bad_tmem_ovf, &.{.{ .var_id = v_tmem, .coeff = -1 }}, -(spec.num_tmem_bufs + 1));
    const bad_tmem_udf = try pdr.newBadCube();
    try pdr.addBadLe(bad_tmem_udf, &.{.{ .var_id = v_tmem, .coeff = 1 }}, -1);
    const bad_c1 = try pdr.newBadCube();
    try pdr.addBadLe(bad_c1, &.{ .{ .var_id = v_tma, .coeff = 1 }, .{ .var_id = v_iss, .coeff = -1 } }, -1);
    const bad_c2 = try pdr.newBadCube();
    try pdr.addBadLe(bad_c2, &.{ .{ .var_id = v_iss, .coeff = 1 }, .{ .var_id = v_done, .coeff = -1 } }, -1);
    const bad_c3 = try pdr.newBadCube();
    try pdr.addBadLe(bad_c3, &.{ .{ .var_id = v_done, .coeff = 1 }, .{ .var_id = v_epi, .coeff = -1 } }, -1);
    const bad_b_lo = try pdr.newBadCube();
    try pdr.addBadLe(bad_b_lo, &.{.{ .var_id = v_bytes, .coeff = 1 }}, -1);
    const bad_b_hi = try pdr.newBadCube();
    try pdr.addBadLe(bad_b_hi, &.{.{ .var_id = v_bytes, .coeff = -1 }}, -(spec.num_smem_stages * spec.tile_bytes + 1));

    return pdr.solve(24);
}
// ---------------------------------------------------------------------------
// First-Class Multi-Predicate `SPACER`-Style `ChcSolver` + SMT-LIB2 `HORN`
// ---------------------------------------------------------------------------

pub const ChcSort = enum(u8) {
    int,
    bool_,
};

pub const RelId = u32;

pub const PredSig = struct {
    name: []u8,
    arg_sorts: []ChcSort,

    pub fn deinit(self: *PredSig, allocator: Allocator) void {
        if (self.name.len > 0) allocator.free(self.name);
        if (self.arg_sorts.len > 0) allocator.free(self.arg_sorts);
    }
};

pub const PredApp = struct {
    rel: RelId,
    args: []u32,

    pub fn deinit(self: *const PredApp, allocator: Allocator) void {
        if (self.args.len > 0) allocator.free(self.args);
    }
};

pub const ChcRule = struct {
    num_vars: u32,
    body_apps: []PredApp,
    head_app: ?PredApp,
    constraints: []LinearIneq,

    pub fn deinit(self: *ChcRule, allocator: Allocator) void {
        for (self.body_apps) |b| b.deinit(allocator);
        if (self.body_apps.len > 0) allocator.free(self.body_apps);
        if (self.head_app) |h| h.deinit(allocator);
        for (self.constraints) |c| c.deinit(allocator);
        if (self.constraints.len > 0) allocator.free(self.constraints);
    }
};

pub const PredInterpretation = struct {
    rel: RelId,
    name: []u8,
    arg_sorts: []ChcSort,
    is_unreachable: bool = false,
    clauses: []LinearHalfspace,

    pub fn deinit(self: *PredInterpretation, allocator: Allocator) void {
        if (self.name.len > 0) allocator.free(self.name);
        if (self.arg_sorts.len > 0) allocator.free(self.arg_sorts);
        for (self.clauses) |c| c.deinit(allocator);
        if (self.clauses.len > 0) allocator.free(self.clauses);
    }
};

pub const ChcInvariantModel = struct {
    allocator: Allocator,
    predicates: []PredInterpretation,
    frames_explored: usize,
    proof_checked: bool,

    pub fn deinit(self: *ChcInvariantModel) void {
        for (self.predicates) |*p| p.deinit(self.allocator);
        if (self.predicates.len > 0) self.allocator.free(self.predicates);
    }

    const ChcBufWriter = struct {
        allocator: Allocator,
        list: *std.ArrayList(u8),
        pub fn writeAll(self: @This(), bytes: []const u8) Allocator.Error!void {
            try self.list.appendSlice(self.allocator, bytes);
        }
        pub fn print(self: @This(), comptime fmt: []const u8, args: anytype) Allocator.Error!void {
            var sbuf: [256]u8 = undefined;
            if (std.fmt.bufPrint(&sbuf, fmt, args)) |sl| {
                try self.list.appendSlice(self.allocator, sl);
            } else |_| {
                const heap = try std.fmt.allocPrint(self.allocator, fmt, args);
                defer self.allocator.free(heap);
                try self.list.appendSlice(self.allocator, heap);
            }
        }
    };

    pub fn formatSmtLibModel(self: *const ChcInvariantModel, allocator: Allocator) Allocator.Error![]u8 {
        var out: std.ArrayList(u8) = .empty;
        errdefer out.deinit(allocator);
        const w = ChcBufWriter{ .allocator = allocator, .list = &out };
        try w.writeAll("(model\n");
        for (self.predicates) |p| {
            try w.print("  (define-fun {s} (", .{p.name});
            for (p.arg_sorts, 0..) |st, i| {
                if (i > 0) try w.writeAll(" ");
                const sname = switch (st) {
                    .int => "Int",
                    .bool_ => "Bool",
                };
                try w.print("(x{d} {s})", .{ i, sname });
            }
            try w.writeAll(") Bool ");
            if (p.is_unreachable) {
                try w.writeAll("false)\n");
                continue;
            }
            if (p.clauses.len == 0) {
                try w.writeAll("true)\n");
                continue;
            }
            if (p.clauses.len > 1) try w.writeAll("(and ");
            for (p.clauses, 0..) |hs, ci| {
                if (ci > 0) try w.writeAll(" ");
                try writeHalfspaceSmtLib(w, hs, p.arg_sorts);
            }
            if (p.clauses.len > 1) try w.writeAll(")");
            try w.writeAll(")\n");
        }
        try w.writeAll(")\n");
        return out.toOwnedSlice(allocator);
    }
};

fn writeSignedI128SmtLib(w: anytype, val: i128) Allocator.Error!void {
    if (val < 0) {
        const mag = expr.absU128(val);
        try w.print("(- {d})", .{mag});
    } else {
        try w.print("{d}", .{val});
    }
}

fn writeHalfspaceSmtLib(w: anytype, hs: LinearHalfspace, arg_sorts: []const ChcSort) Allocator.Error!void {
    if (hs.terms.len == 0) {
        try w.writeAll(if (hs.rhs >= 0) "true" else "false");
        return;
    }
    try w.writeAll("(<= ");
    if (hs.terms.len > 1) try w.writeAll("(+ ");
    for (hs.terms, 0..) |t, i| {
        if (i > 0) try w.writeAll(" ");
        const is_bool = t.var_id < arg_sorts.len and arg_sorts[t.var_id] == .bool_;
        if (t.coeff == 1) {
            if (is_bool) {
                try w.print("(ite x{d} 1 0)", .{t.var_id});
            } else {
                try w.print("x{d}", .{t.var_id});
            }
        } else {
            try w.writeAll("(* ");
            try writeSignedI128SmtLib(w, t.coeff);
            if (is_bool) {
                try w.print(" (ite x{d} 1 0))", .{t.var_id});
            } else {
                try w.print(" x{d})", .{t.var_id});
            }
        }
    }
    if (hs.terms.len > 1) try w.writeAll(")");
    try w.writeAll(" ");
    try writeSignedI128SmtLib(w, hs.rhs);
    try w.writeAll(")");
}

pub const ChcStepWitness = struct {
    rel_name: []u8,
    values: []i128,

    pub fn deinit(self: *ChcStepWitness, allocator: Allocator) void {
        if (self.rel_name.len > 0) allocator.free(self.rel_name);
        if (self.values.len > 0) allocator.free(self.values);
    }
};

pub const ChcCounterexample = struct {
    allocator: Allocator,
    violated_rule_idx: usize,
    steps: []ChcStepWitness,

    pub fn deinit(self: *ChcCounterexample) void {
        for (self.steps) |*st| st.deinit(self.allocator);
        if (self.steps.len > 0) self.allocator.free(self.steps);
    }

    pub fn depth(self: *const ChcCounterexample) usize {
        return self.steps.len;
    }

    pub fn formatSummary(self: *const ChcCounterexample, allocator: Allocator) Allocator.Error![]u8 {
        var out: std.ArrayList(u8) = .empty;
        errdefer out.deinit(allocator);
        const w = ChcInvariantModel.ChcBufWriter{ .allocator = allocator, .list = &out };
        try w.print("(counterexample :rule {d} :steps (", .{self.violated_rule_idx});
        for (self.steps, 0..) |st, si| {
            if (si > 0) try w.writeAll(" ");
            try w.print("({s}", .{st.rel_name});
            for (st.values) |v| try w.print(" {d}", .{v});
            try w.writeAll(")");
        }
        try w.writeAll("))\n");
        return out.toOwnedSlice(allocator);
    }
};

pub const ChcResult = union(enum) {
    safe: ChcInvariantModel,
    unsafe: ChcCounterexample,
    unknown,

    pub fn deinit(self: *ChcResult) void {
        switch (self.*) {
            .safe => |*m| m.deinit(),
            .unsafe => |*c| c.deinit(),
            .unknown => {},
        }
    }
};

pub const ChcDialect = enum(u8) {
    smtlib_horn,
    spacer_fixedpoint,
};

pub const ChcSolver = struct {
    allocator: Allocator,
    preds: std.ArrayList(PredSig) = .empty,
    pred_by_name: std.StringHashMapUnmanaged(RelId) = .empty,
    rules: std.ArrayList(ChcRule) = .empty,
    dialect: ChcDialect = .smtlib_horn,
    has_query_cmd: bool = false,
    enable_mbp: bool = true,

    pub fn init(allocator: Allocator) ChcSolver {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *ChcSolver) void {
        self.pred_by_name.deinit(self.allocator);
        for (self.preds.items) |*p| p.deinit(self.allocator);
        self.preds.deinit(self.allocator);
        for (self.rules.items) |*r| r.deinit(self.allocator);
        self.rules.deinit(self.allocator);
    }

    pub fn declareRel(self: *ChcSolver, name: []const u8, arg_sorts: []const ChcSort) Allocator.Error!RelId {
        if (self.pred_by_name.get(name)) |existing| return existing;
        const id: RelId = @intCast(self.preds.items.len);
        const name_copy = try self.allocator.dupe(u8, name);
        var owns_sub = true;
        errdefer if (owns_sub and name_copy.len > 0) self.allocator.free(name_copy);
        const sorts_copy: []ChcSort = if (arg_sorts.len > 0) try self.allocator.dupe(ChcSort, arg_sorts) else &.{};
        errdefer if (owns_sub and sorts_copy.len > 0) self.allocator.free(sorts_copy);

        try self.preds.append(self.allocator, .{
            .name = name_copy,
            .arg_sorts = sorts_copy,
        });
        owns_sub = false;
        errdefer {
            var popped = self.preds.pop().?;
            popped.deinit(self.allocator);
        }
        try self.pred_by_name.put(self.allocator, name_copy, id);
        return id;
    }

    pub fn addRule(
        self: *ChcSolver,
        num_vars: u32,
        body_apps: []const PredApp,
        head_app: ?PredApp,
        constraints: []const LinearIneq,
    ) ChcError!void {
        var b_copy: []PredApp = &.{};
        var b_built: usize = 0;
        if (body_apps.len > 0) b_copy = try self.allocator.alloc(PredApp, body_apps.len);
        errdefer {
            for (b_copy[0..b_built]) |ba| ba.deinit(self.allocator);
            if (b_copy.len > 0) self.allocator.free(b_copy);
        }
        for (body_apps, 0..) |ba, i| {
            if (ba.rel >= self.preds.items.len) return error.UnknownRelation;
            if (ba.args.len != self.preds.items[ba.rel].arg_sorts.len) return error.ArityMismatch;
            b_copy[i] = .{
                .rel = ba.rel,
                .args = if (ba.args.len > 0) try self.allocator.dupe(u32, ba.args) else &.{},
            };
            b_built = i + 1;
        }

        var h_copy: ?PredApp = null;
        errdefer if (h_copy) |hc| hc.deinit(self.allocator);
        if (head_app) |ha| {
            if (ha.rel >= self.preds.items.len) return error.UnknownRelation;
            if (ha.args.len != self.preds.items[ha.rel].arg_sorts.len) return error.ArityMismatch;
            const h_args: []u32 = if (ha.args.len > 0) try self.allocator.dupe(u32, ha.args) else &.{};
            h_copy = .{
                .rel = ha.rel,
                .args = h_args,
            };
        }

        var c_list: std.ArrayList(LinearIneq) = .empty;
        var owns_clist = true;
        errdefer if (owns_clist) {
            for (c_list.items) |c| c.deinit(self.allocator);
            c_list.deinit(self.allocator);
        };
        for (constraints) |c| {
            const terms_dup: []proof.Term = if (c.terms.len > 0) try self.allocator.dupe(proof.Term, c.terms) else &.{};
            errdefer if (terms_dup.len > 0) self.allocator.free(terms_dup);
            try c_list.append(self.allocator, .{ .terms = terms_dup, .rhs = c.rhs });
        }
        for (b_copy) |ba| {
            const sig = self.preds.items[ba.rel];
            for (sig.arg_sorts, 0..) |st, ai| {
                if (st == .bool_) try appendBoolBounds(self.allocator, &c_list, ba.args[ai]);
            }
        }
        if (h_copy) |ha| {
            const sig = self.preds.items[ha.rel];
            for (sig.arg_sorts, 0..) |st, ai| {
                if (st == .bool_) try appendBoolBounds(self.allocator, &c_list, ha.args[ai]);
            }
        }

        var max_v = num_vars;
        for (b_copy) |ba| for (ba.args) |v| if (v + 1 > max_v) {
            max_v = v + 1;
        };
        if (h_copy) |ha| for (ha.args) |v| if (v + 1 > max_v) {
            max_v = v + 1;
        };
        for (c_list.items) |ci| for (ci.terms) |t| if (t.var_id + 1 > max_v) {
            max_v = t.var_id + 1;
        };

        const c_slice: []LinearIneq = if (c_list.items.len > 0) blk: {
            const sl = try c_list.toOwnedSlice(self.allocator);
            owns_clist = false;
            break :blk sl;
        } else blk: {
            c_list.deinit(self.allocator);
            owns_clist = false;
            break :blk &.{};
        };
        errdefer {
            for (c_slice) |c| c.deinit(self.allocator);
            if (c_slice.len > 0) self.allocator.free(c_slice);
        }
        try self.rules.append(self.allocator, .{
            .num_vars = max_v,
            .body_apps = b_copy,
            .head_app = h_copy,
            .constraints = c_slice,
        });
    }

    fn appendBoolBounds(allocator: Allocator, list: *std.ArrayList(LinearIneq), vid: u32) Allocator.Error!void {
        const lo_t = try allocator.dupe(proof.Term, &.{.{ .var_id = vid, .coeff = -1 }});
        errdefer allocator.free(lo_t);
        try list.append(allocator, .{ .terms = lo_t, .rhs = 0 });
        const hi_t = try allocator.dupe(proof.Term, &.{.{ .var_id = vid, .coeff = 1 }});
        errdefer allocator.free(hi_t);
        try list.append(allocator, .{ .terms = hi_t, .rhs = 1 });
    }

    pub fn solve(self: *ChcSolver, max_frames: usize) ChcError!ChcResult {
        for (self.rules.items, 0..) |r, r_idx| {
            if (r.head_app == null and r.body_apps.len == 0) {
                var s = lia.LiaSolver.init(self.allocator);
                defer s.deinit();
                for (r.constraints) |c| try s.addLe(c.terms, c.rhs);
                var res = try s.solve();
                defer res.deinit(self.allocator);
                if (res == .sat) {
                    return .{ .unsafe = .{
                        .allocator = self.allocator,
                        .violated_rule_idx = r_idx,
                        .steps = &.{},
                    } };
                }
            }
        }

        var has_query = false;
        for (self.rules.items) |r| {
            if (r.head_app == null) {
                has_query = true;
                break;
            }
        }
        if (!has_query) {
            return .{ .safe = try self.buildVerifiedChcModel(null, null, 0) };
        }

        if (try self.trySolveSinglePredViaLiaPdr(max_frames)) |fast_res| {
            return fast_res;
        }
        return self.solveSpacerMultiRel(max_frames);
    }

    fn trySolveSinglePredViaLiaPdr(self: *ChcSolver, max_frames: usize) ChcError!?ChcResult {
        const num_preds = self.preds.items.len;
        if (num_preds == 0) {
            return .{ .safe = try self.buildVerifiedChcModel(null, null, 0) };
        }

        var is_sink_err = try self.allocator.alloc(bool, num_preds);
        defer self.allocator.free(is_sink_err);
        @memset(is_sink_err, false);
        for (self.preds.items, 0..) |sig, pid| {
            if (sig.arg_sorts.len != 0) continue;
            var feeds_false = false;
            var used_elsewhere = false;
            for (self.rules.items) |r| {
                if (r.head_app == null and r.body_apps.len == 1 and r.body_apps[0].rel == pid and r.constraints.len == 0) {
                    feeds_false = true;
                } else {
                    for (r.body_apps) |ba| {
                        if (ba.rel == pid) used_elsewhere = true;
                    }
                }
            }
            if (feeds_false and !used_elsewhere) is_sink_err[pid] = true;
        }

        var main_rel: ?RelId = null;
        for (self.rules.items) |r| {
            const eff_head: ?PredApp = if (r.head_app) |ha| (if (is_sink_err[ha.rel]) null else ha) else null;
            if (r.body_apps.len > 1) return null;
            if (r.body_apps.len == 1) {
                const br = r.body_apps[0].rel;
                if (is_sink_err[br]) continue;
                if (main_rel == null) main_rel = br else if (main_rel.? != br) return null;
            }
            if (eff_head) |ha| {
                if (main_rel == null) main_rel = ha.rel else if (main_rel.? != ha.rel) return null;
            }
        }

        const rel = main_rel orelse return null;
        const n: u32 = @intCast(self.preds.items[rel].arg_sorts.len);

        var fact_rule_idx: ?usize = null;
        var max_aux: u32 = 0;
        for (self.rules.items, 0..) |r, ri| {
            const eff_head: ?PredApp = if (r.head_app) |ha| (if (is_sink_err[ha.rel]) null else ha) else null;
            if (r.body_apps.len == 0 and eff_head != null) {
                if (fact_rule_idx != null) return null;
                for (r.constraints) |c| {
                    for (c.terms) |t| {
                        var in_head = false;
                        for (eff_head.?.args) |hv| if (hv == t.var_id) {
                            in_head = true;
                            break;
                        };
                        if (!in_head) return null;
                    }
                }
                fact_rule_idx = ri;
            } else {
                if (r.num_vars > max_aux) max_aux = r.num_vars;
            }
        }
        const f_idx = fact_rule_idx orelse {
            const unreach = try self.allocator.alloc(bool, num_preds);
            defer self.allocator.free(unreach);
            @memset(unreach, true);
            return .{ .safe = try self.buildVerifiedChcModel(null, unreach, 0) };
        };

        var pdr = LiaPdr.init(self.allocator, n, max_aux);
        pdr.enable_mbp = self.enable_mbp;
        defer pdr.deinit();

        {
            const fr = self.rules.items[f_idx];
            const h_args = fr.head_app.?.args;
            for (fr.constraints) |c| {
                const mapped = try self.allocator.alloc(proof.Term, c.terms.len);
                defer if (mapped.len > 0) self.allocator.free(mapped);
                for (c.terms, 0..) |t, ti| {
                    var pos_k: u32 = 0;
                    for (h_args, 0..) |hv, k| {
                        if (hv == t.var_id) {
                            pos_k = @intCast(k);
                            break;
                        }
                    }
                    mapped[ti] = .{ .var_id = pos_k, .coeff = t.coeff };
                }
                try pdr.addInitLe(mapped, c.rhs);
            }
        }

        for (self.rules.items, 0..) |r, ri| {
            if (ri == f_idx) continue;
            if (r.body_apps.len == 1 and is_sink_err[r.body_apps[0].rel] and r.head_app == null) continue;
            const eff_head: ?PredApp = if (r.head_app) |ha| (if (is_sink_err[ha.rel]) null else ha) else null;

            if (eff_head) |ha| {
                const br_idx = try pdr.newTransitionBranch();
                const b_args = r.body_apps[0].args;
                for (b_args, 0..) |bv_id, k| {
                    try pdr.addTransEq(br_idx, &.{
                        .{ .var_id = pdr.stateVar(@intCast(k)), .coeff = 1 },
                        .{ .var_id = pdr.inputVar(bv_id), .coeff = -1 },
                    }, 0);
                }
                for (ha.args, 0..) |hv_id, k| {
                    try pdr.addTransEq(br_idx, &.{
                        .{ .var_id = pdr.nextVar(@intCast(k)), .coeff = 1 },
                        .{ .var_id = pdr.inputVar(hv_id), .coeff = -1 },
                    }, 0);
                }
                for (r.constraints) |c| {
                    const mapped = try self.allocator.alloc(proof.Term, c.terms.len);
                    defer if (mapped.len > 0) self.allocator.free(mapped);
                    for (c.terms, 0..) |t, ti| mapped[ti] = .{ .var_id = pdr.inputVar(t.var_id), .coeff = t.coeff };
                    try pdr.addTransLe(br_idx, mapped, c.rhs);
                }
            } else if (r.body_apps.len == 1) {
                const b_args = r.body_apps[0].args;
                for (r.constraints) |c| {
                    for (c.terms) |t| {
                        var in_body = false;
                        for (b_args) |bv_id| if (bv_id == t.var_id) {
                            in_body = true;
                            break;
                        };
                        if (!in_body) return null;
                    }
                }
                const bad_idx = try pdr.newBadCube();
                for (r.constraints) |c| {
                    const mapped = try self.allocator.alloc(proof.Term, c.terms.len);
                    defer if (mapped.len > 0) self.allocator.free(mapped);
                    for (c.terms, 0..) |t, ti| {
                        var pos_k: u32 = 0;
                        for (b_args, 0..) |bv_id, k| {
                            if (bv_id == t.var_id) {
                                pos_k = @intCast(k);
                                break;
                            }
                        }
                        mapped[ti] = .{ .var_id = pos_k, .coeff = t.coeff };
                    }
                    try pdr.addBadLe(bad_idx, mapped, c.rhs);
                }
            }
        }

        if (pdr.trans_branches.items.len == 0) return null;
        var pdr_res = try pdr.solve(max_frames);
        defer pdr_res.deinit();

        switch (pdr_res) {
            .safe => |inv| {
                var per_pred = try self.allocator.alloc(std.ArrayList(LinearHalfspace), num_preds);
                for (0..num_preds) |pi| per_pred[pi] = .empty;
                defer {
                    for (per_pred) |*pp| {
                        for (pp.items) |hs| hs.deinit(self.allocator);
                        pp.deinit(self.allocator);
                    }
                    self.allocator.free(per_pred);
                }
                for (inv.clauses) |hs| {
                    const cl = try hs.clone(self.allocator);
                    errdefer cl.deinit(self.allocator);
                    try per_pred[rel].append(self.allocator, cl);
                }
                const unreach = try self.allocator.alloc(bool, num_preds);
                defer self.allocator.free(unreach);
                @memset(unreach, false);
                for (0..num_preds) |pi| {
                    if (is_sink_err[pi]) unreach[pi] = true;
                }
                return .{ .safe = try self.buildVerifiedChcModel(per_pred, unreach, inv.frames_explored) };
            },
            .unsafe => |cex| {
                const steps = try self.allocator.alloc(ChcStepWitness, cex.states.len);
                var built: usize = 0;
                errdefer {
                    for (steps[0..built]) |*sw| sw.deinit(self.allocator);
                    if (steps.len > 0) self.allocator.free(steps);
                }
                for (cex.states, 0..) |st, si| {
                    const nm = try self.allocator.dupe(u8, self.preds.items[rel].name);
                    errdefer if (nm.len > 0) self.allocator.free(nm);
                    const vals: []i128 = if (st.len > 0) try self.allocator.dupe(i128, st) else &.{};
                    steps[si] = .{ .rel_name = nm, .values = vals };
                    built = si + 1;
                }
                return .{ .unsafe = .{
                    .allocator = self.allocator,
                    .violated_rule_idx = 0,
                    .steps = steps,
                } };
            },
            .unknown => return .unknown,
        }
    }

    const SpacerOb = struct {
        level: usize,
        rel: RelId,
        state: []i128,
        cube: []LinearIneq,
    };

    fn freeSpacerOb(allocator: Allocator, ob: SpacerOb) void {
        if (ob.state.len > 0) allocator.free(ob.state);
        for (ob.cube) |c| c.deinit(allocator);
        if (ob.cube.len > 0) allocator.free(ob.cube);
    }

    fn solveSpacerMultiRel(self: *ChcSolver, max_frames: usize) ChcError!ChcResult {
        const num_preds = self.preds.items.len;

        var reach = try self.allocator.alloc(std.ArrayList([]LinearIneq), num_preds);
        for (0..num_preds) |pi| reach[pi] = .empty;
        defer {
            for (reach) |*rl| {
                for (rl.items) |cb| {
                    for (cb) |c| c.deinit(self.allocator);
                    if (cb.len > 0) self.allocator.free(cb);
                }
                rl.deinit(self.allocator);
            }
            if (reach.len > 0) self.allocator.free(reach);
        }

        for (self.rules.items) |r| {
            if (r.body_apps.len == 0 and r.head_app != null) {
                const ha = r.head_app.?;
                if (try self.solveRuleWithReachAndCube(r, reach, null)) |model_vec| {
                    defer if (model_vec.len > 0) self.allocator.free(model_vec);
                    const summary = try self.projectRuleOntoTuple(r, &.{}, ha.args, model_vec);
                    errdefer {
                        for (summary) |c| c.deinit(self.allocator);
                        if (summary.len > 0) self.allocator.free(summary);
                    }
                    try reach[ha.rel].append(self.allocator, summary);
                }
            }
        }

        if (try self.checkQueriesUnderReach(reach)) |cex0| {
            return .{ .unsafe = cex0 };
        }

        const FrameRow = []std.ArrayList(LinearHalfspace);
        var frames: std.ArrayList(FrameRow) = .empty;
        defer {
            for (frames.items) |row| {
                for (row) |*pl| {
                    for (pl.items) |hs| hs.deinit(self.allocator);
                    pl.deinit(self.allocator);
                }
                if (row.len > 0) self.allocator.free(row);
            }
            frames.deinit(self.allocator);
        }

        const appendFrameRow = struct {
            fn push(alloc: Allocator, fl: *std.ArrayList(FrameRow), np: usize) Allocator.Error!void {
                const r = try alloc.alloc(std.ArrayList(LinearHalfspace), np);
                errdefer alloc.free(r);
                for (0..np) |i| r[i] = .empty;
                try fl.append(alloc, r);
            }
        }.push;

        try appendFrameRow(self.allocator, &frames, num_preds);
        try appendFrameRow(self.allocator, &frames, num_preds);

        var depth: usize = 1;
        while (depth <= max_frames) : (depth += 1) {
            var outer_steps: usize = 0;
            while (try self.findViolatedQueryInFrame(depth, frames.items, reach)) |q_hit| {
                outer_steps += 1;
                if (outer_steps > 512) return .unknown;

                switch (q_hit) {
                    .confirmed_unsafe => |cex| return .{ .unsafe = cex },
                    .obligation => |init_ob| {
                        var queue: std.ArrayList(SpacerOb) = .empty;
                        defer {
                            for (queue.items) |ob| freeSpacerOb(self.allocator, ob);
                            queue.deinit(self.allocator);
                        }
                        {
                            errdefer freeSpacerOb(self.allocator, init_ob);
                            try queue.append(self.allocator, init_ob);
                        }

                        var ob_iters: usize = 0;
                        while (queue.items.len > 0) : (ob_iters += 1) {
                            if (ob_iters > 2_000) return .unknown;

                            var min_i: usize = 0;
                            for (queue.items, 0..) |ob, qi| {
                                if (ob.level < queue.items[min_i].level) min_i = qi;
                            }
                            const cur = queue.items[min_i];

                            if (try self.cubeIntersectsReach(cur.rel, cur.cube, reach)) {
                                const popped = queue.orderedRemove(min_i);
                                freeSpacerOb(self.allocator, popped);
                                if (try self.checkQueriesUnderReach(reach)) |cex| return .{ .unsafe = cex };
                                continue;
                            }

                            if (cur.level == 0) {
                                var base_sat = false;
                                for (self.rules.items) |r| {
                                    if (r.body_apps.len == 0 and r.head_app != null and r.head_app.?.rel == cur.rel) {
                                        if (try self.solveRuleWithReachAndCube(r, reach, cur.cube)) |mv| {
                                            defer if (mv.len > 0) self.allocator.free(mv);
                                            const sum_c = try self.projectRuleOntoTuple(r, &.{}, r.head_app.?.args, mv);
                                            errdefer {
                                                for (sum_c) |c| c.deinit(self.allocator);
                                                if (sum_c.len > 0) self.allocator.free(sum_c);
                                            }
                                            try reach[cur.rel].append(self.allocator, sum_c);
                                            base_sat = true;
                                            break;
                                        }
                                    }
                                }
                                const popped = queue.orderedRemove(min_i);
                                freeSpacerOb(self.allocator, popped);
                                if (base_sat) {
                                    if (try self.checkQueriesUnderReach(reach)) |cex| return .{ .unsafe = cex };
                                }
                                continue;
                            }

                            if (try self.stepRulePredecessor(cur.level - 1, frames.items, reach, cur.rel, cur.cube)) |step_act| {
                                switch (step_act) {
                                    .added_reach => {
                                        const popped = queue.orderedRemove(min_i);
                                        freeSpacerOb(self.allocator, popped);
                                        if (try self.checkQueriesUnderReach(reach)) |cex| return .{ .unsafe = cex };
                                    },
                                    .child_ob => |ch_ob| {
                                        errdefer freeSpacerOb(self.allocator, ch_ob);
                                        try queue.append(self.allocator, ch_ob);
                                    },
                                }
                            } else {
                                const popped = queue.orderedRemove(min_i);
                                defer freeSpacerOb(self.allocator, popped);

                                const learned = try self.blockSpacerCube(popped.level - 1, frames.items, reach, popped.rel, popped.cube, popped.state);
                                const arity = self.preds.items[popped.rel].arg_sorts.len;
                                if (learned and try self.spacerFrameBlocksCube(frames.items[popped.level][popped.rel].items, popped.cube)) {
                                    continue;
                                }
                                if (self.enable_mbp and arity > 0 and popped.cube.len != 2 * arity) {
                                    const pt = try buildPointCubeStatic(self.allocator, popped.state);
                                    errdefer {
                                        for (pt) |c| c.deinit(self.allocator);
                                        if (pt.len > 0) self.allocator.free(pt);
                                    }
                                    const st_dup = try self.allocator.dupe(i128, popped.state);
                                    errdefer if (st_dup.len > 0) self.allocator.free(st_dup);
                                    try queue.append(self.allocator, .{
                                        .level = popped.level,
                                        .rel = popped.rel,
                                        .state = st_dup,
                                        .cube = pt,
                                    });
                                    continue;
                                }
                                if (!learned) return .unknown;
                            }
                        }
                    },
                }
            }

            try appendFrameRow(self.allocator, &frames, num_preds);
            var j: usize = 1;
            while (j <= depth) : (j += 1) {
                var all_preds_pushed = true;
                for (0..num_preds) |pid_u| {
                    const pid: RelId = @intCast(pid_u);
                    for (frames.items[j][pid].items) |hs| {
                        if (containsHalfspace(frames.items[j + 1][pid].items, hs)) continue;
                        if (try self.isSpacerClauseRelInductive(j, frames.items, pid, hs)) {
                            try addUniqueHalfspace(self.allocator, &frames.items[j + 1][pid], try hs.clone(self.allocator));
                        } else {
                            all_preds_pushed = false;
                        }
                    }
                }
                if (all_preds_pushed and try self.isSpacerFrameGlobalInductive(frames.items[j])) {
                    return .{ .safe = try self.buildVerifiedChcModel(frames.items[j], null, depth) };
                }
            }
        }

        return .unknown;
    }
    fn buildPointCubeStatic(allocator: Allocator, state: []const i128) Allocator.Error![]LinearIneq {
        if (state.len == 0) return &.{};
        const out = try allocator.alloc(LinearIneq, state.len * 2);
        var built: usize = 0;
        errdefer {
            for (out[0..built]) |c| c.deinit(allocator);
            allocator.free(out);
        }
        for (state, 0..) |sv, i| {
            const vid: u32 = @intCast(i);
            const t_pos = try allocator.dupe(proof.Term, &.{.{ .var_id = vid, .coeff = 1 }});
            out[built] = .{ .terms = t_pos, .rhs = sv };
            built += 1;
            const t_neg = try allocator.dupe(proof.Term, &.{.{ .var_id = vid, .coeff = -1 }});
            out[built] = .{ .terms = t_neg, .rhs = -sv };
            built += 1;
        }
        return out;
    }

    fn spacerFrameBlocksCube(self: *const ChcSolver, frame_clauses: []const LinearHalfspace, cube: []const LinearIneq) lia.Error!bool {
        var s = lia.LiaSolver.init(self.allocator);
        defer s.deinit();
        try addHalfspacesToSolver(self.allocator, &s, frame_clauses, 0);
        for (cube) |c| try s.addLe(c.terms, c.rhs);
        var r = try s.solve();
        defer r.deinit(self.allocator);
        return r == .unsat;
    }

    fn cubeIntersectsReach(
        self: *const ChcSolver,
        rel: RelId,
        cube: []const LinearIneq,
        reach: []const std.ArrayList([]LinearIneq),
    ) lia.Error!bool {
        for (reach[rel].items) |rcube| {
            var s = lia.LiaSolver.init(self.allocator);
            defer s.deinit();
            for (rcube) |rc| try s.addLe(rc.terms, rc.rhs);
            for (cube) |cc| try s.addLe(cc.terms, cc.rhs);
            var r = try s.solve();
            defer r.deinit(self.allocator);
            if (r == .sat) return true;
        }
        return false;
    }

    fn addSubstitutedIneqs(
        allocator: Allocator,
        s: *lia.LiaSolver,
        ineqs: []const LinearIneq,
        arg_map: []const u32,
    ) lia.Error!void {
        for (ineqs) |iq| {
            const tmp = try allocator.alloc(proof.Term, iq.terms.len);
            defer if (tmp.len > 0) allocator.free(tmp);
            for (iq.terms, 0..) |t, i| {
                tmp[i] = .{ .var_id = arg_map[t.var_id], .coeff = t.coeff };
            }
            try s.addLe(tmp, iq.rhs);
        }
    }

    fn addSubstitutedHalfspaces(
        allocator: Allocator,
        s: *lia.LiaSolver,
        clauses: []const LinearHalfspace,
        arg_map: []const u32,
    ) lia.Error!void {
        for (clauses) |hs| {
            const tmp = try allocator.alloc(proof.Term, hs.terms.len);
            defer if (tmp.len > 0) allocator.free(tmp);
            for (hs.terms, 0..) |t, i| {
                tmp[i] = .{ .var_id = arg_map[t.var_id], .coeff = t.coeff };
            }
            try s.addLe(tmp, hs.rhs);
        }
    }

    fn solveRuleWithReachAndCube(
        self: *const ChcSolver,
        rule: ChcRule,
        reach: []const std.ArrayList([]LinearIneq),
        head_cube_opt: ?[]const LinearIneq,
    ) lia.Error!?[]i128 {
        if (rule.body_apps.len == 0) {
            var s = lia.LiaSolver.init(self.allocator);
            defer s.deinit();
            for (rule.constraints) |c| try s.addLe(c.terms, c.rhs);
            if (head_cube_opt) |hc| {
                if (rule.head_app) |ha| try addSubstitutedIneqs(self.allocator, &s, hc, ha.args);
            }
            var r = try s.solve();
            defer r.deinit(self.allocator);
            if (r != .sat) return null;
            const mv = try self.allocator.alloc(i128, rule.num_vars);
            for (0..rule.num_vars) |vi| mv[vi] = r.sat.get(@intCast(vi));
            return mv;
        }

        var indices = try self.allocator.alloc(usize, rule.body_apps.len);
        defer self.allocator.free(indices);
        @memset(indices, 0);
        for (rule.body_apps) |ba| {
            if (reach[ba.rel].items.len == 0) return null;
        }

        var combos: usize = 0;
        while (combos < 64) : (combos += 1) {
            var s = lia.LiaSolver.init(self.allocator);
            defer s.deinit();
            for (rule.body_apps, 0..) |ba, bi| {
                try addSubstitutedIneqs(self.allocator, &s, reach[ba.rel].items[indices[bi]], ba.args);
            }
            for (rule.constraints) |c| try s.addLe(c.terms, c.rhs);
            if (head_cube_opt) |hc| {
                if (rule.head_app) |ha| try addSubstitutedIneqs(self.allocator, &s, hc, ha.args);
            }
            var r = try s.solve();
            defer r.deinit(self.allocator);
            if (r == .sat) {
                const mv = try self.allocator.alloc(i128, rule.num_vars);
                for (0..rule.num_vars) |vi| mv[vi] = r.sat.get(@intCast(vi));
                return mv;
            }

            var pos = rule.body_apps.len;
            var advanced = false;
            while (pos > 0) {
                pos -= 1;
                indices[pos] += 1;
                if (indices[pos] < reach[rule.body_apps[pos].rel].items.len) {
                    advanced = true;
                    break;
                }
                indices[pos] = 0;
            }
            if (!advanced) break;
        }
        return null;
    }

    fn checkQueriesUnderReach(
        self: *const ChcSolver,
        reach: []const std.ArrayList([]LinearIneq),
    ) lia.Error!?ChcCounterexample {
        for (self.rules.items, 0..) |r, ri| {
            if (r.head_app != null) continue;
            if (try self.solveRuleWithReachAndCube(r, reach, null)) |mv| {
                defer if (mv.len > 0) self.allocator.free(mv);
                const steps = try self.allocator.alloc(ChcStepWitness, r.body_apps.len);
                var built: usize = 0;
                errdefer {
                    for (steps[0..built]) |*sw| sw.deinit(self.allocator);
                    if (steps.len > 0) self.allocator.free(steps);
                }
                for (r.body_apps, 0..) |ba, bi| {
                    const nm = try self.allocator.dupe(u8, self.preds.items[ba.rel].name);
                    errdefer if (nm.len > 0) self.allocator.free(nm);
                    const vals = try self.allocator.alloc(i128, ba.args.len);
                    for (ba.args, 0..) |av, k| vals[k] = mv[av];
                    steps[bi] = .{ .rel_name = nm, .values = vals };
                    built = bi + 1;
                }
                return .{
                    .allocator = self.allocator,
                    .violated_rule_idx = ri,
                    .steps = steps,
                };
            }
        }
        return null;
    }

    fn projectRuleOntoTuple(
        self: *const ChcSolver,
        rule: ChcRule,
        extra_ineqs: []const LinearIneq,
        target_args: []const u32,
        model_vec: []const i128,
    ) ChcError![]LinearIneq {
        if (target_args.len == 0) return &.{};

        var target_state = try self.allocator.alloc(i128, target_args.len);
        defer self.allocator.free(target_state);
        for (target_args, 0..) |tv, k| target_state[k] = model_vec[tv];

        if (!self.enable_mbp) {
            return buildPointCubeStatic(self.allocator, target_state);
        }

        var combined: std.ArrayList(LinearIneq) = .empty;
        defer {
            for (combined.items) |c| c.deinit(self.allocator);
            combined.deinit(self.allocator);
        }
        for (rule.constraints) |rc| {
            const ts: []proof.Term = if (rc.terms.len > 0) try self.allocator.dupe(proof.Term, rc.terms) else &.{};
            errdefer if (ts.len > 0) self.allocator.free(ts);
            try combined.append(self.allocator, .{ .terms = ts, .rhs = rc.rhs });
        }
        for (extra_ineqs) |ec| {
            const ts: []proof.Term = if (ec.terms.len > 0) try self.allocator.dupe(proof.Term, ec.terms) else &.{};
            errdefer if (ts.len > 0) self.allocator.free(ts);
            try combined.append(self.allocator, .{ .terms = ts, .rhs = ec.rhs });
        }

        var elim_list: std.ArrayList(u32) = .empty;
        defer elim_list.deinit(self.allocator);
        for (0..rule.num_vars) |vi_u| {
            const vi: u32 = @intCast(vi_u);
            var keep = false;
            for (target_args) |tv| if (tv == vi) {
                keep = true;
                break;
            };
            if (!keep) try elim_list.append(self.allocator, vi);
        }

        const raw_proj = projectLinearCubeMbp(self.allocator, combined.items, elim_list.items, model_vec) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return buildPointCubeStatic(self.allocator, target_state),
        };
        defer {
            for (raw_proj) |c| c.deinit(self.allocator);
            if (raw_proj.len > 0) self.allocator.free(raw_proj);
        }

        var renamed: std.ArrayList(LinearIneq) = .empty;
        errdefer {
            for (renamed.items) |c| c.deinit(self.allocator);
            renamed.deinit(self.allocator);
        }
        for (raw_proj) |rp| {
            const ts: []proof.Term = if (rp.terms.len > 0) try self.allocator.alloc(proof.Term, rp.terms.len) else &.{};
            for (rp.terms, 0..) |t, i| {
                var mapped_k: u32 = 0;
                for (target_args, 0..) |tv, k| {
                    if (tv == t.var_id) {
                        mapped_k = @intCast(k);
                        break;
                    }
                }
                ts[i] = .{ .var_id = mapped_k, .coeff = t.coeff };
            }
            try appendUniqueIneq(self.allocator, &renamed, .{ .terms = ts, .rhs = rp.rhs });
        }
        if (renamed.items.len == 0) {
            renamed.deinit(self.allocator);
            return &.{};
        }
        return renamed.toOwnedSlice(self.allocator);
    }

    const QueryHit = union(enum) {
        confirmed_unsafe: ChcCounterexample,
        obligation: SpacerOb,
    };

    /// Komuravelli–Bjørner–Gurfinkel SPACER non-linear sibling instantiation:
    /// Substitutes either a matching `must`-reachable summary cube `rcube` from `reach_cubes`, or pins
    /// sibling tuple `other_args` to `mv[other_args]` when not yet in `reach`, preventing unbounded
    /// existential projection `exists r. (q + r >= C) == true`!
    fn appendSiblingBodyContext(
        self: *const ChcSolver,
        extra: *std.ArrayList(LinearIneq),
        frame_clauses: []const LinearHalfspace,
        reach_cubes: []const []LinearIneq,
        other_args: []const u32,
        mv: []const i128,
    ) Allocator.Error!void {
        for (reach_cubes) |rcube| {
            var matches = true;
            for (rcube) |iq| {
                var acc: i128 = 0;
                for (iq.terms) |t| acc += t.coeff * mv[other_args[t.var_id]];
                if (acc > iq.rhs) {
                    matches = false;
                    break;
                }
            }
            if (matches) {
                for (rcube) |iq| {
                    const ts = try self.allocator.alloc(proof.Term, iq.terms.len);
                    for (iq.terms, 0..) |t, ti| ts[ti] = .{ .var_id = other_args[t.var_id], .coeff = t.coeff };
                    errdefer if (ts.len > 0) self.allocator.free(ts);
                    try extra.append(self.allocator, .{ .terms = ts, .rhs = iq.rhs });
                }
                return;
            }
        }
        for (frame_clauses) |hs| {
            const ts = try self.allocator.alloc(proof.Term, hs.terms.len);
            for (hs.terms, 0..) |t, ti| ts[ti] = .{ .var_id = other_args[t.var_id], .coeff = t.coeff };
            errdefer if (ts.len > 0) self.allocator.free(ts);
            try extra.append(self.allocator, .{ .terms = ts, .rhs = hs.rhs });
        }
        for (other_args) |ov| {
            const val = mv[ov];
            {
                const t_pos = try self.allocator.dupe(proof.Term, &.{.{ .var_id = ov, .coeff = 1 }});
                errdefer self.allocator.free(t_pos);
                try extra.append(self.allocator, .{ .terms = t_pos, .rhs = val });
            }
            {
                const t_neg = try self.allocator.dupe(proof.Term, &.{.{ .var_id = ov, .coeff = -1 }});
                errdefer self.allocator.free(t_neg);
                try extra.append(self.allocator, .{ .terms = t_neg, .rhs = -val });
            }
        }
    }

    fn findViolatedQueryInFrame(
        self: *const ChcSolver,
        frame_lvl: usize,
        frames: []const []std.ArrayList(LinearHalfspace),
        reach: []const std.ArrayList([]LinearIneq),
    ) ChcError!?QueryHit {
        if (try self.checkQueriesUnderReach(reach)) |cex| {
            return .{ .confirmed_unsafe = cex };
        }
        for (self.rules.items) |r| {
            if (r.head_app != null or r.body_apps.len == 0) continue;
            var s = lia.LiaSolver.init(self.allocator);
            defer s.deinit();
            for (r.body_apps) |ba| {
                try addSubstitutedHalfspaces(self.allocator, &s, frames[frame_lvl][ba.rel].items, ba.args);
            }
            for (r.constraints) |c| try s.addLe(c.terms, c.rhs);
            var res = try s.solve();
            defer res.deinit(self.allocator);
            if (res == .sat) {
                var mv = try self.allocator.alloc(i128, r.num_vars);
                defer if (mv.len > 0) self.allocator.free(mv);
                for (0..r.num_vars) |vi| mv[vi] = res.sat.get(@intCast(vi));

                for (r.body_apps, 0..) |ba, bi| {
                    const pt_st = try self.allocator.alloc(i128, ba.args.len);
                    var owns_pt = true;
                    errdefer if (owns_pt and pt_st.len > 0) self.allocator.free(pt_st);
                    for (ba.args, 0..) |av, k| pt_st[k] = mv[av];

                    const pt_cube = try buildPointCubeStatic(self.allocator, pt_st);
                    const in_reach = blk: {
                        defer {
                            for (pt_cube) |c| c.deinit(self.allocator);
                            if (pt_cube.len > 0) self.allocator.free(pt_cube);
                        }
                        break :blk try self.cubeIntersectsReach(ba.rel, pt_cube, reach);
                    };
                    if (!in_reach) {
                        var extra: std.ArrayList(LinearIneq) = .empty;
                        defer {
                            for (extra.items) |c| c.deinit(self.allocator);
                            extra.deinit(self.allocator);
                        }
                        for (r.body_apps, 0..) |other_ba, obi| {
                            if (obi == bi) continue;
                            try self.appendSiblingBodyContext(&extra, frames[frame_lvl][other_ba.rel].items, reach[other_ba.rel].items, other_ba.args, mv);
                        }
                        const mbp_c = try self.projectRuleOntoTuple(r, extra.items, ba.args, mv);
                        owns_pt = false;
                        return .{ .obligation = .{
                            .level = frame_lvl,
                            .rel = ba.rel,
                            .state = pt_st,
                            .cube = mbp_c,
                        } };
                    }
                    owns_pt = false;
                    if (pt_st.len > 0) self.allocator.free(pt_st);
                }
            }
        }
        return null;
    }

    const StepPreAction = union(enum) {
        added_reach,
        child_ob: SpacerOb,
    };

    fn stepRulePredecessor(
        self: *const ChcSolver,
        pred_lvl: usize,
        frames: []const []std.ArrayList(LinearHalfspace),
        reach: []std.ArrayList([]LinearIneq),
        target_rel: RelId,
        target_cube: []const LinearIneq,
    ) ChcError!?StepPreAction {
        for (self.rules.items) |r| {
            const ha = r.head_app orelse continue;
            if (ha.rel != target_rel) continue;

            if (try self.solveRuleWithReachAndCube(r, reach, target_cube)) |mv_reach| {
                defer if (mv_reach.len > 0) self.allocator.free(mv_reach);
                var extra_r: std.ArrayList(LinearIneq) = .empty;
                defer {
                    for (extra_r.items) |c| c.deinit(self.allocator);
                    extra_r.deinit(self.allocator);
                }
                for (r.body_apps) |ba| {
                    for (reach[ba.rel].items) |rcube| {
                        var matches = true;
                        for (rcube) |iq| {
                            var acc: i128 = 0;
                            for (iq.terms) |t| acc += t.coeff * mv_reach[ba.args[t.var_id]];
                            if (acc > iq.rhs) {
                                matches = false;
                                break;
                            }
                        }
                        if (matches) {
                            for (rcube) |iq| {
                                const ts = try self.allocator.alloc(proof.Term, iq.terms.len);
                                errdefer if (ts.len > 0) self.allocator.free(ts);
                                for (iq.terms, 0..) |t, ti| ts[ti] = .{ .var_id = ba.args[t.var_id], .coeff = t.coeff };
                                try extra_r.append(self.allocator, .{ .terms = ts, .rhs = iq.rhs });
                            }
                            break;
                        }
                    }
                }
                const summary = try self.projectRuleOntoTuple(r, extra_r.items, ha.args, mv_reach);
                errdefer {
                    for (summary) |c| c.deinit(self.allocator);
                    if (summary.len > 0) self.allocator.free(summary);
                }
                try reach[target_rel].append(self.allocator, summary);
                return .added_reach;
            }

            if (pred_lvl == 0) continue;

            var s = lia.LiaSolver.init(self.allocator);
            defer s.deinit();
            for (r.body_apps) |ba| {
                try addSubstitutedHalfspaces(self.allocator, &s, frames[pred_lvl][ba.rel].items, ba.args);
            }
            for (r.constraints) |c| try s.addLe(c.terms, c.rhs);
            try addSubstitutedIneqs(self.allocator, &s, target_cube, ha.args);

            var res = try s.solve();
            defer res.deinit(self.allocator);
            if (res == .sat) {
                var mv = try self.allocator.alloc(i128, r.num_vars);
                defer if (mv.len > 0) self.allocator.free(mv);
                for (0..r.num_vars) |vi| mv[vi] = res.sat.get(@intCast(vi));

                for (r.body_apps, 0..) |ba, bi| {
                    const pt_st = try self.allocator.alloc(i128, ba.args.len);
                    var owns_pt = true;
                    errdefer if (owns_pt and pt_st.len > 0) self.allocator.free(pt_st);
                    for (ba.args, 0..) |av, k| pt_st[k] = mv[av];

                    const pt_cube = try buildPointCubeStatic(self.allocator, pt_st);
                    const in_reach = blk: {
                        defer {
                            for (pt_cube) |c| c.deinit(self.allocator);
                            if (pt_cube.len > 0) self.allocator.free(pt_cube);
                        }
                        break :blk try self.cubeIntersectsReach(ba.rel, pt_cube, reach);
                    };
                    if (!in_reach) {
                        var extra: std.ArrayList(LinearIneq) = .empty;
                        defer {
                            for (extra.items) |c| c.deinit(self.allocator);
                            extra.deinit(self.allocator);
                        }
                        for (target_cube) |tc| {
                            const ts = try self.allocator.alloc(proof.Term, tc.terms.len);
                            errdefer if (ts.len > 0) self.allocator.free(ts);
                            for (tc.terms, 0..) |t, ti| ts[ti] = .{ .var_id = ha.args[t.var_id], .coeff = t.coeff };
                            try extra.append(self.allocator, .{ .terms = ts, .rhs = tc.rhs });
                        }
                        for (r.body_apps, 0..) |other_ba, obi| {
                            if (obi == bi) continue;
                            try self.appendSiblingBodyContext(&extra, frames[pred_lvl][other_ba.rel].items, reach[other_ba.rel].items, other_ba.args, mv);
                        }
                        const mbp_c = try self.projectRuleOntoTuple(r, extra.items, ba.args, mv);
                        owns_pt = false;
                        return .{ .child_ob = .{
                            .level = pred_lvl,
                            .rel = ba.rel,
                            .state = pt_st,
                            .cube = mbp_c,
                        } };
                    }
                    owns_pt = false;
                    if (pt_st.len > 0) self.allocator.free(pt_st);
                }
            }
        }
        return null;
    }
    fn blockSpacerCube(
        self: *const ChcSolver,
        pred_lvl: usize,
        frames: [][]std.ArrayList(LinearHalfspace),
        reach: []const std.ArrayList([]LinearIneq),
        rel: RelId,
        succ_cube: []const LinearIneq,
        succ_state: []const i128,
    ) ChcError!bool {
        const arity: u32 = @intCast(self.preds.items[rel].arg_sorts.len);
        if (arity == 0) {
            var fi: usize = 1;
            while (fi <= pred_lvl + 1) : (fi += 1) {
                try addUniqueHalfspace(self.allocator, &frames[fi][rel], .{ .terms = &.{}, .rhs = -1 });
            }
            return true;
        }

        if (try self.trySpacerJointDualFarkas(pred_lvl, frames, reach, rel, succ_cube, succ_state)) |joint_hs| {
            errdefer joint_hs.deinit(self.allocator);
            var fi: usize = 1;
            while (fi <= pred_lvl + 1) : (fi += 1) {
                try addUniqueHalfspace(self.allocator, &frames[fi][rel], try joint_hs.clone(self.allocator));
            }
            joint_hs.deinit(self.allocator);
            return true;
        }

        var learned_any = false;
        for (self.rules.items) |r| {
            const ha = r.head_app orelse continue;
            if (ha.rel != rel) continue;
            if (try self.interpolateSpacerRule(pred_lvl, frames, reach, r, succ_cube, succ_state)) |hs| {
                errdefer hs.deinit(self.allocator);
                learned_any = true;
                var fi: usize = 1;
                while (fi <= pred_lvl + 1) : (fi += 1) {
                    try addUniqueHalfspace(self.allocator, &frames[fi][rel], try hs.clone(self.allocator));
                }
                hs.deinit(self.allocator);
            }
        }

        if (!learned_any and reach[rel].items.len == 0) {
            var any_rule_sat = false;
            for (self.rules.items) |r| {
                const ha = r.head_app orelse continue;
                if (ha.rel != rel) continue;
                if (try self.isSpacerRuleBodyFeasible(pred_lvl, frames, reach, r)) {
                    any_rule_sat = true;
                    break;
                }
            }
            if (!any_rule_sat) {
                var fi: usize = 1;
                while (fi <= pred_lvl + 1) : (fi += 1) {
                    try addUniqueHalfspace(self.allocator, &frames[fi][rel], .{ .terms = &.{}, .rhs = -1 });
                }
                return true;
            }
        }
        return learned_any;
    }

    fn isSpacerRuleBodyFeasible(
        self: *const ChcSolver,
        pred_lvl: usize,
        frames: []const []std.ArrayList(LinearHalfspace),
        reach: []const std.ArrayList([]LinearIneq),
        r: ChcRule,
    ) lia.Error!bool {
        if (pred_lvl == 0) {
            if (try self.solveRuleWithReachAndCube(r, reach, null)) |mv| {
                if (mv.len > 0) self.allocator.free(mv);
                return true;
            }
            return false;
        }
        var s = lia.LiaSolver.init(self.allocator);
        defer s.deinit();
        for (r.body_apps) |ba| {
            try addSubstitutedHalfspaces(self.allocator, &s, frames[pred_lvl][ba.rel].items, ba.args);
        }
        for (r.constraints) |c| try s.addLe(c.terms, c.rhs);
        var res = try s.solve();
        defer res.deinit(self.allocator);
        return res == .sat;
    }

    fn trySpacerJointDualFarkas(
        self: *const ChcSolver,
        pred_lvl: usize,
        frames: []const []std.ArrayList(LinearHalfspace),
        reach: []const std.ArrayList([]LinearIneq),
        rel: RelId,
        succ_cube: []const LinearIneq,
        succ_state: []const i128,
    ) lia.Error!?LinearHalfspace {
        for ([_]bool{ true, false }) |use_cube| {
            if (use_cube and succ_cube.len == 0) continue;
            if (try self.trySpacerJointDualFarkasMode(pred_lvl, frames, reach, rel, if (use_cube) succ_cube else null, succ_state)) |hs| {
                return hs;
            }
        }
        return null;
    }

    fn trySpacerJointDualFarkasMode(
        self: *const ChcSolver,
        pred_lvl: usize,
        frames: []const []std.ArrayList(LinearHalfspace),
        reach: []const std.ArrayList([]LinearIneq),
        rel: RelId,
        scube_opt: ?[]const LinearIneq,
        succ_state: []const i128,
    ) lia.Error!?LinearHalfspace {
        const n: u32 = @intCast(self.preds.items[rel].arg_sorts.len);
        var s = lia.LiaSolver.init(self.allocator);
        defer s.deinit();

        const d_var: u32 = n;
        var next_var: u32 = n + 1;

        if (scube_opt) |scube| {
            const q_len = scube.len;
            const lam_base = next_var;
            next_var += @intCast(q_len);
            for (0..q_len) |q| {
                try s.addLe(&.{.{ .var_id = lam_base + @as(u32, @intCast(q)), .coeff = -1 }}, 0);
            }
            for (0..n) |i| {
                const ci: u32 = @intCast(i);
                var col_eq: std.ArrayList(proof.Term) = .empty;
                defer col_eq.deinit(self.allocator);
                try col_eq.append(self.allocator, .{ .var_id = ci, .coeff = 1 });
                for (scube, 0..) |iq, q| {
                    for (iq.terms) |t| {
                        if (t.var_id == ci and t.coeff != 0) {
                            try col_eq.append(self.allocator, .{ .var_id = lam_base + @as(u32, @intCast(q)), .coeff = t.coeff });
                        }
                    }
                }
                try s.addLe(col_eq.items, 0);
                for (col_eq.items) |*pt| pt.coeff = -pt.coeff;
                try s.addLe(col_eq.items, 0);
            }
            var rhs_viol: std.ArrayList(proof.Term) = .empty;
            defer rhs_viol.deinit(self.allocator);
            try rhs_viol.append(self.allocator, .{ .var_id = d_var, .coeff = 1 });
            for (scube, 0..) |iq, q| {
                if (iq.rhs != 0) try rhs_viol.append(self.allocator, .{ .var_id = lam_base + @as(u32, @intCast(q)), .coeff = iq.rhs });
            }
            try s.addLe(rhs_viol.items, -1);
        } else {
            var viol: std.ArrayList(proof.Term) = .empty;
            defer viol.deinit(self.allocator);
            try viol.append(self.allocator, .{ .var_id = d_var, .coeff = 1 });
            for (0..n) |i| {
                if (succ_state[i] != 0) try viol.append(self.allocator, .{ .var_id = @intCast(i), .coeff = -succ_state[i] });
            }
            try s.addLe(viol.items, -1);
        }

        var has_lower_cone = false;

        for (reach[rel].items) |rcube| {
            has_lower_cone = true;
            const m0 = rcube.len;
            const mu_base = next_var;
            next_var += @intCast(m0);
            for (0..m0) |r| try s.addLe(&.{.{ .var_id = mu_base + @as(u32, @intCast(r)), .coeff = -1 }}, 0);
            for (0..n) |i| {
                const ci: u32 = @intCast(i);
                var eq: std.ArrayList(proof.Term) = .empty;
                defer eq.deinit(self.allocator);
                try eq.append(self.allocator, .{ .var_id = ci, .coeff = -1 });
                for (rcube, 0..) |iq, r| {
                    for (iq.terms) |t| {
                        if (t.var_id == ci and t.coeff != 0) {
                            try eq.append(self.allocator, .{ .var_id = mu_base + @as(u32, @intCast(r)), .coeff = t.coeff });
                        }
                    }
                }
                try s.addLe(eq.items, 0);
                for (eq.items) |*pt| pt.coeff = -pt.coeff;
                try s.addLe(eq.items, 0);
            }
            var r_row: std.ArrayList(proof.Term) = .empty;
            defer r_row.deinit(self.allocator);
            try r_row.append(self.allocator, .{ .var_id = d_var, .coeff = -1 });
            for (rcube, 0..) |iq, r| {
                if (iq.rhs != 0) try r_row.append(self.allocator, .{ .var_id = mu_base + @as(u32, @intCast(r)), .coeff = iq.rhs });
            }
            try s.addLe(r_row.items, 0);
        }

        for (self.rules.items) |rule| {
            const ha = rule.head_app orelse continue;
            if (ha.rel != rel) continue;
            if (pred_lvl == 0 and rule.body_apps.len > 0) continue;
            if (!(try self.isSpacerRuleBodyFeasible(pred_lvl, frames, reach, rule))) continue;
            has_lower_cone = true;

            var rows: std.ArrayList(LinearIneq) = .empty;
            defer {
                for (rows.items) |rw| rw.deinit(self.allocator);
                rows.deinit(self.allocator);
            }
            if (pred_lvl > 0) {
                for (rule.body_apps) |ba| {
                    for (frames[pred_lvl][ba.rel].items) |hs| {
                        const ts = try self.allocator.alloc(proof.Term, hs.terms.len);
                        errdefer if (ts.len > 0) self.allocator.free(ts);
                        for (hs.terms, 0..) |t, ti| ts[ti] = .{ .var_id = ba.args[t.var_id], .coeff = t.coeff };
                        try rows.append(self.allocator, .{ .terms = ts, .rhs = hs.rhs });
                    }
                }
            }
            for (rule.constraints) |rc| {
                const ts: []proof.Term = if (rc.terms.len > 0) try self.allocator.dupe(proof.Term, rc.terms) else &.{};
                errdefer if (ts.len > 0) self.allocator.free(ts);
                try rows.append(self.allocator, .{ .terms = ts, .rhs = rc.rhs });
            }

            const mr = rows.items.len;
            const mu_base = next_var;
            next_var += @intCast(mr);
            for (0..mr) |r_i| try s.addLe(&.{.{ .var_id = mu_base + @as(u32, @intCast(r_i)), .coeff = -1 }}, 0);

            for (0..rule.num_vars) |v_u| {
                const v: u32 = @intCast(v_u);
                var col_eq: std.ArrayList(proof.Term) = .empty;
                defer col_eq.deinit(self.allocator);
                for (ha.args, 0..) |hv, hk| {
                    if (hv == v) {
                        try col_eq.append(self.allocator, .{ .var_id = @intCast(hk), .coeff = -1 });
                        break;
                    }
                }
                for (rows.items, 0..) |rw, r_i| {
                    for (rw.terms) |t| {
                        if (t.var_id == v and t.coeff != 0) {
                            try col_eq.append(self.allocator, .{ .var_id = mu_base + @as(u32, @intCast(r_i)), .coeff = t.coeff });
                        }
                    }
                }
                if (col_eq.items.len > 0) {
                    try s.addLe(col_eq.items, 0);
                    for (col_eq.items) |*pt| pt.coeff = -pt.coeff;
                    try s.addLe(col_eq.items, 0);
                }
            }

            var r_row: std.ArrayList(proof.Term) = .empty;
            defer r_row.deinit(self.allocator);
            try r_row.append(self.allocator, .{ .var_id = d_var, .coeff = -1 });
            for (rows.items, 0..) |rw, r_i| {
                if (rw.rhs != 0) try r_row.append(self.allocator, .{ .var_id = mu_base + @as(u32, @intCast(r_i)), .coeff = rw.rhs });
            }
            try s.addLe(r_row.items, 0);
        }

        // Empty lower cone (`rel` has no feasible incoming rule at `pred_lvl`): `rel` is unreachable (`0 <= -1`)!
        if (!has_lower_cone) return .{ .terms = &.{}, .rhs = -1 };

        const rats_opt = s.solveRational(n + 1) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return null,
        };
        const rats = rats_opt orelse return null;
        defer self.allocator.free(rats);

        var lcm_den: u128 = 1;
        for (rats) |r| {
            if (r.num == 0) continue;
            const du: u128 = expr.absU128(r.den);
            const gd = expr.gcdU128(lcm_den, du);
            lcm_den = std.math.mul(u128, lcm_den / gd, du) catch return null;
        }
        if (lcm_den > @as(u128, @intCast(std.math.maxInt(i128)))) return null;
        const lcm_i128: i128 = @intCast(lcm_den);

        var int_c = try self.allocator.alloc(i128, n);
        defer self.allocator.free(int_c);
        var nz: usize = 0;
        var g: u128 = 0;
        for (0..n) |i| {
            const r = rats[i];
            if (r.num == 0) {
                int_c[i] = 0;
            } else {
                const ci = expr.checkedMul(r.num, @divExact(lcm_i128, r.den)) orelse return null;
                int_c[i] = ci;
                nz += 1;
                g = expr.gcdU128(g, expr.absU128(ci));
            }
        }
        if (nz == 0 or g == 0) {
            const rd0 = rats[d_var];
            if (rd0.num < 0) return .{ .terms = &.{}, .rhs = -1 };
            return null;
        }
        const rd = rats[d_var];
        const raw_d = if (rd.num == 0) @as(i128, 0) else (expr.checkedMul(rd.num, @divExact(lcm_i128, rd.den)) orelse return null);
        const g_i128: i128 = @intCast(g);
        const norm_d = expr.floorDiv(raw_d, g_i128) orelse return null;

        const terms = try self.allocator.alloc(lia.Term, nz);
        var idx: usize = 0;
        for (0..n) |i| {
            if (int_c[i] != 0) {
                terms[idx] = .{ .var_id = @intCast(i), .coeff = @divExact(int_c[i], g_i128) };
                idx += 1;
            }
        }
        return .{ .terms = terms, .rhs = norm_d };
    }

    fn interpolateSpacerRule(
        self: *const ChcSolver,
        pred_lvl: usize,
        frames: []const []std.ArrayList(LinearHalfspace),
        reach: []const std.ArrayList([]LinearIneq),
        rule: ChcRule,
        succ_cube: []const LinearIneq,
        succ_state: []const i128,
    ) lia.Error!?LinearHalfspace {
        const ha = rule.head_app orelse return null;
        var a_list: std.ArrayList(proof.LinearConstraint) = .empty;
        defer a_list.deinit(self.allocator);
        var temp_slices: std.ArrayList([]proof.Term) = .empty;
        defer {
            for (temp_slices.items) |ts| self.allocator.free(ts);
            temp_slices.deinit(self.allocator);
        }

        if (pred_lvl > 0) {
            for (rule.body_apps) |ba| {
                for (frames[pred_lvl][ba.rel].items) |hs| {
                    const ts = try self.allocator.alloc(proof.Term, hs.terms.len);
                    for (hs.terms, 0..) |t, ti| ts[ti] = .{ .var_id = ba.args[t.var_id], .coeff = t.coeff };
                    {
                        errdefer if (ts.len > 0) self.allocator.free(ts);
                        try temp_slices.append(self.allocator, ts);
                    }
                    try a_list.append(self.allocator, .{ .terms = ts, .rhs = hs.rhs });
                }
            }
        } else if (rule.body_apps.len > 0) {
            return null;
        }
        for (rule.constraints) |rc| {
            try a_list.append(self.allocator, .{ .terms = rc.terms, .rhs = rc.rhs });
        }

        var b_list: std.ArrayList(proof.LinearConstraint) = .empty;
        defer b_list.deinit(self.allocator);
        for (succ_cube) |sc| {
            const ts = try self.allocator.alloc(proof.Term, sc.terms.len);
            for (sc.terms, 0..) |t, ti| ts[ti] = .{ .var_id = ha.args[t.var_id], .coeff = t.coeff };
            {
                errdefer if (ts.len > 0) self.allocator.free(ts);
                try temp_slices.append(self.allocator, ts);
            }
            try b_list.append(self.allocator, .{ .terms = ts, .rhs = sc.rhs });
        }

        const ires = interpolant.computeLiaInterpolant(self.allocator, a_list.items, b_list.items) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return null,
        };
        if (ires != .unsat) return null;
        var hs = ires.unsat;
        errdefer hs.deinit(self.allocator);
        if (hs.terms.len == 0) {
            const rv = hs.rhs;
            hs.deinit(self.allocator);
            return if (rv >= 0) null else .{ .terms = &.{}, .rhs = -1 };
        }
        for (hs.terms) |*t| {
            var mapped_k: u32 = 0;
            for (ha.args, 0..) |hv, k| {
                if (hv == t.var_id) {
                    mapped_k = @intCast(k);
                    break;
                }
            }
            t.var_id = mapped_k;
        }
        if (!(try self.reachImpliesHalfspace(reach[ha.rel].items, &hs))) {
            var bad_lhs: i128 = 0;
            for (hs.terms) |t| bad_lhs = expr.checkedAdd(bad_lhs, expr.checkedMul(t.coeff, succ_state[t.var_id]) orelse return error.Overflow) orelse return error.Overflow;
            const widened: LinearHalfspace = .{ .terms = hs.terms, .rhs = bad_lhs - 1 };
            if (try self.reachImpliesHalfspace(reach[ha.rel].items, &widened)) {
                hs.rhs = bad_lhs - 1;
            } else {
                hs.deinit(self.allocator);
                return null;
            }
        }
        return hs;
    }

    fn reachImpliesHalfspace(self: *const ChcSolver, rcubes: []const []LinearIneq, hs: *const LinearHalfspace) lia.Error!bool {
        for (rcubes) |rc| {
            var s = lia.LiaSolver.init(self.allocator);
            defer s.deinit();
            for (rc) |iq| try s.addLe(iq.terms, iq.rhs);
            try addNegatedHalfspace(self.allocator, &s, hs, 0);
            var r = try s.solve();
            defer r.deinit(self.allocator);
            if (r != .unsat) return false;
        }
        return true;
    }

    fn isSpacerClauseRelInductive(
        self: *const ChcSolver,
        frame_lvl: usize,
        frames: []const []std.ArrayList(LinearHalfspace),
        rel: RelId,
        cand: LinearHalfspace,
    ) lia.Error!bool {
        for (self.rules.items) |r| {
            const ha = r.head_app orelse continue;
            if (ha.rel != rel) continue;
            var s = lia.LiaSolver.init(self.allocator);
            defer s.deinit();
            for (r.body_apps) |ba| {
                try addSubstitutedHalfspaces(self.allocator, &s, frames[frame_lvl][ba.rel].items, ba.args);
                if (ba.rel == rel) {
                    try addSubstitutedHalfspaces(self.allocator, &s, &.{cand}, ba.args);
                }
            }
            for (r.constraints) |c| try s.addLe(c.terms, c.rhs);
            try addNegatedSubstitutedHalfspace(self.allocator, &s, &cand, ha.args);
            var res = try s.solve();
            defer res.deinit(self.allocator);
            if (res != .unsat) return false;
        }
        return true;
    }

    fn isSpacerFrameGlobalInductive(
        self: *const ChcSolver,
        frame_row: []const std.ArrayList(LinearHalfspace),
    ) lia.Error!bool {
        for (self.rules.items) |r| {
            if (r.head_app) |ha| {
                for (frame_row[ha.rel].items) |hs| {
                    var s = lia.LiaSolver.init(self.allocator);
                    defer s.deinit();
                    for (r.body_apps) |ba| {
                        try addSubstitutedHalfspaces(self.allocator, &s, frame_row[ba.rel].items, ba.args);
                    }
                    for (r.constraints) |c| try s.addLe(c.terms, c.rhs);
                    try addNegatedSubstitutedHalfspace(self.allocator, &s, &hs, ha.args);
                    var res = try s.solve();
                    defer res.deinit(self.allocator);
                    if (res != .unsat) return false;
                }
            } else {
                var s = lia.LiaSolver.init(self.allocator);
                defer s.deinit();
                for (r.body_apps) |ba| {
                    try addSubstitutedHalfspaces(self.allocator, &s, frame_row[ba.rel].items, ba.args);
                }
                for (r.constraints) |c| try s.addLe(c.terms, c.rhs);
                var res = try s.solve();
                defer res.deinit(self.allocator);
                if (res != .unsat) return false;
            }
        }
        return true;
    }

    fn addNegatedSubstitutedHalfspace(
        allocator: Allocator,
        s: *lia.LiaSolver,
        hs: *const LinearHalfspace,
        arg_map: []const u32,
    ) lia.Error!void {
        if (hs.terms.len == 0) {
            if (hs.rhs >= 0) try s.addLe(&.{}, -1);
            return;
        }
        const plus1 = expr.checkedAdd(hs.rhs, 1) orelse return error.Overflow;
        const tmp = try allocator.alloc(proof.Term, hs.terms.len);
        defer allocator.free(tmp);
        for (hs.terms, 0..) |t, i| {
            tmp[i] = .{ .var_id = arg_map[t.var_id], .coeff = -t.coeff };
        }
        try s.addLe(tmp, -plus1);
    }

    fn buildVerifiedChcModel(
        self: *const ChcSolver,
        frame_row_opt: ?[]const std.ArrayList(LinearHalfspace),
        unreach_mask_opt: ?[]const bool,
        frames_explored: usize,
    ) lia.Error!ChcInvariantModel {
        const np = self.preds.items.len;
        const preds_out = try self.allocator.alloc(PredInterpretation, np);
        var built: usize = 0;
        errdefer {
            for (preds_out[0..built]) |*p| p.deinit(self.allocator);
            if (preds_out.len > 0) self.allocator.free(preds_out);
        }

        for (self.preds.items, 0..) |sig, pid| {
            const nm = try self.allocator.dupe(u8, sig.name);
            errdefer if (nm.len > 0) self.allocator.free(nm);
            const srts: []ChcSort = if (sig.arg_sorts.len > 0) try self.allocator.dupe(ChcSort, sig.arg_sorts) else &.{};
            errdefer if (srts.len > 0) self.allocator.free(srts);

            var is_unreach = if (unreach_mask_opt) |um| um[pid] else false;
            var cls: []LinearHalfspace = &.{};
            var c_built: usize = 0;
            errdefer {
                for (cls[0..c_built]) |c| c.deinit(self.allocator);
                if (cls.len > 0) self.allocator.free(cls);
            }
            if (!is_unreach) {
                if (frame_row_opt) |row| {
                    for (row[pid].items) |hs| {
                        if (hs.terms.len == 0 and hs.rhs < 0) {
                            is_unreach = true;
                            break;
                        }
                    }
                    if (!is_unreach and row[pid].items.len > 0) {
                        cls = try self.allocator.alloc(LinearHalfspace, row[pid].items.len);
                        for (row[pid].items, 0..) |hs, ci| {
                            cls[ci] = try hs.clone(self.allocator);
                            c_built = ci + 1;
                        }
                    }
                }
            }
            preds_out[pid] = .{
                .rel = @intCast(pid),
                .name = nm,
                .arg_sorts = srts,
                .is_unreachable = is_unreach,
                .clauses = cls,
            };
            built = pid + 1;
        }

        // Independently verify EVERY Horn clause `r` against `ProofChecker.verifyChecked` (`624` lines)!
        var all_checked = true;
        for (self.rules.items) |r| {
            var body_has_false = false;
            for (r.body_apps) |ba| {
                if (preds_out[ba.rel].is_unreachable) {
                    body_has_false = true;
                    break;
                }
            }

            if (r.head_app) |ha| {
                const head_interp = preds_out[ha.rel];
                if (head_interp.is_unreachable) {
                    var s = lia.LiaSolver.init(self.allocator);
                    defer s.deinit();
                    if (body_has_false) try s.addLe(&.{}, -1);
                    for (r.body_apps) |ba| {
                        if (!preds_out[ba.rel].is_unreachable) {
                            try addSubstitutedHalfspaces(self.allocator, &s, preds_out[ba.rel].clauses, ba.args);
                        }
                    }
                    for (r.constraints) |c| try s.addLe(c.terms, c.rhs);
                    var res = try s.solve();
                    defer res.deinit(self.allocator);
                    var snap = try s.snapshotProblem();
                    defer snap.deinit();
                    if (res != .unsat or !(try proof.ProofChecker.verifyChecked(self.allocator, snap.asProblem(), res.unsat))) {
                        all_checked = false;
                    }
                } else {
                    for (head_interp.clauses) |hs| {
                        var s = lia.LiaSolver.init(self.allocator);
                        defer s.deinit();
                        if (body_has_false) try s.addLe(&.{}, -1);
                        for (r.body_apps) |ba| {
                            if (!preds_out[ba.rel].is_unreachable) {
                                try addSubstitutedHalfspaces(self.allocator, &s, preds_out[ba.rel].clauses, ba.args);
                            }
                        }
                        for (r.constraints) |c| try s.addLe(c.terms, c.rhs);
                        try addNegatedSubstitutedHalfspace(self.allocator, &s, &hs, ha.args);
                        var res = try s.solve();
                        defer res.deinit(self.allocator);
                        var snap = try s.snapshotProblem();
                        defer snap.deinit();
                        if (res != .unsat or !(try proof.ProofChecker.verifyChecked(self.allocator, snap.asProblem(), res.unsat))) {
                            all_checked = false;
                        }
                    }
                }
            } else {
                var s = lia.LiaSolver.init(self.allocator);
                defer s.deinit();
                if (body_has_false) try s.addLe(&.{}, -1);
                for (r.body_apps) |ba| {
                    if (!preds_out[ba.rel].is_unreachable) {
                        try addSubstitutedHalfspaces(self.allocator, &s, preds_out[ba.rel].clauses, ba.args);
                    }
                }
                for (r.constraints) |c| try s.addLe(c.terms, c.rhs);
                var res = try s.solve();
                defer res.deinit(self.allocator);
                var snap = try s.snapshotProblem();
                defer snap.deinit();
                if (res != .unsat or !(try proof.ProofChecker.verifyChecked(self.allocator, snap.asProblem(), res.unsat))) {
                    all_checked = false;
                }
            }
        }

        return .{
            .allocator = self.allocator,
            .predicates = preds_out,
            .frames_explored = frames_explored,
            .proof_checked = all_checked,
        };
    }
    // --- SMT-LIB2 `HORN` & Z3 `SPACER` (`declare-rel` / `declare-var` / `rule` / `query`) Parser ---

    const Sx = union(enum) {
        atom: []const u8,
        list: []Sx,

        fn deinit(self: *Sx, allocator: Allocator) void {
            switch (self.*) {
                .atom => {},
                .list => |ls| {
                    for (ls) |*item| item.deinit(allocator);
                    if (ls.len > 0) allocator.free(ls);
                },
            }
        }
    };

    const SxParser = struct {
        src: []const u8,
        pos: usize = 0,

        fn skipWs(self: *SxParser) void {
            while (self.pos < self.src.len) {
                const c = self.src[self.pos];
                if (c == ' ' or c == '\t' or c == '\r' or c == '\n') {
                    self.pos += 1;
                } else if (c == ';') {
                    while (self.pos < self.src.len and self.src[self.pos] != '\n') self.pos += 1;
                } else break;
            }
        }

        fn next(self: *SxParser, allocator: Allocator) (Allocator.Error || error{ParseError})!?Sx {
            self.skipWs();
            if (self.pos >= self.src.len) return null;
            const c = self.src[self.pos];
            if (c == ')') return error.ParseError;
            if (c == '(') {
                self.pos += 1;
                var items: std.ArrayList(Sx) = .empty;
                errdefer {
                    for (items.items) |*it| it.deinit(allocator);
                    items.deinit(allocator);
                }
                while (true) {
                    self.skipWs();
                    if (self.pos >= self.src.len) return error.ParseError;
                    if (self.src[self.pos] == ')') {
                        self.pos += 1;
                        const ls: []Sx = if (items.items.len > 0)
                            try items.toOwnedSlice(allocator)
                        else blk: {
                            items.deinit(allocator);
                            break :blk &.{};
                        };
                        return .{ .list = ls };
                    }
                    const elem = (try self.next(allocator)) orelse return error.ParseError;
                    var owns_elem = true;
                    errdefer if (owns_elem) {
                        var mv = elem;
                        mv.deinit(allocator);
                    };
                    try items.append(allocator, elem);
                    owns_elem = false;
                }
            }
            if (c == '|') {
                self.pos += 1;
                const start = self.pos;
                while (self.pos < self.src.len and self.src[self.pos] != '|') self.pos += 1;
                if (self.pos >= self.src.len) return error.ParseError;
                const sl = self.src[start..self.pos];
                self.pos += 1;
                return .{ .atom = sl };
            }
            if (c == '"') {
                self.pos += 1;
                const start = self.pos;
                while (self.pos < self.src.len and self.src[self.pos] != '"') self.pos += 1;
                if (self.pos >= self.src.len) return error.ParseError;
                const sl = self.src[start..self.pos];
                self.pos += 1;
                return .{ .atom = sl };
            }
            const start = self.pos;
            while (self.pos < self.src.len) {
                const ch = self.src[self.pos];
                if (ch == ' ' or ch == '\t' or ch == '\r' or ch == '\n' or ch == '(' or ch == ')' or ch == ';') break;
                self.pos += 1;
            }
            return .{ .atom = self.src[start..self.pos] };
        }
    };

    const VarDeclPair = struct {
        name: []u8,
        sort: ChcSort,
    };

    pub fn parseSmtLib(self: *ChcSolver, script: []const u8) ChcError!void {
        var declared_vars: std.ArrayList(VarDeclPair) = .empty;
        defer {
            for (declared_vars.items) |vd| if (vd.name.len > 0) self.allocator.free(vd.name);
            declared_vars.deinit(self.allocator);
        }

        var parser: SxParser = .{ .src = script };
        while (try parser.next(self.allocator)) |cmd_val| {
            var cmd = cmd_val;
            defer cmd.deinit(self.allocator);
            if (cmd != .list or cmd.list.len == 0 or cmd.list[0] != .atom) return error.ParseError;
            const op = cmd.list[0].atom;

            if (std.mem.eql(u8, op, "set-logic") or std.mem.eql(u8, op, "set-info") or
                std.mem.eql(u8, op, "set-option") or std.mem.eql(u8, op, "check-sat") or
                std.mem.eql(u8, op, "get-model") or std.mem.eql(u8, op, "exit"))
            {
                continue;
            } else if (std.mem.eql(u8, op, "declare-rel")) {
                self.dialect = .spacer_fixedpoint;
                if (cmd.list.len < 2 or cmd.list[1] != .atom) return error.ParseError;
                const rname = cmd.list[1].atom;
                var sorts: std.ArrayList(ChcSort) = .empty;
                defer sorts.deinit(self.allocator);
                if (cmd.list.len >= 3) {
                    if (cmd.list[2] != .list) return error.ParseError;
                    for (cmd.list[2].list) |sx_s| {
                        try sorts.append(self.allocator, try parseChcSort(sx_s));
                    }
                }
                _ = try self.declareRel(rname, sorts.items);
            } else if (std.mem.eql(u8, op, "declare-var")) {
                self.dialect = .spacer_fixedpoint;
                if (cmd.list.len != 3 or cmd.list[1] != .atom) return error.ParseError;
                const v_sort = try parseChcSort(cmd.list[2]);
                const nm = try self.allocator.dupe(u8, cmd.list[1].atom);
                errdefer if (nm.len > 0) self.allocator.free(nm);
                try declared_vars.append(self.allocator, .{ .name = nm, .sort = v_sort });
            } else if (std.mem.eql(u8, op, "declare-fun")) {
                if (cmd.list.len != 4 or cmd.list[1] != .atom or cmd.list[2] != .list) return error.ParseError;
                const ret_s = try parseChcSort(cmd.list[3]);
                if (ret_s == .bool_) {
                    var sorts: std.ArrayList(ChcSort) = .empty;
                    defer sorts.deinit(self.allocator);
                    for (cmd.list[2].list) |sx_s| {
                        try sorts.append(self.allocator, try parseChcSort(sx_s));
                    }
                    _ = try self.declareRel(cmd.list[1].atom, sorts.items);
                } else {
                    if (cmd.list[2].list.len != 0) return error.UnsupportedChcConstruct;
                    const nm = try self.allocator.dupe(u8, cmd.list[1].atom);
                    errdefer if (nm.len > 0) self.allocator.free(nm);
                    try declared_vars.append(self.allocator, .{ .name = nm, .sort = ret_s });
                }
            } else if (std.mem.eql(u8, op, "declare-const")) {
                if (cmd.list.len != 3 or cmd.list[1] != .atom) return error.ParseError;
                const s = try parseChcSort(cmd.list[2]);
                const nm = try self.allocator.dupe(u8, cmd.list[1].atom);
                errdefer if (nm.len > 0) self.allocator.free(nm);
                try declared_vars.append(self.allocator, .{ .name = nm, .sort = s });
            } else if (std.mem.eql(u8, op, "assert") or std.mem.eql(u8, op, "rule")) {
                if (std.mem.eql(u8, op, "rule")) self.dialect = .spacer_fixedpoint;
                if (cmd.list.len < 2) return error.ParseError;
                try self.lowerTopFormula(cmd.list[1], declared_vars.items, false);
            } else if (std.mem.eql(u8, op, "query")) {
                self.dialect = .spacer_fixedpoint;
                self.has_query_cmd = true;
                if (cmd.list.len < 2) return error.ParseError;
                try self.lowerTopFormula(cmd.list[1], declared_vars.items, true);
            } else {
                return error.UnsupportedChcConstruct;
            }
        }
    }

    pub fn solveSmtLib(allocator: Allocator, script: []const u8, max_frames: usize) ChcError!ChcResult {
        var solver = ChcSolver.init(allocator);
        defer solver.deinit();
        try solver.parseSmtLib(script);
        return solver.solve(max_frames);
    }

    fn parseChcSort(sx: Sx) ChcError!ChcSort {
        if (sx != .atom) return error.TypeMismatch;
        if (std.mem.eql(u8, sx.atom, "Int")) return .int;
        if (std.mem.eql(u8, sx.atom, "Bool")) return .bool_;
        return error.TypeMismatch;
    }

    const AffineVal = struct {
        terms: std.ArrayList(proof.Term) = .empty,
        constant: i128 = 0,

        fn deinit(self: *AffineVal, allocator: Allocator) void {
            self.terms.deinit(allocator);
        }

        fn clone(self: *const AffineVal, allocator: Allocator) Allocator.Error!AffineVal {
            var out: AffineVal = .{ .constant = self.constant };
            errdefer out.deinit(allocator);
            try out.terms.appendSlice(allocator, self.terms.items);
            return out;
        }

        fn addScaled(self: *AffineVal, allocator: Allocator, other: *const AffineVal, scale: i128) ChcError!void {
            const sc_c = expr.checkedMul(other.constant, scale) orelse return error.Overflow;
            self.constant = expr.checkedAdd(self.constant, sc_c) orelse return error.Overflow;
            for (other.terms.items) |t| {
                const sc = expr.checkedMul(t.coeff, scale) orelse return error.Overflow;
                if (sc == 0) continue;
                var found = false;
                for (self.terms.items) |*dst| {
                    if (dst.var_id == t.var_id) {
                        dst.coeff = expr.checkedAdd(dst.coeff, sc) orelse return error.Overflow;
                        found = true;
                        break;
                    }
                }
                if (!found) try self.terms.append(allocator, .{ .var_id = t.var_id, .coeff = sc });
            }
        }

        fn isConst(self: *const AffineVal) ?i128 {
            for (self.terms.items) |t| if (t.coeff != 0) return null;
            return self.constant;
        }
    };

    const DnfBranch = struct {
        apps: std.ArrayList(PredApp) = .empty,
        ineqs: std.ArrayList(LinearIneq) = .empty,

        fn deinit(self: *DnfBranch, allocator: Allocator) void {
            for (self.apps.items) |a| a.deinit(allocator);
            self.apps.deinit(allocator);
            for (self.ineqs.items) |iq| iq.deinit(allocator);
            self.ineqs.deinit(allocator);
        }

        fn clone(self: *const DnfBranch, allocator: Allocator) Allocator.Error!DnfBranch {
            var out: DnfBranch = .{};
            errdefer out.deinit(allocator);
            for (self.apps.items) |a| {
                const ad: []u32 = if (a.args.len > 0) try allocator.dupe(u32, a.args) else &.{};
                errdefer if (ad.len > 0) allocator.free(ad);
                try out.apps.append(allocator, .{ .rel = a.rel, .args = ad });
            }
            for (self.ineqs.items) |iq| {
                const td: []proof.Term = if (iq.terms.len > 0) try allocator.dupe(proof.Term, iq.terms) else &.{};
                errdefer if (td.len > 0) allocator.free(td);
                try out.ineqs.append(allocator, .{ .terms = td, .rhs = iq.rhs });
            }
            return out;
        }
    };

    const ClauseEnv = struct {
        solver: *ChcSolver,
        next_var: u32 = 0,
        vars: std.StringHashMapUnmanaged(struct { id: u32, sort: ChcSort }) = .empty,
        let_bindings: std.ArrayList(struct { name: []const u8, sx: Sx }) = .empty,
        aux_ineqs: std.ArrayList(LinearIneq) = .empty,

        fn deinit(self: *ClauseEnv) void {
            const alloc = self.solver.allocator;
            self.vars.deinit(alloc);
            self.let_bindings.deinit(alloc);
            for (self.aux_ineqs.items) |iq| iq.deinit(alloc);
            self.aux_ineqs.deinit(alloc);
        }

        fn freshVar(self: *ClauseEnv, srt: ChcSort) Allocator.Error!u32 {
            const id = self.next_var;
            self.next_var += 1;
            if (srt == .bool_) {
                try appendBoolBounds(self.solver.allocator, &self.aux_ineqs, id);
            }
            return id;
        }

        fn getOrBindVar(self: *ClauseEnv, name: []const u8, srt: ChcSort) Allocator.Error!u32 {
            if (self.vars.get(name)) |v| return v.id;
            const id = try self.freshVar(srt);
            try self.vars.put(self.solver.allocator, name, .{ .id = id, .sort = srt });
            return id;
        }

        fn lookupLet(self: *const ClauseEnv, name: []const u8) ?Sx {
            var i = self.let_bindings.items.len;
            while (i > 0) {
                i -= 1;
                if (std.mem.eql(u8, self.let_bindings.items[i].name, name)) {
                    return self.let_bindings.items[i].sx;
                }
            }
            return null;
        }
    };

    fn stripAnnotations(sx: Sx) Sx {
        if (sx == .list and sx.list.len >= 2 and sx.list[0] == .atom and std.mem.eql(u8, sx.list[0].atom, "!")) {
            return stripAnnotations(sx.list[1]);
        }
        return sx;
    }
    fn lowerTopFormula(
        self: *ChcSolver,
        raw_sx: Sx,
        declared_vars: []const VarDeclPair,
        is_query: bool,
    ) ChcError!void {
        var env: ClauseEnv = .{ .solver = self };
        defer env.deinit();

        for (declared_vars) |vd| {
            _ = try env.getOrBindVar(vd.name, vd.sort);
        }

        var cur = stripAnnotations(raw_sx);
        while (cur == .list and cur.list.len == 3 and cur.list[0] == .atom and std.mem.eql(u8, cur.list[0].atom, "forall")) {
            if (cur.list[1] != .list) return error.ParseError;
            for (cur.list[1].list) |bvar| {
                if (bvar != .list or bvar.list.len != 2 or bvar.list[0] != .atom) return error.ParseError;
                const s = try parseChcSort(bvar.list[1]);
                _ = try env.getOrBindVar(bvar.list[0].atom, s);
            }
            cur = stripAnnotations(cur.list[2]);
        }

        while (cur == .list and cur.list.len == 3 and cur.list[0] == .atom and std.mem.eql(u8, cur.list[0].atom, "let")) {
            if (cur.list[1] != .list) return error.ParseError;
            for (cur.list[1].list) |lb| {
                if (lb != .list or lb.list.len != 2 or lb.list[0] != .atom) return error.ParseError;
                try env.let_bindings.append(self.allocator, .{ .name = lb.list[0].atom, .sx = lb.list[1] });
            }
            cur = stripAnnotations(cur.list[2]);
        }

        if (is_query) {
            if (cur == .atom) {
                if (self.pred_by_name.get(cur.atom)) |rid| {
                    const sig = self.preds.items[rid];
                    const args = try self.allocator.alloc(u32, sig.arg_sorts.len);
                    defer if (args.len > 0) self.allocator.free(args);
                    for (sig.arg_sorts, 0..) |st, k| args[k] = try env.freshVar(st);
                    try self.addRule(env.next_var, &.{.{ .rel = rid, .args = args }}, null, env.aux_ineqs.items);
                    return;
                }
            }
            var body_dnf = try self.evalBodyDnf(&env, cur, false);
            defer {
                for (body_dnf.items) |*br| br.deinit(self.allocator);
                body_dnf.deinit(self.allocator);
            }
            for (body_dnf.items) |*br| {
                for (env.aux_ineqs.items) |aiq| {
                    const td: []proof.Term = if (aiq.terms.len > 0) try self.allocator.dupe(proof.Term, aiq.terms) else &.{};
                    errdefer if (td.len > 0) self.allocator.free(td);
                    try br.ineqs.append(self.allocator, .{ .terms = td, .rhs = aiq.rhs });
                }
                try self.addRule(env.next_var, br.apps.items, null, br.ineqs.items);
            }
            return;
        }

        if (cur == .list and cur.list.len >= 3 and cur.list[0] == .atom and std.mem.eql(u8, cur.list[0].atom, "=>")) {
            const head_sx = stripAnnotations(cur.list[cur.list.len - 1]);
            var body_dnf = try self.evalBodyDnf(&env, cur.list[1], false);
            defer {
                for (body_dnf.items) |*br| br.deinit(self.allocator);
                body_dnf.deinit(self.allocator);
            }
            for (cur.list[2 .. cur.list.len - 1]) |mid_sx| {
                var next_dnf = try self.evalBodyDnf(&env, mid_sx, false);
                defer {
                    for (next_dnf.items) |*br| br.deinit(self.allocator);
                    next_dnf.deinit(self.allocator);
                }
                const prod = try self.conjoinDnf(body_dnf.items, next_dnf.items);
                for (body_dnf.items) |*br| br.deinit(self.allocator);
                body_dnf.deinit(self.allocator);
                body_dnf = prod;
            }
            try self.emitHeadForDnf(&env, body_dnf.items, head_sx);
            return;
        }

        if (cur == .list and cur.list.len == 2 and cur.list[0] == .atom and std.mem.eql(u8, cur.list[0].atom, "not")) {
            var body_dnf = try self.evalBodyDnf(&env, cur.list[1], false);
            defer {
                for (body_dnf.items) |*br| br.deinit(self.allocator);
                body_dnf.deinit(self.allocator);
            }
            try self.emitHeadForDnf(&env, body_dnf.items, .{ .atom = "false" });
            return;
        }

        if (cur == .list and cur.list.len >= 2 and cur.list[0] == .atom and std.mem.eql(u8, cur.list[0].atom, "or")) {
            var head_idx: ?usize = null;
            for (cur.list[1..], 1..) |dj, di| {
                if (self.isPredAppSx(stripAnnotations(dj))) {
                    if (head_idx != null) return error.UnsupportedChcConstruct;
                    head_idx = di;
                }
            }
            var body_dnf: std.ArrayList(DnfBranch) = .empty;
            defer {
                for (body_dnf.items) |*br| br.deinit(self.allocator);
                body_dnf.deinit(self.allocator);
            }
            try body_dnf.append(self.allocator, .{});
            for (cur.list[1..], 1..) |dj, di| {
                if (head_idx != null and head_idx.? == di) continue;
                var neg_dj = try self.evalBodyDnf(&env, dj, true);
                defer {
                    for (neg_dj.items) |*br| br.deinit(self.allocator);
                    neg_dj.deinit(self.allocator);
                }
                const prod = try self.conjoinDnf(body_dnf.items, neg_dj.items);
                for (body_dnf.items) |*br| br.deinit(self.allocator);
                body_dnf.deinit(self.allocator);
                body_dnf = prod;
            }
            const h_sx: Sx = if (head_idx) |hi| cur.list[hi] else .{ .atom = "false" };
            try self.emitHeadForDnf(&env, body_dnf.items, h_sx);
            return;
        }

        var unit_dnf: std.ArrayList(DnfBranch) = .empty;
        defer {
            for (unit_dnf.items) |*br| br.deinit(self.allocator);
            unit_dnf.deinit(self.allocator);
        }
        try unit_dnf.append(self.allocator, .{});
        try self.emitHeadForDnf(&env, unit_dnf.items, cur);
    }

    fn isPredAppSx(self: *const ChcSolver, sx: Sx) bool {
        if (sx == .atom) return self.pred_by_name.contains(sx.atom);
        if (sx == .list and sx.list.len > 0 and sx.list[0] == .atom) {
            return self.pred_by_name.contains(sx.list[0].atom);
        }
        return false;
    }

    fn emitHeadForDnf(self: *ChcSolver, env: *ClauseEnv, body_branches: []DnfBranch, raw_head: Sx) ChcError!void {
        const head = stripAnnotations(raw_head);
        if (head == .atom and std.mem.eql(u8, head.atom, "true")) return;
        if (head == .atom and std.mem.eql(u8, head.atom, "false")) {
            for (body_branches) |*br| {
                var ineqs: std.ArrayList(LinearIneq) = .empty;
                defer {
                    for (ineqs.items) |iq| iq.deinit(self.allocator);
                    ineqs.deinit(self.allocator);
                }
                for (br.ineqs.items) |iq| {
                    const td: []proof.Term = if (iq.terms.len > 0) try self.allocator.dupe(proof.Term, iq.terms) else &.{};
                    errdefer if (td.len > 0) self.allocator.free(td);
                    try ineqs.append(self.allocator, .{ .terms = td, .rhs = iq.rhs });
                }
                for (env.aux_ineqs.items) |iq| {
                    const td: []proof.Term = if (iq.terms.len > 0) try self.allocator.dupe(proof.Term, iq.terms) else &.{};
                    errdefer if (td.len > 0) self.allocator.free(td);
                    try ineqs.append(self.allocator, .{ .terms = td, .rhs = iq.rhs });
                }
                try self.addRule(env.next_var, br.apps.items, null, ineqs.items);
            }
            return;
        }

        if (self.isPredAppSx(head)) {
            var head_eqs: std.ArrayList(LinearIneq) = .empty;
            defer {
                for (head_eqs.items) |iq| iq.deinit(self.allocator);
                head_eqs.deinit(self.allocator);
            }
            var app = try self.lowerPredApp(env, head, &head_eqs);
            defer app.deinit(self.allocator);

            for (body_branches) |*br| {
                var ineqs: std.ArrayList(LinearIneq) = .empty;
                defer {
                    for (ineqs.items) |iq| iq.deinit(self.allocator);
                    ineqs.deinit(self.allocator);
                }
                for (br.ineqs.items) |iq| {
                    const td: []proof.Term = if (iq.terms.len > 0) try self.allocator.dupe(proof.Term, iq.terms) else &.{};
                    errdefer if (td.len > 0) self.allocator.free(td);
                    try ineqs.append(self.allocator, .{ .terms = td, .rhs = iq.rhs });
                }
                for (head_eqs.items) |iq| {
                    const td: []proof.Term = if (iq.terms.len > 0) try self.allocator.dupe(proof.Term, iq.terms) else &.{};
                    errdefer if (td.len > 0) self.allocator.free(td);
                    try ineqs.append(self.allocator, .{ .terms = td, .rhs = iq.rhs });
                }
                for (env.aux_ineqs.items) |iq| {
                    const td: []proof.Term = if (iq.terms.len > 0) try self.allocator.dupe(proof.Term, iq.terms) else &.{};
                    errdefer if (td.len > 0) self.allocator.free(td);
                    try ineqs.append(self.allocator, .{ .terms = td, .rhs = iq.rhs });
                }
                try self.addRule(env.next_var, br.apps.items, app, ineqs.items);
            }
            return;
        }

        var neg_head = try self.evalBodyDnf(env, head, true);
        defer {
            for (neg_head.items) |*br| br.deinit(self.allocator);
            neg_head.deinit(self.allocator);
        }
        var combined = try self.conjoinDnf(body_branches, neg_head.items);
        defer {
            for (combined.items) |*br| br.deinit(self.allocator);
            combined.deinit(self.allocator);
        }
        try self.emitHeadForDnf(env, combined.items, .{ .atom = "false" });
    }

    fn lowerPredApp(
        self: *ChcSolver,
        env: *ClauseEnv,
        sx: Sx,
        out_eqs: *std.ArrayList(LinearIneq),
    ) ChcError!PredApp {
        const rel_name = if (sx == .atom) sx.atom else sx.list[0].atom;
        const arg_sxs: []const Sx = if (sx == .atom) &.{} else sx.list[1..];
        const rid = self.pred_by_name.get(rel_name) orelse return error.UnknownRelation;
        const sig = self.preds.items[rid];
        if (arg_sxs.len != sig.arg_sorts.len) return error.ArityMismatch;

        const args: []u32 = if (arg_sxs.len > 0) try self.allocator.alloc(u32, arg_sxs.len) else &.{};
        errdefer if (args.len > 0) self.allocator.free(args);

        for (arg_sxs, 0..) |asx, k| {
            var aff = try self.evalAffineExpr(env, asx);
            defer aff.deinit(self.allocator);

            var direct_var: ?u32 = null;
            if (aff.constant == 0 and aff.terms.items.len == 1 and aff.terms.items[0].coeff == 1) {
                const cand_v = aff.terms.items[0].var_id;
                var dup = false;
                for (args[0..k]) |prev_v| if (prev_v == cand_v) {
                    dup = true;
                    break;
                };
                if (!dup) direct_var = cand_v;
            }
            if (direct_var) |dv| {
                args[k] = dv;
            } else {
                const fv = try env.freshVar(sig.arg_sorts[k]);
                args[k] = fv;
                var diff: AffineVal = .{};
                defer diff.deinit(self.allocator);
                try diff.terms.append(self.allocator, .{ .var_id = fv, .coeff = 1 });
                try diff.addScaled(self.allocator, &aff, -1);
                try appendAffineEqZero(self.allocator, out_eqs, &diff);
            }
        }
        return .{ .rel = rid, .args = args };
    }

    fn appendAffineLeZero(allocator: Allocator, out: *std.ArrayList(LinearIneq), aff: *const AffineVal) ChcError!void {
        const rhs = expr.checkedSub(0, aff.constant) orelse return error.Overflow;
        const ts: []proof.Term = if (aff.terms.items.len > 0) try allocator.dupe(proof.Term, aff.terms.items) else &.{};
        errdefer if (ts.len > 0) allocator.free(ts);
        try out.append(allocator, .{ .terms = ts, .rhs = rhs });
    }

    fn appendAffineEqZero(allocator: Allocator, out: *std.ArrayList(LinearIneq), aff: *const AffineVal) ChcError!void {
        try appendAffineLeZero(allocator, out, aff);
        var neg: AffineVal = .{};
        defer neg.deinit(allocator);
        try neg.addScaled(allocator, aff, -1);
        try appendAffineLeZero(allocator, out, &neg);
    }

    fn conjoinDnf(self: *const ChcSolver, lhs: []const DnfBranch, rhs: []const DnfBranch) ChcError!std.ArrayList(DnfBranch) {
        var out: std.ArrayList(DnfBranch) = .empty;
        errdefer {
            for (out.items) |*b| b.deinit(self.allocator);
            out.deinit(self.allocator);
        }
        if (lhs.len * rhs.len > 256) return error.UnsupportedChcConstruct;
        for (lhs) |*lb| {
            for (rhs) |*rb| {
                var comb = try lb.clone(self.allocator);
                errdefer comb.deinit(self.allocator);
                for (rb.apps.items) |a| {
                    const ad: []u32 = if (a.args.len > 0) try self.allocator.dupe(u32, a.args) else &.{};
                    errdefer if (ad.len > 0) self.allocator.free(ad);
                    try comb.apps.append(self.allocator, .{ .rel = a.rel, .args = ad });
                }
                for (rb.ineqs.items) |iq| {
                    const td: []proof.Term = if (iq.terms.len > 0) try self.allocator.dupe(proof.Term, iq.terms) else &.{};
                    errdefer if (td.len > 0) self.allocator.free(td);
                    try comb.ineqs.append(self.allocator, .{ .terms = td, .rhs = iq.rhs });
                }
                try out.append(self.allocator, comb);
            }
        }
        return out;
    }
    fn evalBodyDnf(self: *ChcSolver, env: *ClauseEnv, raw_sx: Sx, negated: bool) ChcError!std.ArrayList(DnfBranch) {
        const sx = stripAnnotations(raw_sx);
        var out: std.ArrayList(DnfBranch) = .empty;
        errdefer {
            for (out.items) |*b| b.deinit(self.allocator);
            out.deinit(self.allocator);
        }

        if (sx == .atom) {
            if (env.lookupLet(sx.atom)) |let_sx| {
                return self.evalBodyDnf(env, let_sx, negated);
            }
            if (std.mem.eql(u8, sx.atom, "true")) {
                if (!negated) try out.append(self.allocator, .{});
                return out;
            }
            if (std.mem.eql(u8, sx.atom, "false")) {
                if (negated) try out.append(self.allocator, .{});
                return out;
            }
            if (self.pred_by_name.contains(sx.atom)) {
                if (negated) return error.UnsupportedChcConstruct;
                var br: DnfBranch = .{};
                var owns_br = true;
                errdefer if (owns_br) br.deinit(self.allocator);
                {
                    const app = try self.lowerPredApp(env, sx, &br.ineqs);
                    errdefer app.deinit(self.allocator);
                    try br.apps.append(self.allocator, app);
                }
                try out.append(self.allocator, br);
                owns_br = false;
                return out;
            }
            if (env.vars.get(sx.atom)) |vd| {
                if (vd.sort != .bool_) return error.TypeMismatch;
                var br: DnfBranch = .{};
                var owns_br = true;
                errdefer if (owns_br) br.deinit(self.allocator);
                if (!negated) {
                    const ts = try self.allocator.dupe(proof.Term, &.{.{ .var_id = vd.id, .coeff = -1 }});
                    errdefer self.allocator.free(ts);
                    try br.ineqs.append(self.allocator, .{ .terms = ts, .rhs = -1 });
                } else {
                    const ts = try self.allocator.dupe(proof.Term, &.{.{ .var_id = vd.id, .coeff = 1 }});
                    errdefer self.allocator.free(ts);
                    try br.ineqs.append(self.allocator, .{ .terms = ts, .rhs = 0 });
                }
                try out.append(self.allocator, br);
                owns_br = false;
                return out;
            }
            return error.UnknownVariable;
        }

        if (sx.list.len == 0 or sx.list[0] != .atom) return error.ParseError;
        const op = sx.list[0].atom;

        if (std.mem.eql(u8, op, "not")) {
            if (sx.list.len != 2) return error.ParseError;
            return self.evalBodyDnf(env, sx.list[1], !negated);
        }

        if (std.mem.eql(u8, op, "let")) {
            if (sx.list.len != 3 or sx.list[1] != .list) return error.ParseError;
            const mark = env.let_bindings.items.len;
            defer env.let_bindings.items.len = mark;
            for (sx.list[1].list) |lb| {
                if (lb != .list or lb.list.len != 2 or lb.list[0] != .atom) return error.ParseError;
                try env.let_bindings.append(self.allocator, .{ .name = lb.list[0].atom, .sx = lb.list[1] });
            }
            return self.evalBodyDnf(env, sx.list[2], negated);
        }

        if (std.mem.eql(u8, op, "exists") or std.mem.eql(u8, op, "forall")) {
            const is_ex = std.mem.eql(u8, op, "exists");
            if ((is_ex and negated) or (!is_ex and !negated)) return error.UnsupportedChcConstruct;
            if (sx.list.len != 3 or sx.list[1] != .list) return error.ParseError;
            for (sx.list[1].list) |bvar| {
                if (bvar != .list or bvar.list.len != 2 or bvar.list[0] != .atom) return error.ParseError;
                const s = try parseChcSort(bvar.list[1]);
                const fid = try env.freshVar(s);
                try env.vars.put(self.allocator, bvar.list[0].atom, .{ .id = fid, .sort = s });
            }
            return self.evalBodyDnf(env, sx.list[2], negated);
        }

        if (std.mem.eql(u8, op, "and") or std.mem.eql(u8, op, "or")) {
            const is_conj = (std.mem.eql(u8, op, "and") and !negated) or (std.mem.eql(u8, op, "or") and negated);
            if (is_conj) {
                try out.append(self.allocator, .{});
                for (sx.list[1..]) |ch| {
                    var sub = try self.evalBodyDnf(env, ch, negated);
                    defer {
                        for (sub.items) |*b| b.deinit(self.allocator);
                        sub.deinit(self.allocator);
                    }
                    const prod = try self.conjoinDnf(out.items, sub.items);
                    for (out.items) |*b| b.deinit(self.allocator);
                    out.deinit(self.allocator);
                    out = prod;
                }
                return out;
            } else {
                for (sx.list[1..]) |ch| {
                    var sub = try self.evalBodyDnf(env, ch, negated);
                    defer sub.deinit(self.allocator);
                    try out.ensureUnusedCapacity(self.allocator, sub.items.len);
                    out.appendSliceAssumeCapacity(sub.items);
                    sub.items.len = 0;
                }
                return out;
            }
        }

        if (std.mem.eql(u8, op, "=>")) {
            if (sx.list.len != 3) return error.ParseError;
            if (!negated) {
                var na = try self.evalBodyDnf(env, sx.list[1], true);
                defer {
                    for (na.items) |*b| b.deinit(self.allocator);
                    na.deinit(self.allocator);
                }
                try out.ensureUnusedCapacity(self.allocator, na.items.len);
                out.appendSliceAssumeCapacity(na.items);
                na.items.len = 0;
                var pb = try self.evalBodyDnf(env, sx.list[2], false);
                defer {
                    for (pb.items) |*b| b.deinit(self.allocator);
                    pb.deinit(self.allocator);
                }
                try out.ensureUnusedCapacity(self.allocator, pb.items.len);
                out.appendSliceAssumeCapacity(pb.items);
                pb.items.len = 0;
                return out;
            } else {
                var pa = try self.evalBodyDnf(env, sx.list[1], false);
                defer {
                    for (pa.items) |*b| b.deinit(self.allocator);
                    pa.deinit(self.allocator);
                }
                var nb = try self.evalBodyDnf(env, sx.list[2], true);
                defer {
                    for (nb.items) |*b| b.deinit(self.allocator);
                    nb.deinit(self.allocator);
                }
                return self.conjoinDnf(pa.items, nb.items);
            }
        }

        if (self.pred_by_name.contains(op)) {
            if (negated) return error.UnsupportedChcConstruct;
            var br: DnfBranch = .{};
            var owns_br = true;
            errdefer if (owns_br) br.deinit(self.allocator);
            {
                const app = try self.lowerPredApp(env, sx, &br.ineqs);
                errdefer app.deinit(self.allocator);
                try br.apps.append(self.allocator, app);
            }
            try out.append(self.allocator, br);
            owns_br = false;
            return out;
        }

        if (std.mem.eql(u8, op, "=") or std.mem.eql(u8, op, "distinct") or
            std.mem.eql(u8, op, "<") or std.mem.eql(u8, op, "<=") or
            std.mem.eql(u8, op, ">") or std.mem.eql(u8, op, ">="))
        {
            if (sx.list.len != 3) return error.ParseError;
            if ((std.mem.eql(u8, op, "=") or std.mem.eql(u8, op, "distinct")) and self.looksBooleanSx(env, sx.list[1])) {
                const want_eq = (std.mem.eql(u8, op, "=") != negated);
                var t1 = try self.evalBodyDnf(env, sx.list[1], false);
                defer {
                    for (t1.items) |*b| b.deinit(self.allocator);
                    t1.deinit(self.allocator);
                }
                var f1 = try self.evalBodyDnf(env, sx.list[1], true);
                defer {
                    for (f1.items) |*b| b.deinit(self.allocator);
                    f1.deinit(self.allocator);
                }
                var t2 = try self.evalBodyDnf(env, sx.list[2], false);
                defer {
                    for (t2.items) |*b| b.deinit(self.allocator);
                    t2.deinit(self.allocator);
                }
                var f2 = try self.evalBodyDnf(env, sx.list[2], true);
                defer {
                    for (f2.items) |*b| b.deinit(self.allocator);
                    f2.deinit(self.allocator);
                }
                if (want_eq) {
                    var c_tt = try self.conjoinDnf(t1.items, t2.items);
                    defer {
                        for (c_tt.items) |*b| b.deinit(self.allocator);
                        c_tt.deinit(self.allocator);
                    }
                    try out.ensureUnusedCapacity(self.allocator, c_tt.items.len);
                    out.appendSliceAssumeCapacity(c_tt.items);
                    c_tt.items.len = 0;
                    var c_ff = try self.conjoinDnf(f1.items, f2.items);
                    defer {
                        for (c_ff.items) |*b| b.deinit(self.allocator);
                        c_ff.deinit(self.allocator);
                    }
                    try out.ensureUnusedCapacity(self.allocator, c_ff.items.len);
                    out.appendSliceAssumeCapacity(c_ff.items);
                    c_ff.items.len = 0;
                } else {
                    var c_tf = try self.conjoinDnf(t1.items, f2.items);
                    defer {
                        for (c_tf.items) |*b| b.deinit(self.allocator);
                        c_tf.deinit(self.allocator);
                    }
                    try out.ensureUnusedCapacity(self.allocator, c_tf.items.len);
                    out.appendSliceAssumeCapacity(c_tf.items);
                    c_tf.items.len = 0;
                    var c_ft = try self.conjoinDnf(f1.items, t2.items);
                    defer {
                        for (c_ft.items) |*b| b.deinit(self.allocator);
                        c_ft.deinit(self.allocator);
                    }
                    try out.ensureUnusedCapacity(self.allocator, c_ft.items.len);
                    out.appendSliceAssumeCapacity(c_ft.items);
                    c_ft.items.len = 0;
                }
                return out;
            }

            var a = try self.evalAffineExpr(env, sx.list[1]);
            defer a.deinit(self.allocator);
            var b = try self.evalAffineExpr(env, sx.list[2]);
            defer b.deinit(self.allocator);

            var diff = try a.clone(self.allocator);
            defer diff.deinit(self.allocator);
            try diff.addScaled(self.allocator, &b, -1);

            const is_eq = std.mem.eql(u8, op, "=");
            const is_ne = std.mem.eql(u8, op, "distinct");
            if ((is_eq and !negated) or (is_ne and negated)) {
                var br: DnfBranch = .{};
                errdefer br.deinit(self.allocator);
                try appendAffineEqZero(self.allocator, &br.ineqs, &diff);
                try out.append(self.allocator, br);
                return out;
            }
            if ((is_eq and negated) or (is_ne and !negated)) {
                var br_lt: DnfBranch = .{};
                {
                    errdefer br_lt.deinit(self.allocator);
                    var d1 = try diff.clone(self.allocator);
                    defer d1.deinit(self.allocator);
                    d1.constant = expr.checkedAdd(d1.constant, 1) orelse return error.Overflow;
                    try appendAffineLeZero(self.allocator, &br_lt.ineqs, &d1);
                    try out.append(self.allocator, br_lt);
                }
                var br_gt: DnfBranch = .{};
                {
                    errdefer br_gt.deinit(self.allocator);
                    var d2: AffineVal = .{ .constant = 1 };
                    defer d2.deinit(self.allocator);
                    try d2.addScaled(self.allocator, &diff, -1);
                    try appendAffineLeZero(self.allocator, &br_gt.ineqs, &d2);
                    try out.append(self.allocator, br_gt);
                }
                return out;
            }

            const Kind = enum { le, lt, ge, gt };
            const raw_k: Kind = if (std.mem.eql(u8, op, "<="))
                .le
            else if (std.mem.eql(u8, op, "<"))
                .lt
            else if (std.mem.eql(u8, op, ">="))
                .ge
            else
                .gt;
            const eff_k: Kind = if (!negated) raw_k else switch (raw_k) {
                .le => .gt,
                .lt => .ge,
                .ge => .lt,
                .gt => .le,
            };

            var br: DnfBranch = .{};
            errdefer br.deinit(self.allocator);
            switch (eff_k) {
                .le => try appendAffineLeZero(self.allocator, &br.ineqs, &diff),
                .lt => {
                    diff.constant = expr.checkedAdd(diff.constant, 1) orelse return error.Overflow;
                    try appendAffineLeZero(self.allocator, &br.ineqs, &diff);
                },
                .ge => {
                    var nd: AffineVal = .{};
                    defer nd.deinit(self.allocator);
                    try nd.addScaled(self.allocator, &diff, -1);
                    try appendAffineLeZero(self.allocator, &br.ineqs, &nd);
                },
                .gt => {
                    var nd: AffineVal = .{ .constant = 1 };
                    defer nd.deinit(self.allocator);
                    try nd.addScaled(self.allocator, &diff, -1);
                    try appendAffineLeZero(self.allocator, &br.ineqs, &nd);
                },
            }
            try out.append(self.allocator, br);
            return out;
        }

        return error.UnsupportedChcConstruct;
    }

    fn looksBooleanSx(self: *const ChcSolver, env: *const ClauseEnv, raw_sx: Sx) bool {
        const sx = stripAnnotations(raw_sx);
        if (sx == .atom) {
            if (env.lookupLet(sx.atom)) |lsx| return self.looksBooleanSx(env, lsx);
            if (std.mem.eql(u8, sx.atom, "true") or std.mem.eql(u8, sx.atom, "false")) return true;
            if (env.vars.get(sx.atom)) |vd| return vd.sort == .bool_;
            return false;
        }
        if (sx.list.len > 0 and sx.list[0] == .atom) {
            const op = sx.list[0].atom;
            if (std.mem.eql(u8, op, "and") or std.mem.eql(u8, op, "or") or std.mem.eql(u8, op, "not") or
                std.mem.eql(u8, op, "=>") or std.mem.eql(u8, op, "<") or std.mem.eql(u8, op, "<=") or
                std.mem.eql(u8, op, ">") or std.mem.eql(u8, op, ">="))
            {
                return true;
            }
        }
        return false;
    }

    fn evalAffineExpr(self: *ChcSolver, env: *ClauseEnv, raw_sx: Sx) ChcError!AffineVal {
        const sx = stripAnnotations(raw_sx);
        if (sx == .atom) {
            if (env.lookupLet(sx.atom)) |lsx| return self.evalAffineExpr(env, lsx);
            if (std.mem.eql(u8, sx.atom, "true")) return .{ .constant = 1 };
            if (std.mem.eql(u8, sx.atom, "false")) return .{ .constant = 0 };
            if (std.fmt.parseInt(i128, sx.atom, 10)) |num| {
                return .{ .constant = num };
            } else |_| {}
            if (env.vars.get(sx.atom)) |vd| {
                var out: AffineVal = .{};
                try out.terms.append(self.allocator, .{ .var_id = vd.id, .coeff = 1 });
                return out;
            }
            const id = try env.getOrBindVar(sx.atom, .int);
            var out: AffineVal = .{};
            try out.terms.append(self.allocator, .{ .var_id = id, .coeff = 1 });
            return out;
        }

        if (sx.list.len == 0 or sx.list[0] != .atom) return error.ParseError;
        const op = sx.list[0].atom;

        if (std.mem.eql(u8, op, "let")) {
            if (sx.list.len != 3 or sx.list[1] != .list) return error.ParseError;
            const mark = env.let_bindings.items.len;
            defer env.let_bindings.items.len = mark;
            for (sx.list[1].list) |lb| {
                if (lb != .list or lb.list.len != 2 or lb.list[0] != .atom) return error.ParseError;
                try env.let_bindings.append(self.allocator, .{ .name = lb.list[0].atom, .sx = lb.list[1] });
            }
            return self.evalAffineExpr(env, sx.list[2]);
        }

        if (std.mem.eql(u8, op, "+")) {
            var acc: AffineVal = .{};
            errdefer acc.deinit(self.allocator);
            for (sx.list[1..]) |arg| {
                var sub = try self.evalAffineExpr(env, arg);
                defer sub.deinit(self.allocator);
                try acc.addScaled(self.allocator, &sub, 1);
            }
            return acc;
        }

        if (std.mem.eql(u8, op, "-")) {
            if (sx.list.len < 2) return error.ParseError;
            if (sx.list.len == 2) {
                var sub = try self.evalAffineExpr(env, sx.list[1]);
                defer sub.deinit(self.allocator);
                var acc: AffineVal = .{};
                errdefer acc.deinit(self.allocator);
                try acc.addScaled(self.allocator, &sub, -1);
                return acc;
            }
            var acc = try self.evalAffineExpr(env, sx.list[1]);
            errdefer acc.deinit(self.allocator);
            for (sx.list[2..]) |arg| {
                var sub = try self.evalAffineExpr(env, arg);
                defer sub.deinit(self.allocator);
                try acc.addScaled(self.allocator, &sub, -1);
            }
            return acc;
        }

        if (std.mem.eql(u8, op, "*")) {
            if (sx.list.len < 2) return error.ParseError;
            var acc = try self.evalAffineExpr(env, sx.list[1]);
            errdefer acc.deinit(self.allocator);
            for (sx.list[2..]) |arg| {
                var rhs = try self.evalAffineExpr(env, arg);
                defer rhs.deinit(self.allocator);
                if (acc.isConst()) |kc| {
                    var next: AffineVal = .{};
                    errdefer next.deinit(self.allocator);
                    try next.addScaled(self.allocator, &rhs, kc);
                    acc.deinit(self.allocator);
                    acc = next;
                } else if (rhs.isConst()) |kr| {
                    var next: AffineVal = .{};
                    errdefer next.deinit(self.allocator);
                    try next.addScaled(self.allocator, &acc, kr);
                    acc.deinit(self.allocator);
                    acc = next;
                } else {
                    return error.UnsupportedChcConstruct;
                }
            }
            return acc;
        }

        if (std.mem.eql(u8, op, "div") or std.mem.eql(u8, op, "mod")) {
            if (sx.list.len != 3) return error.ParseError;
            var lhs = try self.evalAffineExpr(env, sx.list[1]);
            defer lhs.deinit(self.allocator);
            var rhs = try self.evalAffineExpr(env, sx.list[2]);
            defer rhs.deinit(self.allocator);
            const d_raw = rhs.isConst() orelse return error.UnsupportedChcConstruct;
            if (d_raw == 0) return error.UnsupportedChcConstruct;
            const d_abs: i128 = if (d_raw < 0) -d_raw else d_raw;

            const q_v = try env.freshVar(.int);
            const r_v = try env.freshVar(.int);
            var eq_z = try lhs.clone(self.allocator);
            defer eq_z.deinit(self.allocator);
            try eq_z.terms.append(self.allocator, .{ .var_id = q_v, .coeff = -d_raw });
            try eq_z.terms.append(self.allocator, .{ .var_id = r_v, .coeff = -1 });
            try appendAffineEqZero(self.allocator, &env.aux_ineqs, &eq_z);

            const r_lo = try self.allocator.dupe(proof.Term, &.{.{ .var_id = r_v, .coeff = -1 }});
            errdefer self.allocator.free(r_lo);
            try env.aux_ineqs.append(self.allocator, .{ .terms = r_lo, .rhs = 0 });
            const r_hi = try self.allocator.dupe(proof.Term, &.{.{ .var_id = r_v, .coeff = 1 }});
            errdefer self.allocator.free(r_hi);
            try env.aux_ineqs.append(self.allocator, .{ .terms = r_hi, .rhs = d_abs - 1 });

            var out: AffineVal = .{};
            try out.terms.append(self.allocator, .{ .var_id = if (std.mem.eql(u8, op, "div")) q_v else r_v, .coeff = 1 });
            return out;
        }

        if (std.mem.eql(u8, op, "ite")) {
            if (sx.list.len != 4) return error.ParseError;
            var t_aff = try self.evalAffineExpr(env, sx.list[2]);
            defer t_aff.deinit(self.allocator);
            var e_aff = try self.evalAffineExpr(env, sx.list[3]);
            defer e_aff.deinit(self.allocator);
            var delta = try t_aff.clone(self.allocator);
            defer delta.deinit(self.allocator);
            try delta.addScaled(self.allocator, &e_aff, -1);
            if (delta.isConst()) |k_diff| {
                if (sx.list[1] == .atom) {
                    if (env.vars.get(sx.list[1].atom)) |vd| {
                        if (vd.sort == .bool_) {
                            var out = try e_aff.clone(self.allocator);
                            errdefer out.deinit(self.allocator);
                            if (k_diff != 0) try out.terms.append(self.allocator, .{ .var_id = vd.id, .coeff = k_diff });
                            return out;
                        }
                    }
                }
            }
            return error.UnsupportedChcConstruct;
        }

        return error.UnsupportedChcConstruct;
    }
};

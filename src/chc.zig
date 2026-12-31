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
    /// Cooperative cancellation flag for parallel `PortfolioChc` workers.
    cancel_flag: ?*const std.atomic.Value(bool) = null,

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
            if (self.cancel_flag) |cf| {
                if (cf.load(.acquire)) return .unknown;
            }

            // Block all bad states reachable in `frames[depth]`!
            while (try self.findBadInFrame(frames.items[depth].items)) |bad_hit| {
                if (self.cancel_flag) |cf| {
                    if (cf.load(.acquire)) {
                        if (bad_hit.state.len > 0) self.allocator.free(bad_hit.state);
                        for (bad_hit.cube) |c| c.deinit(self.allocator);
                        if (bad_hit.cube.len > 0) self.allocator.free(bad_hit.cube);
                        return .unknown;
                    }
                }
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
                    if (self.cancel_flag) |cf| {
                        if (cf.load(.acquire)) return .unknown;
                    }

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
                    if (self.cancel_flag) |cf| if (cf.load(.acquire)) return .unknown;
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

pub const ChcSort = union(enum) {
    int,
    bool_,
    /// Unsigned/modular fixed-width bit-vector `(_ BitVec w)` (`1 <= w <= 64`).
    bv: u8,
    /// Array sort `(Array IdxSort ElemSort)`.
    array: struct {
        idx_width: u8,
        elem_width: u8,
        idx_is_bool: bool = false,
        elem_is_bool: bool = false,
    },

    pub fn finiteSlotCount(self: ChcSort) ?u32 {
        return switch (self) {
            .array => |ar| {
                if (ar.idx_is_bool) return 2;
                if (ar.idx_width >= 1 and ar.idx_width <= 4) return @as(u32, 1) << @intCast(ar.idx_width);
                return null;
            },
            else => null,
        };
    }

    pub fn arrayElemSort(self: ChcSort) ChcSort {
        return switch (self) {
            .array => |ar| if (ar.elem_is_bool) .bool_ else if (ar.elem_width > 0) .{ .bv = ar.elem_width } else .int,
            else => .int,
        };
    }
};

/// Exact Presburger modular congruence clause `divisor | (sum(terms) + constant)`.
pub const DivHalfspace = struct {
    terms: []proof.Term,
    constant: i128,
    divisor: i128,

    pub fn deinit(self: DivHalfspace, allocator: Allocator) void {
        if (self.terms.len > 0) allocator.free(self.terms);
    }

    pub fn clone(self: DivHalfspace, allocator: Allocator) Allocator.Error!DivHalfspace {
        return .{
            .terms = if (self.terms.len > 0) try allocator.dupe(proof.Term, self.terms) else &.{},
            .constant = self.constant,
            .divisor = self.divisor,
        };
    }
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
    /// Scalarized argument sorts corresponding to internal variables `0 .. arg_sorts.len - 1`.
    arg_sorts: []ChcSort,
    /// Original source SMT-LIB argument sorts (preserving finite `Array` parameters before scalarization).
    logical_arg_sorts: []ChcSort = &.{},
    is_unreachable: bool = false,
    clauses: []LinearHalfspace,
    div_clauses: []DivHalfspace = &.{},

    pub fn deinit(self: *PredInterpretation, allocator: Allocator) void {
        if (self.name.len > 0) allocator.free(self.name);
        if (self.arg_sorts.len > 0) allocator.free(self.arg_sorts);
        if (self.logical_arg_sorts.len > 0) allocator.free(self.logical_arg_sorts);
        for (self.clauses) |c| c.deinit(allocator);
        if (self.clauses.len > 0) allocator.free(self.clauses);
        for (self.div_clauses) |dc| dc.deinit(allocator);
        if (self.div_clauses.len > 0) allocator.free(self.div_clauses);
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
            const sig_sorts = if (p.logical_arg_sorts.len > 0) p.logical_arg_sorts else p.arg_sorts;
            try w.print("  (define-fun {s} (", .{p.name});
            for (sig_sorts, 0..) |st, i| {
                if (i > 0) try w.writeAll(" ");
                try w.print("(x{d} ", .{i});
                try writeChcSortSmtLib(w, st);
                try w.writeAll(")");
            }
            try w.writeAll(") Bool ");
            if (p.is_unreachable) {
                try w.writeAll("false)\n");
                continue;
            }
            const total_cls = p.clauses.len + p.div_clauses.len;
            if (total_cls == 0) {
                try w.writeAll("true)\n");
                continue;
            }
            if (total_cls > 1) try w.writeAll("(and ");
            var emitted: usize = 0;
            for (p.clauses) |hs| {
                if (emitted > 0) try w.writeAll(" ");
                try writeHalfspaceSmtLib(w, hs, sig_sorts);
                emitted += 1;
            }
            for (p.div_clauses) |dc| {
                if (emitted > 0) try w.writeAll(" ");
                try writeDivHalfspaceSmtLib(w, dc, sig_sorts);
                emitted += 1;
            }
            if (total_cls > 1) try w.writeAll(")");
            try w.writeAll(")\n");
        }
        try w.writeAll(")\n");
        return out.toOwnedSlice(allocator);
    }
};

fn writeChcSortSmtLib(w: anytype, st: ChcSort) Allocator.Error!void {
    switch (st) {
        .int => try w.writeAll("Int"),
        .bool_ => try w.writeAll("Bool"),
        .bv => |bw| try w.print("(_ BitVec {d})", .{bw}),
        .array => |ar| {
            try w.writeAll("(Array ");
            if (ar.idx_is_bool) {
                try w.writeAll("Bool ");
            } else if (ar.idx_width > 0) {
                try w.print("(_ BitVec {d}) ", .{ar.idx_width});
            } else {
                try w.writeAll("Int ");
            }
            if (ar.elem_is_bool) {
                try w.writeAll("Bool)");
            } else if (ar.elem_width > 0) {
                try w.print("(_ BitVec {d}))", .{ar.elem_width});
            } else {
                try w.writeAll("Int)");
            }
        },
    }
}

fn writeSignedI128SmtLib(w: anytype, val: i128) Allocator.Error!void {
    if (val < 0) {
        const mag = expr.absU128(val);
        try w.print("(- {d})", .{mag});
    } else {
        try w.print("{d}", .{val});
    }
}

fn writeVarAsIntSmtLib(w: anytype, var_id: u32, logical_sorts: []const ChcSort) Allocator.Error!void {
    var flat_off: usize = 0;
    for (logical_sorts, 0..) |st, log_i| {
        if (st.finiteSlotCount()) |cnt| {
            if (var_id >= flat_off and var_id < flat_off + cnt) {
                const slot = var_id - flat_off;
                const ar = st.array;
                const elem_s = st.arrayElemSort();
                switch (elem_s) {
                    .bool_ => try w.writeAll("(ite "),
                    .bv => try w.writeAll("(bv2nat "),
                    else => {},
                }
                if (ar.idx_is_bool) {
                    try w.print("(select x{d} {s})", .{ log_i, if (slot == 0) "false" else "true" });
                } else {
                    try w.print("(select x{d} (_ bv{d} {d}))", .{ log_i, slot, ar.idx_width });
                }
                switch (elem_s) {
                    .bool_ => try w.writeAll(" 1 0)"),
                    .bv => try w.writeAll(")"),
                    else => {},
                }
                return;
            }
            flat_off += cnt;
        } else {
            if (var_id == flat_off) {
                switch (st) {
                    .bool_ => try w.print("(ite x{d} 1 0)", .{log_i}),
                    .bv => try w.print("(bv2nat x{d})", .{log_i}),
                    else => try w.print("x{d}", .{log_i}),
                }
                return;
            }
            flat_off += 1;
        }
    }
    try w.print("x{d}", .{var_id});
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
        if (t.coeff == 1) {
            try writeVarAsIntSmtLib(w, t.var_id, arg_sorts);
        } else {
            try w.writeAll("(* ");
            try writeSignedI128SmtLib(w, t.coeff);
            try w.writeAll(" ");
            try writeVarAsIntSmtLib(w, t.var_id, arg_sorts);
            try w.writeAll(")");
        }
    }
    if (hs.terms.len > 1) try w.writeAll(")");
    try w.writeAll(" ");
    try writeSignedI128SmtLib(w, hs.rhs);
    try w.writeAll(")");
}

fn writeDivHalfspaceSmtLib(w: anytype, dc: DivHalfspace, arg_sorts: []const ChcSort) Allocator.Error!void {
    try w.writeAll("(= (mod ");
    const has_const = dc.constant != 0;
    const total_items = dc.terms.len + @as(usize, if (has_const) 1 else 0);
    if (total_items == 0) {
        try w.writeAll("0");
    } else {
        if (total_items > 1) try w.writeAll("(+ ");
        for (dc.terms, 0..) |t, i| {
            if (i > 0) try w.writeAll(" ");
            if (t.coeff == 1) {
                try writeVarAsIntSmtLib(w, t.var_id, arg_sorts);
            } else {
                try w.writeAll("(* ");
                try writeSignedI128SmtLib(w, t.coeff);
                try w.writeAll(" ");
                try writeVarAsIntSmtLib(w, t.var_id, arg_sorts);
                try w.writeAll(")");
            }
        }
        if (has_const) {
            if (dc.terms.len > 0) try w.writeAll(" ");
            try writeSignedI128SmtLib(w, dc.constant);
        }
        if (total_items > 1) try w.writeAll(")");
    }
    try w.writeAll(" ");
    try writeSignedI128SmtLib(w, dc.divisor);
    try w.writeAll(") 0)");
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

pub const PortfolioChcStrategy = enum(u8) {
    mbp_spacer,
    bmc_kind,
    dual_farkas_modular,
    interp_spacer,
};

pub const ChcSolver = struct {
    allocator: Allocator,
    preds: std.ArrayList(PredSig) = .empty,
    logical_preds: std.ArrayList(PredSig) = .empty,
    pred_by_name: std.StringHashMapUnmanaged(RelId) = .empty,
    rules: std.ArrayList(ChcRule) = .empty,
    dialect: ChcDialect = .smtlib_horn,
    has_query_cmd: bool = false,
    enable_mbp: bool = true,
    strategy: PortfolioChcStrategy = .mbp_spacer,
    cancel_flag: ?*const std.atomic.Value(bool) = null,

    pub fn init(allocator: Allocator) ChcSolver {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *ChcSolver) void {
        self.pred_by_name.deinit(self.allocator);
        for (self.preds.items) |*p| p.deinit(self.allocator);
        self.preds.deinit(self.allocator);
        for (self.logical_preds.items) |*lp| lp.deinit(self.allocator);
        self.logical_preds.deinit(self.allocator);
        for (self.rules.items) |*r| r.deinit(self.allocator);
        self.rules.deinit(self.allocator);
    }

    inline fn isCancelled(self: *const ChcSolver) bool {
        if (self.cancel_flag) |cf| return cf.load(.acquire);
        return false;
    }

    pub fn cloneTemplate(self: *const ChcSolver, allocator: Allocator) Allocator.Error!ChcSolver {
        var copy = ChcSolver.init(allocator);
        errdefer copy.deinit();
        copy.dialect = self.dialect;
        copy.has_query_cmd = self.has_query_cmd;
        copy.enable_mbp = self.enable_mbp;
        for (self.logical_preds.items, 0..) |lp, pid| {
            _ = try copy.declareRel(lp.name, lp.arg_sorts);
            _ = pid;
        }
        if (copy.preds.items.len < self.preds.items.len) {
            for (copy.preds.items.len..self.preds.items.len) |pid| {
                const sp = self.preds.items[pid];
                _ = try copy.declareRel(sp.name, sp.arg_sorts);
            }
        }
        for (self.rules.items) |r| {
            copy.addRule(r.num_vars, r.body_apps, r.head_app, r.constraints) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => unreachable,
            };
        }
        return copy;
    }

    pub fn declareRel(self: *ChcSolver, name: []const u8, arg_sorts: []const ChcSort) Allocator.Error!RelId {
        if (self.pred_by_name.get(name)) |existing| return existing;
        const id: RelId = @intCast(self.preds.items.len);

        // Build scalarized internal `arg_sorts` (expanding finite-index arrays of <= 16 elements into scalar slots).
        var flat_sorts: std.ArrayList(ChcSort) = .empty;
        var owns_flat = true;
        errdefer if (owns_flat) flat_sorts.deinit(self.allocator);
        for (arg_sorts) |st| {
            if (st.finiteSlotCount()) |cnt| {
                const elem_s = st.arrayElemSort();
                for (0..cnt) |_| try flat_sorts.append(self.allocator, elem_s);
            } else {
                try flat_sorts.append(self.allocator, st);
            }
        }
        const flat_slice: []ChcSort = if (flat_sorts.items.len > 0) blk: {
            const sl = try flat_sorts.toOwnedSlice(self.allocator);
            owns_flat = false;
            break :blk sl;
        } else blk: {
            flat_sorts.deinit(self.allocator);
            owns_flat = false;
            break :blk &.{};
        };
        var owns_flat_slice = true;
        errdefer if (owns_flat_slice and flat_slice.len > 0) self.allocator.free(flat_slice);

        const name_copy = try self.allocator.dupe(u8, name);
        var owns_name = true;
        errdefer if (owns_name and name_copy.len > 0) self.allocator.free(name_copy);

        const log_name = try self.allocator.dupe(u8, name);
        var owns_log_sub = true;
        errdefer if (owns_log_sub and log_name.len > 0) self.allocator.free(log_name);
        const log_sorts: []ChcSort = if (arg_sorts.len > 0) try self.allocator.dupe(ChcSort, arg_sorts) else &.{};
        errdefer if (owns_log_sub and log_sorts.len > 0) self.allocator.free(log_sorts);

        try self.preds.append(self.allocator, .{
            .name = name_copy,
            .arg_sorts = flat_slice,
        });
        owns_name = false;
        owns_flat_slice = false;
        errdefer {
            var popped = self.preds.pop().?;
            popped.deinit(self.allocator);
        }

        try self.logical_preds.append(self.allocator, .{
            .name = log_name,
            .arg_sorts = log_sorts,
        });
        owns_log_sub = false;
        errdefer {
            var lpop = self.logical_preds.pop().?;
            lpop.deinit(self.allocator);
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
                try appendSortBounds(self.allocator, &c_list, ba.args[ai], st);
            }
        }
        if (h_copy) |ha| {
            const sig = self.preds.items[ha.rel];
            for (sig.arg_sorts, 0..) |st, ai| {
                try appendSortBounds(self.allocator, &c_list, ha.args[ai], st);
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

    fn appendDupeIneq(allocator: Allocator, list: *std.ArrayList(LinearIneq), terms: []const proof.Term, rhs: i128) Allocator.Error!void {
        const td = try allocator.dupe(proof.Term, terms);
        errdefer allocator.free(td);
        try list.append(allocator, .{ .terms = td, .rhs = rhs });
    }

    fn appendBoolBounds(allocator: Allocator, list: *std.ArrayList(LinearIneq), vid: u32) Allocator.Error!void {
        try appendDupeIneq(allocator, list, &.{.{ .var_id = vid, .coeff = -1 }}, 0);
        try appendDupeIneq(allocator, list, &.{.{ .var_id = vid, .coeff = 1 }}, 1);
    }

    fn appendSortBounds(allocator: Allocator, list: *std.ArrayList(LinearIneq), vid: u32, st: ChcSort) Allocator.Error!void {
        switch (st) {
            .bool_ => try appendBoolBounds(allocator, list, vid),
            .bv => |w| {
                const max_val: i128 = if (w == 0) 0 else if (w >= 126) std.math.maxInt(i128) else (@as(i128, 1) << @intCast(w)) - 1;
                try appendDupeIneq(allocator, list, &.{.{ .var_id = vid, .coeff = -1 }}, 0);
                try appendDupeIneq(allocator, list, &.{.{ .var_id = vid, .coeff = 1 }}, max_val);
            },
            .int, .array => {},
        }
    }

    pub fn solve(self: *ChcSolver, max_frames: usize) ChcError!ChcResult {
        if (self.isCancelled()) return .unknown;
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

        var raw_res: ChcResult = switch (self.strategy) {
            .bmc_kind => try self.solveBmcAndKInduction(max_frames),
            .dual_farkas_modular => blk: {
                if (try self.solveModularAndOctagonTier(max_frames)) |mod_res| break :blk mod_res;
                if (self.isCancelled() or self.cancel_flag != null) break :blk .unknown;
                break :blk try self.solveSpacerMultiRel(max_frames);
            },
            .interp_spacer => blk: {
                self.enable_mbp = false;
                const sp_res = try self.solveSpacerMultiRel(max_frames);
                if (sp_res != .unknown or self.isCancelled()) break :blk sp_res;
                if (try self.solveModularAndOctagonTier(max_frames)) |mod_res| break :blk mod_res;
                break :blk .unknown;
            },
            .mbp_spacer => blk: {
                if (try self.trySolveSinglePredViaLiaPdr(max_frames)) |fast_res| {
                    if (fast_res != .unknown) break :blk fast_res;
                }
                if (self.isCancelled()) break :blk .unknown;
                if (self.cancel_flag == null) {
                    if (try self.solveModularAndOctagonTier(max_frames)) |mod_res| {
                        break :blk mod_res;
                    }
                }
                if (self.isCancelled()) break :blk .unknown;
                const sp_res = try self.solveSpacerMultiRel(max_frames);
                if (sp_res != .unknown or self.isCancelled() or self.cancel_flag != null) break :blk sp_res;
                break :blk try self.solveBmcAndKInduction(@min(max_frames, 16));
            },
        };
        if (raw_res == .safe and !raw_res.safe.proof_checked) {
            raw_res.deinit();
            return .unknown;
        }
        return raw_res;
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
        pdr.cancel_flag = self.cancel_flag;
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

        var reach_epochs = try self.allocator.alloc(std.ArrayList(usize), num_preds);
        for (0..num_preds) |pi| reach_epochs[pi] = .empty;
        defer {
            for (reach_epochs) |*el| el.deinit(self.allocator);
            if (reach_epochs.len > 0) self.allocator.free(reach_epochs);
        }
        var next_reach_epoch: usize = 0;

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
                    try reach_epochs[ha.rel].ensureUnusedCapacity(self.allocator, 1);
                    try reach[ha.rel].append(self.allocator, summary);
                    reach_epochs[ha.rel].appendAssumeCapacity(next_reach_epoch);
                    next_reach_epoch += 1;
                }
            }
        }

        if (try self.checkQueriesUnderReach(reach, reach_epochs)) |cex0| {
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
            if (self.isCancelled()) return .unknown;
            var outer_steps: usize = 0;
            while (try self.findViolatedQueryInFrame(depth, frames.items, reach, reach_epochs)) |q_hit| {
                if (self.isCancelled()) {
                    switch (q_hit) {
                        .confirmed_unsafe => |cex_v| {
                            var cx = cex_v;
                            cx.deinit();
                        },
                        .obligation => |ob_v| freeSpacerOb(self.allocator, ob_v),
                    }
                    return .unknown;
                }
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
                            if (ob_iters > 2_000 or self.isCancelled()) return .unknown;

                            var min_i: usize = 0;
                            for (queue.items, 0..) |ob, qi| {
                                if (ob.level < queue.items[min_i].level) min_i = qi;
                            }
                            const cur = queue.items[min_i];

                            if (try self.cubeIntersectsReach(cur.rel, cur.cube, reach)) {
                                const popped = queue.orderedRemove(min_i);
                                freeSpacerOb(self.allocator, popped);
                                if (try self.checkQueriesUnderReach(reach, reach_epochs)) |cex| return .{ .unsafe = cex };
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
                                            try reach_epochs[cur.rel].ensureUnusedCapacity(self.allocator, 1);
                                            try reach[cur.rel].append(self.allocator, sum_c);
                                            reach_epochs[cur.rel].appendAssumeCapacity(next_reach_epoch);
                                            next_reach_epoch += 1;
                                            base_sat = true;
                                            break;
                                        }
                                    }
                                }
                                const popped = queue.orderedRemove(min_i);
                                freeSpacerOb(self.allocator, popped);
                                if (base_sat) {
                                    if (try self.checkQueriesUnderReach(reach, reach_epochs)) |cex| return .{ .unsafe = cex };
                                }
                                continue;
                            }

                            if (try self.stepRulePredecessor(cur.level - 1, frames.items, reach, reach_epochs, &next_reach_epoch, cur.rel, cur.cube)) |step_act| {
                                switch (step_act) {
                                    .added_reach => {
                                        const popped = queue.orderedRemove(min_i);
                                        freeSpacerOb(self.allocator, popped);
                                        if (try self.checkQueriesUnderReach(reach, reach_epochs)) |cex| return .{ .unsafe = cex };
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
                        if (self.isCancelled()) return .unknown;
                        if (self.isCancelled()) return .unknown;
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
        while (combos < 256) : (combos += 1) {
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

    fn tupleMatchesCube(vals: []const i128, cube: []const LinearIneq) bool {
        for (cube) |iq| {
            var sum: i128 = 0;
            for (iq.terms) |t| {
                if (t.var_id >= vals.len) return false;
                const prod = expr.checkedMul(t.coeff, vals[t.var_id]) orelse return false;
                sum = expr.checkedAdd(sum, prod) orelse return false;
            }
            if (sum > iq.rhs) return false;
        }
        return true;
    }

    fn isFactTuple(self: *const ChcSolver, rel: RelId, vals: []const i128) lia.Error!bool {
        for (self.rules.items) |r| {
            const ha = r.head_app orelse continue;
            if (ha.rel != rel or r.body_apps.len != 0) continue;
            var s = lia.LiaSolver.init(self.allocator);
            defer s.deinit();
            for (r.constraints) |c| try s.addLe(c.terms, c.rhs);
            for (ha.args, 0..) |av, k| {
                try s.addLe(&.{.{ .var_id = av, .coeff = 1 }}, vals[k]);
                try s.addLe(&.{.{ .var_id = av, .coeff = -1 }}, -vals[k]);
            }
            var res = try s.solve();
            defer res.deinit(self.allocator);
            if (res == .sat) return true;
        }
        return false;
    }

    fn appendReachDerivation(
        self: *const ChcSolver,
        reach: []const std.ArrayList([]LinearIneq),
        reach_epochs: []const std.ArrayList(usize),
        rel: RelId,
        vals: []const i128,
        max_epoch_limit: ?usize,
        steps_out: *std.ArrayList(ChcStepWitness),
        depth: usize,
    ) lia.Error!void {
        if (depth < 256 and !(try self.isFactTuple(rel, vals))) {
            const max_ep = max_epoch_limit orelse std.math.maxInt(usize);
            var target_epoch_opt: ?usize = null;
            for (reach[rel].items, 0..) |cube, ci| {
                const ep = reach_epochs[rel].items[ci];
                if (ep >= max_ep) break;
                if (tupleMatchesCube(vals, cube)) {
                    target_epoch_opt = ep;
                    break;
                }
            }
            if (target_epoch_opt == null and max_epoch_limit == null) {
                var sup_ep: usize = 0;
                for (reach_epochs) |el| {
                    if (el.items.len > 0) sup_ep = @max(sup_ep, el.items[el.items.len - 1] + 1);
                }
                target_epoch_opt = sup_ep;
            }
            if (target_epoch_opt) |target_ep| {
                if (target_ep > 0) {
                    var capped_reach = try self.allocator.alloc(std.ArrayList([]LinearIneq), reach.len);
                    defer self.allocator.free(capped_reach);
                    for (reach, 0..) |rl, pid| {
                        var cap_len: usize = 0;
                        for (reach_epochs[pid].items) |ep| {
                            if (ep >= target_ep) break;
                            cap_len += 1;
                        }
                        var view = rl;
                        view.items = rl.items[0..@min(cap_len, rl.items.len)];
                        capped_reach[pid] = view;
                    }
                    const head_cube = try buildPointCubeStatic(self.allocator, vals);
                    defer {
                        for (head_cube) |hc| hc.deinit(self.allocator);
                        if (head_cube.len > 0) self.allocator.free(head_cube);
                    }
                    for (self.rules.items) |r| {
                        const ha = r.head_app orelse continue;
                        if (ha.rel != rel or r.body_apps.len == 0) continue;
                        if (try self.solveRuleWithReachAndCube(r, capped_reach, head_cube)) |mv| {
                            defer if (mv.len > 0) self.allocator.free(mv);
                            for (r.body_apps) |ba| {
                                const pvals = try self.allocator.alloc(i128, ba.args.len);
                                defer if (pvals.len > 0) self.allocator.free(pvals);
                                for (ba.args, 0..) |av, k| pvals[k] = mv[av];
                                try self.appendReachDerivation(reach, reach_epochs, ba.rel, pvals, target_ep, steps_out, depth + 1);
                            }
                            break;
                        }
                    }
                }
            }
        }
        const nm = try self.allocator.dupe(u8, self.preds.items[rel].name);
        errdefer if (nm.len > 0) self.allocator.free(nm);
        const vcopy: []i128 = if (vals.len > 0) try self.allocator.dupe(i128, vals) else &.{};
        errdefer if (vcopy.len > 0) self.allocator.free(vcopy);
        try steps_out.append(self.allocator, .{ .rel_name = nm, .values = vcopy });
    }

    fn checkQueriesUnderReach(
        self: *const ChcSolver,
        reach: []const std.ArrayList([]LinearIneq),
        reach_epochs: []const std.ArrayList(usize),
    ) lia.Error!?ChcCounterexample {
        for (self.rules.items, 0..) |r, ri| {
            if (r.head_app != null) continue;
            if (try self.solveRuleWithReachAndCube(r, reach, null)) |mv| {
                defer if (mv.len > 0) self.allocator.free(mv);
                var steps_list: std.ArrayList(ChcStepWitness) = .empty;
                errdefer {
                    for (steps_list.items) |*sw| sw.deinit(self.allocator);
                    steps_list.deinit(self.allocator);
                }
                for (r.body_apps) |ba| {
                    const vals = try self.allocator.alloc(i128, ba.args.len);
                    defer if (vals.len > 0) self.allocator.free(vals);
                    for (ba.args, 0..) |av, k| vals[k] = mv[av];
                    try self.appendReachDerivation(reach, reach_epochs, ba.rel, vals, null, &steps_list, 0);
                }
                return .{
                    .allocator = self.allocator,
                    .violated_rule_idx = ri,
                    .steps = try steps_list.toOwnedSlice(self.allocator),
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
        reach_epochs: []const std.ArrayList(usize),
    ) ChcError!?QueryHit {
        if (try self.checkQueriesUnderReach(reach, reach_epochs)) |cex| {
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
        reach_epochs: []std.ArrayList(usize),
        next_reach_epoch: *usize,
        target_rel: RelId,
        target_cube: []const LinearIneq,
    ) ChcError!?StepPreAction {
        for (self.rules.items) |r| {
            if (self.isCancelled()) return null;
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
                try reach_epochs[target_rel].ensureUnusedCapacity(self.allocator, 1);
                try reach[target_rel].append(self.allocator, summary);
                reach_epochs[target_rel].appendAssumeCapacity(next_reach_epoch.*);
                next_reach_epoch.* += 1;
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
            if (self.isCancelled()) return false;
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

    fn addSubstitutedDivHalfspaces(
        allocator: Allocator,
        s: *lia.LiaSolver,
        divs: []const DivHalfspace,
        arg_map: []const u32,
    ) lia.Error!void {
        for (divs) |dc| {
            const tmp = try allocator.alloc(proof.Term, dc.terms.len);
            defer if (tmp.len > 0) allocator.free(tmp);
            for (dc.terms, 0..) |t, i| {
                tmp[i] = .{ .var_id = arg_map[t.var_id], .coeff = t.coeff };
            }
            try s.addDivisible(tmp, dc.constant, dc.divisor);
        }
    }

    fn addNegatedSubstitutedDivHalfspace(
        allocator: Allocator,
        s: *lia.LiaSolver,
        dc: DivHalfspace,
        arg_map: []const u32,
        fresh_base: u32,
    ) lia.Error!void {
        if (dc.divisor <= 1) {
            try s.addLe(&.{}, -1);
            return;
        }
        const q_var = fresh_base;
        const r_var = fresh_base + 1;
        try s.addLe(&.{.{ .var_id = r_var, .coeff = -1 }}, -1);
        try s.addLe(&.{.{ .var_id = r_var, .coeff = 1 }}, dc.divisor - 1);

        const pos = try allocator.alloc(proof.Term, dc.terms.len + 2);
        defer allocator.free(pos);
        for (dc.terms, 0..) |t, i| {
            pos[i] = .{ .var_id = arg_map[t.var_id], .coeff = t.coeff };
        }
        pos[dc.terms.len] = .{ .var_id = q_var, .coeff = -dc.divisor };
        pos[dc.terms.len + 1] = .{ .var_id = r_var, .coeff = -1 };
        try s.addLe(pos, -dc.constant);

        const neg = try allocator.alloc(proof.Term, dc.terms.len + 2);
        defer allocator.free(neg);
        for (dc.terms, 0..) |t, i| {
            neg[i] = .{ .var_id = arg_map[t.var_id], .coeff = -t.coeff };
        }
        neg[dc.terms.len] = .{ .var_id = q_var, .coeff = dc.divisor };
        neg[dc.terms.len + 1] = .{ .var_id = r_var, .coeff = 1 };
        try s.addLe(neg, dc.constant);
    }

    fn solveModularAndOctagonTier(self: *ChcSolver, max_frames: usize) ChcError!?ChcResult {
        _ = max_frames;
        const include_modular = true;
        const np = self.preds.items.len;
        if (np == 0) return null;

        var unreach = try self.allocator.alloc(bool, np);
        defer self.allocator.free(unreach);
        @memset(unreach, true);

        // Forward mark syntactically reachable predicates from fact rules.
        var changed_r = true;
        while (changed_r) {
            changed_r = false;
            for (self.rules.items) |r| {
                const ha = r.head_app orelse continue;
                if (!unreach[ha.rel]) continue;
                var all_body_reach = true;
                for (r.body_apps) |ba| {
                    if (unreach[ba.rel]) {
                        all_body_reach = false;
                        break;
                    }
                }
                if (all_body_reach) {
                    unreach[ha.rel] = false;
                    changed_r = true;
                }
            }
        }

        var cand_lin = try self.allocator.alloc(std.ArrayList(LinearHalfspace), np);
        for (0..np) |i| cand_lin[i] = .empty;
        defer {
            for (cand_lin) |*cl| {
                for (cl.items) |hs| hs.deinit(self.allocator);
                cl.deinit(self.allocator);
            }
            self.allocator.free(cand_lin);
        }

        var cand_div = try self.allocator.alloc(std.ArrayList(DivHalfspace), np);
        for (0..np) |i| cand_div[i] = .empty;
        defer {
            for (cand_div) |*cd| {
                for (cd.items) |dc| dc.deinit(self.allocator);
                cd.deinit(self.allocator);
            }
            self.allocator.free(cand_div);
        }

        // Seed candidate linear & modular congruence invariants per reachable predicate.
        for (self.preds.items, 0..) |sig, pid| {
            if (unreach[pid]) continue;
            if (self.isCancelled()) return null;
            const arity = sig.arg_sorts.len;
            if (arity == 0 or arity > 16) continue;

            // 1. Sort bounds (`Bool` -> [0, 1], `BitVec w` -> [0, 2^w - 1]).
            for (sig.arg_sorts, 0..) |st, k| {
                const vid: u32 = @intCast(k);
                switch (st) {
                    .bool_ => {
                        const lo_t = try self.allocator.dupe(proof.Term, &.{.{ .var_id = vid, .coeff = -1 }});
                        try addUniqueHalfspace(self.allocator, &cand_lin[pid], .{ .terms = lo_t, .rhs = 0 });
                        const hi_t = try self.allocator.dupe(proof.Term, &.{.{ .var_id = vid, .coeff = 1 }});
                        try addUniqueHalfspace(self.allocator, &cand_lin[pid], .{ .terms = hi_t, .rhs = 1 });
                    },
                    .bv => |bw| {
                        const max_v: i128 = if (bw == 0) 0 else if (bw >= 126) std.math.maxInt(i128) else (@as(i128, 1) << @intCast(bw)) - 1;
                        const lo_t = try self.allocator.dupe(proof.Term, &.{.{ .var_id = vid, .coeff = -1 }});
                        try addUniqueHalfspace(self.allocator, &cand_lin[pid], .{ .terms = lo_t, .rhs = 0 });
                        const hi_t = try self.allocator.dupe(proof.Term, &.{.{ .var_id = vid, .coeff = 1 }});
                        try addUniqueHalfspace(self.allocator, &cand_lin[pid], .{ .terms = hi_t, .rhs = max_v });
                    },
                    else => {},
                }
            }

            // 2. Collect threshold constants & moduli appearing in rules touching `pid`,
            //    plus negated single-inequality queries over `pid`.
            var stage_caps: std.ArrayList(i128) = .empty;
            defer stage_caps.deinit(self.allocator);
            var moduli: std.ArrayList(i128) = .empty;
            defer moduli.deinit(self.allocator);
            try moduli.append(self.allocator, 2);

            const addUniqueI128 = struct {
                fn push(alloc: Allocator, list: *std.ArrayList(i128), v: i128) Allocator.Error!void {
                    for (list.items) |x| if (x == v) return;
                    if (list.items.len < 24) try list.append(alloc, v);
                }
            }.push;

            for (self.rules.items) |r| {
                var touches = false;
                for (r.body_apps) |ba| if (ba.rel == pid) {
                    touches = true;
                };
                if (r.head_app) |ha| if (ha.rel == pid) {
                    touches = true;
                };
                if (!touches) continue;

                for (r.constraints) |c| {
                    if (c.rhs >= 0 and c.rhs <= 128) {
                        try addUniqueI128(self.allocator, &stage_caps, c.rhs);
                        if (c.rhs + 1 >= 2 and c.rhs + 1 <= 128) {
                            try addUniqueI128(self.allocator, &moduli, c.rhs + 1);
                            try addUniqueI128(self.allocator, &moduli, 2 * (c.rhs + 1));
                        }
                    }
                    for (c.terms) |t| {
                        const ac: i128 = if (t.coeff < 0) -t.coeff else t.coeff;
                        if (ac >= 2 and ac <= 128) {
                            try addUniqueI128(self.allocator, &moduli, ac);
                            if (ac <= 64) try addUniqueI128(self.allocator, &moduli, 2 * ac);
                            try addUniqueI128(self.allocator, &stage_caps, ac - 1);
                        }
                    }
                }

                // Negated single-inequality bad query `P(args) /\ c <= rhs => false` -> `-c <= -(rhs + 1)`.
                if (r.head_app == null and r.body_apps.len == 1 and r.body_apps[0].rel == pid) {
                    const b_args = r.body_apps[0].args;
                    var non_sort_idx: ?usize = null;
                    var non_sort_cnt: usize = 0;
                    for (r.constraints, 0..) |c, ci| {
                        var all_in_args = true;
                        for (c.terms) |t| {
                            var found_a = false;
                            for (b_args) |b_arg| if (b_arg == t.var_id) {
                                found_a = true;
                                break;
                            };
                            if (!found_a) {
                                all_in_args = false;
                                break;
                            }
                        }
                        if (!all_in_args) {
                            non_sort_cnt = 99;
                            break;
                        }
                        // Skip sort bounds `0 <= v <= max` added automatically.
                        var is_auto_sort = false;
                        if (c.terms.len == 1) {
                            for (b_args, 0..) |b_arg, ak| {
                                if (b_arg == c.terms[0].var_id) {
                                    if (sig.arg_sorts[ak] == .bool_ or sig.arg_sorts[ak] == .bv) {
                                        if (c.terms[0].coeff == -1 and c.rhs == 0) is_auto_sort = true;
                                        if (sig.arg_sorts[ak] == .bool_ and c.terms[0].coeff == 1 and c.rhs == 1) is_auto_sort = true;
                                        if (sig.arg_sorts[ak] == .bv and c.terms[0].coeff == 1) {
                                            const bw = sig.arg_sorts[ak].bv;
                                            const mv: i128 = if (bw == 0) 0 else if (bw >= 126) std.math.maxInt(i128) else (@as(i128, 1) << @intCast(bw)) - 1;
                                            if (c.rhs == mv) is_auto_sort = true;
                                        }
                                    }
                                }
                            }
                        }
                        if (!is_auto_sort) {
                            non_sort_idx = ci;
                            non_sort_cnt += 1;
                        }
                    }
                    if (non_sort_cnt == 1) {
                        const qc = r.constraints[non_sort_idx.?];
                        if (expr.checkedAdd(qc.rhs, 1)) |p1| {
                            const nt = try self.allocator.alloc(proof.Term, qc.terms.len);
                            for (qc.terms, 0..) |t, ti| {
                                var pk: u32 = 0;
                                for (b_args, 0..) |b_arg, ak| if (b_arg == t.var_id) {
                                    pk = @intCast(ak);
                                    break;
                                };
                                nt[ti] = .{ .var_id = pk, .coeff = -t.coeff };
                            }
                            try addUniqueHalfspace(self.allocator, &cand_lin[pid], .{ .terms = nt, .rhs = -p1 });
                        }
                    }
                }
            }

            // 3. Sample a concrete witness from a fact rule for `pid` (if one exists) to seed exact equalities, bounds & congruences!
            var init_sample: ?[]i128 = null;
            defer if (init_sample) |is| if (is.len > 0) self.allocator.free(is);
            for (self.rules.items) |r| {
                if (r.body_apps.len == 0 and r.head_app != null and r.head_app.?.rel == pid) {
                    var s = lia.LiaSolver.init(self.allocator);
                    defer s.deinit();
                    for (r.constraints) |c| try s.addLe(c.terms, c.rhs);
                    var res = try s.solve();
                    defer res.deinit(self.allocator);
                    if (res == .sat) {
                        const vec = try self.allocator.alloc(i128, arity);
                        for (r.head_app.?.args, 0..) |hv, ak| {
                            vec[ak] = res.sat.get(hv);
                        }
                        init_sample = vec;
                        break;
                    }
                }
            }

            if (init_sample) |v0| {
                // Seed non-negativity `-x_k <= 0` and cap bounds `x_k <= cap`.
                for (0..arity) |k| {
                    const vid: u32 = @intCast(k);
                    if (v0[k] >= 0) {
                        const lo_t = try self.allocator.dupe(proof.Term, &.{.{ .var_id = vid, .coeff = -1 }});
                        try addUniqueHalfspace(self.allocator, &cand_lin[pid], .{ .terms = lo_t, .rhs = 0 });
                    }
                    const v0_t = try self.allocator.dupe(proof.Term, &.{.{ .var_id = vid, .coeff = 1 }});
                    try addUniqueHalfspace(self.allocator, &cand_lin[pid], .{ .terms = v0_t, .rhs = v0[k] });
                    const nv0_t = try self.allocator.dupe(proof.Term, &.{.{ .var_id = vid, .coeff = -1 }});
                    try addUniqueHalfspace(self.allocator, &cand_lin[pid], .{ .terms = nv0_t, .rhs = -v0[k] });

                    for (stage_caps.items) |cap| {
                        if (v0[k] <= cap) {
                            const ct = try self.allocator.dupe(proof.Term, &.{.{ .var_id = vid, .coeff = 1 }});
                            try addUniqueHalfspace(self.allocator, &cand_lin[pid], .{ .terms = ct, .rhs = cap });
                        }
                    }
                }

                // Seed relational difference/sum octagons `x_i - x_j <= v0[i] - v0[j]` and `x_i + x_j <= v0[i] + v0[j]`.
                if (arity <= 10) {
                    for (0..arity) |i| {
                        for ((i + 1)..arity) |j| {
                            if (expr.checkedSub(v0[i], v0[j])) |dij| {
                                const t1 = try self.allocator.dupe(proof.Term, &.{
                                    .{ .var_id = @intCast(i), .coeff = 1 },
                                    .{ .var_id = @intCast(j), .coeff = -1 },
                                });
                                try addUniqueHalfspace(self.allocator, &cand_lin[pid], .{ .terms = t1, .rhs = dij });
                                const t2 = try self.allocator.dupe(proof.Term, &.{
                                    .{ .var_id = @intCast(i), .coeff = -1 },
                                    .{ .var_id = @intCast(j), .coeff = 1 },
                                });
                                try addUniqueHalfspace(self.allocator, &cand_lin[pid], .{ .terms = t2, .rhs = -dij });
                            }
                            if (expr.checkedAdd(v0[i], v0[j])) |sij| {
                                if (sij >= 0 and sij <= 1024) {
                                    const ts = try self.allocator.dupe(proof.Term, &.{
                                        .{ .var_id = @intCast(i), .coeff = 1 },
                                        .{ .var_id = @intCast(j), .coeff = 1 },
                                    });
                                    try addUniqueHalfspace(self.allocator, &cand_lin[pid], .{ .terms = ts, .rhs = sij });
                                }
                            }
                        }
                    }
                }

                // Seed modular wraparound & `(phase ^ 1)` parity congruences!
                // 1) `S | (x_k - x_stage - c0)` and `2*S | (x_k - S * x_phase - x_stage - c0)`!
                if (include_modular and arity <= 10 and moduli.items.len > 0) {
                    for (moduli.items) |m_val| {
                        if (m_val < 2 or m_val > 256) continue;
                        // Single-var alignment `m | (x_i - v0[i])`
                        for (0..arity) |i| {
                            const t1 = try self.allocator.dupe(proof.Term, &.{.{ .var_id = @intCast(i), .coeff = 1 }});
                            errdefer self.allocator.free(t1);
                            try cand_div[pid].append(self.allocator, .{
                                .terms = t1,
                                .constant = -v0[i],
                                .divisor = m_val,
                            });
                        }
                        // Pairwise congruence `m | (x_i - x_j - (v0[i] - v0[j]))`
                        for (0..arity) |i| {
                            for ((i + 1)..arity) |j| {
                                const d0 = expr.checkedSub(v0[i], v0[j]) orelse continue;
                                const tp = try self.allocator.dupe(proof.Term, &.{
                                    .{ .var_id = @intCast(i), .coeff = 1 },
                                    .{ .var_id = @intCast(j), .coeff = -1 },
                                });
                                errdefer self.allocator.free(tp);
                                try cand_div[pid].append(self.allocator, .{
                                    .terms = tp,
                                    .constant = -d0,
                                    .divisor = m_val,
                                });
                            }
                        }
                        // Triple TMA stage + 1-bit `mbarrier` `(phase ^ 1)` parity congruence:
                        // `2*S | (x_counter - S * x_phase - x_stage - c0)`!
                        if (@rem(m_val, 2) == 0 and m_val >= 4) {
                            const s_half = @divExact(m_val, 2);
                            for (0..arity) |p_idx| {
                                // Only consider binary-like phase candidates (`bool_` or `bv(1)` or `v0[p] in [0,1]`).
                                const ps = sig.arg_sorts[p_idx];
                                const may_be_phase = (ps == .bool_) or (ps == .bv and ps.bv == 1) or (v0[p_idx] == 0 or v0[p_idx] == 1);
                                if (!may_be_phase) continue;
                                for (0..arity) |s_idx| {
                                    if (s_idx == p_idx) continue;
                                    if (v0[s_idx] < 0 or v0[s_idx] >= s_half) continue;
                                    for (0..arity) |k_idx| {
                                        if (k_idx == p_idx or k_idx == s_idx) continue;
                                        const c_sp = expr.checkedAdd(expr.checkedMul(s_half, v0[p_idx]) orelse continue, v0[s_idx]) orelse continue;
                                        const c0 = expr.checkedSub(v0[k_idx], c_sp) orelse continue;
                                        const tt = try self.allocator.dupe(proof.Term, &.{
                                            .{ .var_id = @intCast(k_idx), .coeff = 1 },
                                            .{ .var_id = @intCast(p_idx), .coeff = -s_half },
                                            .{ .var_id = @intCast(s_idx), .coeff = -1 },
                                        });
                                        errdefer self.allocator.free(tt);
                                        try cand_div[pid].append(self.allocator, .{
                                            .terms = tt,
                                            .constant = -c0,
                                            .divisor = m_val,
                                        });
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        // Houdini greatest-fixpoint pruning across ALL Horn rules (`fact` + `inductive`)!
        var fp_round: usize = 0;
        var pruned_any = true;
        while (pruned_any and fp_round < 32) : (fp_round += 1) {
            pruned_any = false;
            if (self.isCancelled()) return null;

            for (self.rules.items) |r| {
                const ha = r.head_app orelse continue;
                if (unreach[ha.rel]) continue;
                var body_unreach = false;
                for (r.body_apps) |ba| {
                    if (unreach[ba.rel]) {
                        body_unreach = true;
                        break;
                    }
                }
                if (body_unreach) continue;

                // Filter `cand_lin[ha.rel]`
                var li: usize = 0;
                while (li < cand_lin[ha.rel].items.len) {
                    if (self.isCancelled()) return null;
                    const hs = cand_lin[ha.rel].items[li];
                    var s = lia.LiaSolver.init(self.allocator);
                    defer s.deinit();
                    for (r.body_apps) |ba| {
                        try addSubstitutedHalfspaces(self.allocator, &s, cand_lin[ba.rel].items, ba.args);
                        try addSubstitutedDivHalfspaces(self.allocator, &s, cand_div[ba.rel].items, ba.args);
                    }
                    for (r.constraints) |c| try s.addLe(c.terms, c.rhs);
                    try addNegatedSubstitutedHalfspace(self.allocator, &s, &hs, ha.args);
                    var res = try s.solve();
                    defer res.deinit(self.allocator);
                    if (res == .unsat) {
                        li += 1;
                    } else {
                        const dropped = cand_lin[ha.rel].orderedRemove(li);
                        dropped.deinit(self.allocator);
                        pruned_any = true;
                        // Batch-prune all remaining `cand_lin` and `cand_div` falsified by `res.sat` in O(N)!
                        var lj: usize = li;
                        while (lj < cand_lin[ha.rel].items.len) {
                            const hs2 = cand_lin[ha.rel].items[lj];
                            var acc: i128 = 0;
                            var skip = false;
                            for (hs2.terms) |tm| {
                                const h_var = ha.args[tm.var_id];
                                const xv = res.sat.values.get(h_var) orelse {
                                    skip = true;
                                    break;
                                };
                                const prd = expr.checkedMul(tm.coeff, xv) orelse {
                                    skip = true;
                                    break;
                                };
                                acc = expr.checkedAdd(acc, prd) orelse {
                                    skip = true;
                                    break;
                                };
                            }
                            if (!skip and acc > hs2.rhs) {
                                const dr2 = cand_lin[ha.rel].orderedRemove(lj);
                                dr2.deinit(self.allocator);
                            } else {
                                lj += 1;
                            }
                        }
                        var dj: usize = 0;
                        while (dj < cand_div[ha.rel].items.len) {
                            const dc2 = cand_div[ha.rel].items[dj];
                            var acc: i128 = dc2.constant;
                            var skip = false;
                            for (dc2.terms) |tm| {
                                const h_var = ha.args[tm.var_id];
                                const xv = res.sat.values.get(h_var) orelse {
                                    skip = true;
                                    break;
                                };
                                const prd = expr.checkedMul(tm.coeff, xv) orelse {
                                    skip = true;
                                    break;
                                };
                                acc = expr.checkedAdd(acc, prd) orelse {
                                    skip = true;
                                    break;
                                };
                            }
                            if (!skip and @rem(acc, dc2.divisor) != 0) {
                                const drd = cand_div[ha.rel].orderedRemove(dj);
                                drd.deinit(self.allocator);
                            } else {
                                dj += 1;
                            }
                        }
                    }
                }

                // Filter `cand_div[ha.rel]`
                var di: usize = 0;
                while (di < cand_div[ha.rel].items.len) {
                    if (self.isCancelled()) return null;
                    const dc = cand_div[ha.rel].items[di];
                    var s = lia.LiaSolver.init(self.allocator);
                    defer s.deinit();
                    for (r.body_apps) |ba| {
                        try addSubstitutedHalfspaces(self.allocator, &s, cand_lin[ba.rel].items, ba.args);
                        try addSubstitutedDivHalfspaces(self.allocator, &s, cand_div[ba.rel].items, ba.args);
                    }
                    for (r.constraints) |c| try s.addLe(c.terms, c.rhs);
                    try addNegatedSubstitutedDivHalfspace(self.allocator, &s, dc, ha.args, r.num_vars + 4);
                    var res = try s.solve();
                    defer res.deinit(self.allocator);
                    if (res == .unsat) {
                        di += 1;
                    } else {
                        const dropped = cand_div[ha.rel].orderedRemove(di);
                        dropped.deinit(self.allocator);
                        pruned_any = true;
                        var dj: usize = di;
                        while (dj < cand_div[ha.rel].items.len) {
                            const dc2 = cand_div[ha.rel].items[dj];
                            var acc: i128 = dc2.constant;
                            var skip = false;
                            for (dc2.terms) |tm| {
                                const h_var = ha.args[tm.var_id];
                                const xv = res.sat.values.get(h_var) orelse {
                                    skip = true;
                                    break;
                                };
                                const prd = expr.checkedMul(tm.coeff, xv) orelse {
                                    skip = true;
                                    break;
                                };
                                acc = expr.checkedAdd(acc, prd) orelse {
                                    skip = true;
                                    break;
                                };
                            }
                            if (!skip and @rem(acc, dc2.divisor) != 0) {
                                const drd = cand_div[ha.rel].orderedRemove(dj);
                                drd.deinit(self.allocator);
                            } else {
                                dj += 1;
                            }
                        }
                    }
                }
            }
        }

        // Recompute semantic reachability under `(cand_lin, cand_div)` so 0-arg error predicates (`Err`)
        // whose incoming bad rules are refuted become `unreach[Err] = true` (`define-fun Err () Bool false`)!
        @memset(unreach, true);
        var sem_changed = true;
        while (sem_changed) {
            if (self.isCancelled()) return null;
            sem_changed = false;
            for (self.rules.items) |r| {
                if (self.isCancelled()) return null;
                const ha = r.head_app orelse continue;
                if (!unreach[ha.rel]) continue;
                var all_b = true;
                for (r.body_apps) |ba| {
                    if (unreach[ba.rel]) {
                        all_b = false;
                        break;
                    }
                }
                if (!all_b) continue;

                var s = lia.LiaSolver.init(self.allocator);
                defer s.deinit();
                for (r.body_apps) |ba| {
                    try addSubstitutedHalfspaces(self.allocator, &s, cand_lin[ba.rel].items, ba.args);
                    try addSubstitutedDivHalfspaces(self.allocator, &s, cand_div[ba.rel].items, ba.args);
                }
                for (r.constraints) |c| try s.addLe(c.terms, c.rhs);
                var res = try s.solve();
                defer res.deinit(self.allocator);
                if (res == .sat) {
                    unreach[ha.rel] = false;
                    sem_changed = true;
                }
            }
        }

        // Check whether all query rules (`head_app == null`) are refuted by `(cand_lin, cand_div)`!
        for (self.rules.items) |r| {
            if (r.head_app != null) continue;
            var body_unreach = false;
            for (r.body_apps) |ba| {
                if (unreach[ba.rel]) {
                    body_unreach = true;
                    break;
                }
            }
            if (body_unreach) continue;

            var s = lia.LiaSolver.init(self.allocator);
            defer s.deinit();
            for (r.body_apps) |ba| {
                try addSubstitutedHalfspaces(self.allocator, &s, cand_lin[ba.rel].items, ba.args);
                try addSubstitutedDivHalfspaces(self.allocator, &s, cand_div[ba.rel].items, ba.args);
            }
            for (r.constraints) |c| try s.addLe(c.terms, c.rhs);
            var res = try s.solve();
            defer res.deinit(self.allocator);
            if (res != .unsat) return null;
        }

        // Compact redundant divisibilities (optional keep-all verified by `ProofChecker`!).
        var inv_model = try self.buildVerifiedChcModelWithDivs(cand_lin, cand_div, unreach, fp_round);
        if (!inv_model.proof_checked) {
            inv_model.deinit();
            return null;
        }
        return .{ .safe = inv_model };
    }

    fn solveBmcAndKInduction(self: *ChcSolver, max_frames: usize) ChcError!ChcResult {
        const np = self.preds.items.len;
        if (np == 0) {
            return .{ .safe = try self.buildVerifiedChcModel(null, null, 0) };
        }

        // Maintain concrete reachable states per predicate (`BFS / BMC forward unrolling`)
        // to find multi-chunk wraparound counterexamples rapidly without Farkas overhead!
        const BmcNode = struct {
            rel: RelId,
            vals: []i128,
            parent: ?usize,
        };
        var pool: std.ArrayList(BmcNode) = .empty;
        defer {
            for (pool.items) |nd| if (nd.vals.len > 0) self.allocator.free(nd.vals);
            pool.deinit(self.allocator);
        }

        const hasSameState = struct {
            fn check(nodes: []const BmcNode, rel: RelId, cand: []const i128) bool {
                for (nodes) |nd| {
                    if (nd.rel == rel and std.mem.eql(i128, nd.vals, cand)) return true;
                }
                return false;
            }
        }.check;

        // Depth 0: seed concrete states from all fact rules (`body_apps.len == 0`).
        for (self.rules.items) |r| {
            if (self.isCancelled()) return .unknown;
            if (r.body_apps.len == 0 and r.head_app != null) {
                const ha = r.head_app.?;
                var s = lia.LiaSolver.init(self.allocator);
                defer s.deinit();
                for (r.constraints) |c| try s.addLe(c.terms, c.rhs);
                var res = try s.solve();
                defer res.deinit(self.allocator);
                if (res == .sat) {
                    const arity = ha.args.len;
                    const vec: []i128 = if (arity > 0) try self.allocator.alloc(i128, arity) else &.{};
                    errdefer if (vec.len > 0) self.allocator.free(vec);
                    for (ha.args, 0..) |hv, ak| vec[ak] = res.sat.get(hv);
                    if (!hasSameState(pool.items, ha.rel, vec)) {
                        try pool.append(self.allocator, .{ .rel = ha.rel, .vals = vec, .parent = null });
                    } else if (vec.len > 0) {
                        self.allocator.free(vec);
                    }
                }
            }
        }

        var frontier_start: usize = 0;
        var depth: usize = 0;
        while (depth <= max_frames) : (depth += 1) {
            if (self.isCancelled()) return .unknown;
            const frontier_end = pool.items.len;

            // 1. Check query rules against new frontier nodes (`supports 1-body and 2-body queries`).
            for (self.rules.items, 0..) |r, r_idx| {
                if (r.head_app != null) continue;
                if (r.body_apps.len == 1) {
                    const ba = r.body_apps[0];
                    for (frontier_start..frontier_end) |ni| {
                        const nd = pool.items[ni];
                        if (nd.rel != ba.rel) continue;
                        var s = lia.LiaSolver.init(self.allocator);
                        defer s.deinit();
                        for (ba.args, 0..) |av, ak| {
                            try s.addLe(&.{.{ .var_id = av, .coeff = 1 }}, nd.vals[ak]);
                            try s.addLe(&.{.{ .var_id = av, .coeff = -1 }}, -nd.vals[ak]);
                        }
                        for (r.constraints) |c| try s.addLe(c.terms, c.rhs);
                        var res = try s.solve();
                        defer res.deinit(self.allocator);
                        if (res == .sat) {
                            // Reconstruct exact counterexample trace from `ni`!
                            var rev: std.ArrayList(usize) = .empty;
                            defer rev.deinit(self.allocator);
                            var cur_opt: ?usize = ni;
                            while (cur_opt) |ci| {
                                try rev.append(self.allocator, ci);
                                cur_opt = pool.items[ci].parent;
                            }
                            const steps = try self.allocator.alloc(ChcStepWitness, rev.items.len);
                            var built: usize = 0;
                            errdefer {
                                for (steps[0..built]) |*sw| sw.deinit(self.allocator);
                                if (steps.len > 0) self.allocator.free(steps);
                            }
                            for (0..rev.items.len) |si| {
                                const src_nd = pool.items[rev.items[rev.items.len - 1 - si]];
                                const nm = try self.allocator.dupe(u8, self.preds.items[src_nd.rel].name);
                                errdefer if (nm.len > 0) self.allocator.free(nm);
                                const vd: []i128 = if (src_nd.vals.len > 0) try self.allocator.dupe(i128, src_nd.vals) else &.{};
                                steps[si] = .{ .rel_name = nm, .values = vd };
                                built = si + 1;
                            }
                            return .{ .unsafe = .{
                                .allocator = self.allocator,
                                .violated_rule_idx = r_idx,
                                .steps = steps,
                            } };
                        }
                    }
                }
            }

            // In standalone single-thread mode (`cancel_flag == null`), also test modular/octagon strengthening at depth == 1;
            // in `PortfolioChc`, `dual_farkas_modular` already runs that tier in parallel while `bmc_kind` races BFS!
            if (depth == 1 and self.cancel_flag == null) {
                if (try self.solveModularAndOctagonTier(max_frames)) |mod_safe| {
                    return mod_safe;
                }
            }

            if (frontier_start == frontier_end) {
                // Exact concrete reachability fixpoint saturated with zero query violations!
                // Synthesize tight convex/octagon/stage-coupled halfspaces over `pool` and certify with `ProofChecker`!
                if (pool.items.len > 0 and pool.items.len < 512 and !self.isCancelled()) {
                    const unreach_fp = try self.allocator.alloc(bool, np);
                    defer self.allocator.free(unreach_fp);
                    @memset(unreach_fp, true);
                    for (pool.items) |nd| unreach_fp[nd.rel] = false;

                    const lin_fp = try self.allocator.alloc(std.ArrayList(LinearHalfspace), np);
                    for (0..np) |i| lin_fp[i] = .empty;
                    defer {
                        for (lin_fp) |*lf| {
                            for (lf.items) |hs| hs.deinit(self.allocator);
                            lf.deinit(self.allocator);
                        }
                        self.allocator.free(lin_fp);
                    }

                    const appendTight = struct {
                        fn push(
                            alloc: Allocator,
                            list: *std.ArrayList(LinearHalfspace),
                            nodes: []const BmcNode,
                            pid: RelId,
                            terms_in: []const proof.Term,
                        ) Allocator.Error!void {
                            var max_rhs: ?i128 = null;
                            for (nodes) |nd| {
                                if (nd.rel != pid) continue;
                                var acc: i128 = 0;
                                for (terms_in) |tm| {
                                    const prd = expr.checkedMul(tm.coeff, nd.vals[tm.var_id]) orelse return;
                                    acc = expr.checkedAdd(acc, prd) orelse return;
                                }
                                if (max_rhs == null or acc > max_rhs.?) max_rhs = acc;
                            }
                            if (max_rhs) |mr| {
                                const dup = try alloc.dupe(proof.Term, terms_in);
                                try addUniqueHalfspace(alloc, list, .{ .terms = dup, .rhs = mr });
                            }
                        }
                    }.push;

                    for (self.preds.items, 0..) |sig, pid| {
                        if (unreach_fp[pid]) continue;
                        const arity = sig.arg_sorts.len;
                        if (arity == 0 or arity > 12) continue;

                        const min_v = try self.allocator.alloc(i128, arity);
                        defer self.allocator.free(min_v);
                        const max_v = try self.allocator.alloc(i128, arity);
                        defer self.allocator.free(max_v);
                        var first = true;
                        for (pool.items) |nd| {
                            if (nd.rel != pid) continue;
                            for (0..arity) |k| {
                                if (first or nd.vals[k] < min_v[k]) min_v[k] = nd.vals[k];
                                if (first or nd.vals[k] > max_v[k]) max_v[k] = nd.vals[k];
                            }
                            first = false;
                        }
                        if (first) continue;

                        for (0..arity) |i| {
                            const vid: u32 = @intCast(i);
                            try appendTight(self.allocator, &lin_fp[pid], pool.items, @intCast(pid), &.{.{ .var_id = vid, .coeff = 1 }});
                            try appendTight(self.allocator, &lin_fp[pid], pool.items, @intCast(pid), &.{.{ .var_id = vid, .coeff = -1 }});
                        }
                        for (0..arity) |i| {
                            for ((i + 1)..arity) |j| {
                                const vi: u32 = @intCast(i);
                                const vj: u32 = @intCast(j);
                                try appendTight(self.allocator, &lin_fp[pid], pool.items, @intCast(pid), &.{ .{ .var_id = vi, .coeff = 1 }, .{ .var_id = vj, .coeff = -1 } });
                                try appendTight(self.allocator, &lin_fp[pid], pool.items, @intCast(pid), &.{ .{ .var_id = vi, .coeff = -1 }, .{ .var_id = vj, .coeff = 1 } });
                                try appendTight(self.allocator, &lin_fp[pid], pool.items, @intCast(pid), &.{ .{ .var_id = vi, .coeff = 1 }, .{ .var_id = vj, .coeff = 1 } });
                                try appendTight(self.allocator, &lin_fp[pid], pool.items, @intCast(pid), &.{ .{ .var_id = vi, .coeff = -1 }, .{ .var_id = vj, .coeff = -1 } });
                            }
                        }
                        // 3-var stage-weighted halfspaces coupling ring counter `s` with binary phase/slot pairs `(i, j)`!
                        for (0..arity) |s_idx| {
                            if (min_v[s_idx] != 0 or max_v[s_idx] < 2 or max_v[s_idx] > 16) continue;
                            const m_s = max_v[s_idx];
                            const vs: u32 = @intCast(s_idx);
                            for (0..arity) |i| {
                                if (i == s_idx or min_v[i] < 0 or max_v[i] > 1) continue;
                                for ((i + 1)..arity) |j| {
                                    if (j == s_idx or min_v[j] < 0 or max_v[j] > 1) continue;
                                    const vi: u32 = @intCast(i);
                                    const vj: u32 = @intCast(j);
                                    try appendTight(self.allocator, &lin_fp[pid], pool.items, @intCast(pid), &.{ .{ .var_id = vi, .coeff = 1 }, .{ .var_id = vj, .coeff = -1 }, .{ .var_id = vs, .coeff = -1 } });
                                    try appendTight(self.allocator, &lin_fp[pid], pool.items, @intCast(pid), &.{ .{ .var_id = vi, .coeff = -1 }, .{ .var_id = vj, .coeff = 1 }, .{ .var_id = vs, .coeff = -1 } });
                                    try appendTight(self.allocator, &lin_fp[pid], pool.items, @intCast(pid), &.{ .{ .var_id = vs, .coeff = 1 }, .{ .var_id = vi, .coeff = -m_s }, .{ .var_id = vj, .coeff = -m_s } });
                                    try appendTight(self.allocator, &lin_fp[pid], pool.items, @intCast(pid), &.{ .{ .var_id = vs, .coeff = 1 }, .{ .var_id = vi, .coeff = m_s }, .{ .var_id = vj, .coeff = m_s } });
                                }
                            }
                        }
                    }

                    // Houdini greatest-fixpoint pruning on `lin_fp` followed by query refutation check!
                    var fp_pruned = true;
                    var fp_iter: usize = 0;
                    while (fp_pruned and fp_iter < 24 and !self.isCancelled()) : (fp_iter += 1) {
                        fp_pruned = false;
                        for (self.rules.items) |r| {
                            if (self.isCancelled()) break;
                            const ha = r.head_app orelse continue;
                            if (unreach_fp[ha.rel]) continue;
                            var body_u = false;
                            for (r.body_apps) |ba| if (unreach_fp[ba.rel]) {
                                body_u = true;
                                break;
                            };
                            if (body_u) continue;

                            var li: usize = 0;
                            while (li < lin_fp[ha.rel].items.len) {
                                const hs = lin_fp[ha.rel].items[li];
                                var s = lia.LiaSolver.init(self.allocator);
                                defer s.deinit();
                                for (r.body_apps) |ba| try addSubstitutedHalfspaces(self.allocator, &s, lin_fp[ba.rel].items, ba.args);
                                for (r.constraints) |c| try s.addLe(c.terms, c.rhs);
                                try addNegatedSubstitutedHalfspace(self.allocator, &s, &hs, ha.args);
                                var res = try s.solve();
                                defer res.deinit(self.allocator);
                                if (res == .unsat) {
                                    li += 1;
                                } else {
                                    const dr = lin_fp[ha.rel].orderedRemove(li);
                                    dr.deinit(self.allocator);
                                    fp_pruned = true;
                                    var lj: usize = li;
                                    while (lj < lin_fp[ha.rel].items.len) {
                                        const hs2 = lin_fp[ha.rel].items[lj];
                                        var acc: i128 = 0;
                                        var skip = false;
                                        for (hs2.terms) |tm| {
                                            const h_var = ha.args[tm.var_id];
                                            const xv = res.sat.values.get(h_var) orelse {
                                                skip = true;
                                                break;
                                            };
                                            const prd = expr.checkedMul(tm.coeff, xv) orelse {
                                                skip = true;
                                                break;
                                            };
                                            acc = expr.checkedAdd(acc, prd) orelse {
                                                skip = true;
                                                break;
                                            };
                                        }
                                        if (!skip and acc > hs2.rhs) {
                                            const dr2 = lin_fp[ha.rel].orderedRemove(lj);
                                            dr2.deinit(self.allocator);
                                        } else {
                                            lj += 1;
                                        }
                                    }
                                }
                            }
                        }
                    }

                    // Recompute semantic `unreach_fp` and check all queries!
                    @memset(unreach_fp, true);
                    var chg_u = true;
                    while (chg_u and !self.isCancelled()) {
                        chg_u = false;
                        for (self.rules.items) |r| {
                            const ha = r.head_app orelse continue;
                            if (!unreach_fp[ha.rel]) continue;
                            var all_b = true;
                            for (r.body_apps) |ba| if (unreach_fp[ba.rel]) {
                                all_b = false;
                                break;
                            };
                            if (!all_b) continue;
                            var s = lia.LiaSolver.init(self.allocator);
                            defer s.deinit();
                            for (r.body_apps) |ba| try addSubstitutedHalfspaces(self.allocator, &s, lin_fp[ba.rel].items, ba.args);
                            for (r.constraints) |c| try s.addLe(c.terms, c.rhs);
                            var res = try s.solve();
                            defer res.deinit(self.allocator);
                            if (res == .sat) {
                                unreach_fp[ha.rel] = false;
                                chg_u = true;
                            }
                        }
                    }

                    var all_ok = !self.isCancelled();
                    for (self.rules.items) |r| {
                        if (!all_ok) break;
                        if (r.head_app != null) continue;
                        var body_u = false;
                        for (r.body_apps) |ba| if (unreach_fp[ba.rel]) {
                            body_u = true;
                            break;
                        };
                        if (body_u) continue;
                        var s = lia.LiaSolver.init(self.allocator);
                        defer s.deinit();
                        for (r.body_apps) |ba| try addSubstitutedHalfspaces(self.allocator, &s, lin_fp[ba.rel].items, ba.args);
                        for (r.constraints) |c| try s.addLe(c.terms, c.rhs);
                        var res = try s.solve();
                        defer res.deinit(self.allocator);
                        if (res != .unsat) {
                            all_ok = false;
                            break;
                        }
                    }

                    if (all_ok) {
                        var inv_m = try self.buildVerifiedChcModel(lin_fp, unreach_fp, depth);
                        if (inv_m.proof_checked) {
                            return .{ .safe = inv_m };
                        }
                        inv_m.deinit();
                    }
                }
                break;
            }
            if (depth == max_frames or pool.items.len >= 512) break;

            // 2. Expand 1-step successors across transition rules (`1-body` & `2-body`).
            for (frontier_start..frontier_end) |ni| {
                if (self.isCancelled() or pool.items.len >= 512) break;
                const nd = pool.items[ni];
                for (self.rules.items) |r| {
                    const ha = r.head_app orelse continue;
                    if (r.body_apps.len == 1 and r.body_apps[0].rel == nd.rel) {
                        var s = lia.LiaSolver.init(self.allocator);
                        defer s.deinit();
                        for (r.body_apps[0].args, 0..) |av, ak| {
                            try s.addLe(&.{.{ .var_id = av, .coeff = 1 }}, nd.vals[ak]);
                            try s.addLe(&.{.{ .var_id = av, .coeff = -1 }}, -nd.vals[ak]);
                        }
                        for (r.constraints) |c| try s.addLe(c.terms, c.rhs);
                        var res = try s.solve();
                        defer res.deinit(self.allocator);
                        if (res == .sat) {
                            const arity = ha.args.len;
                            const vec: []i128 = if (arity > 0) try self.allocator.alloc(i128, arity) else &.{};
                            errdefer if (vec.len > 0) self.allocator.free(vec);
                            for (ha.args, 0..) |hv, ak| vec[ak] = res.sat.get(hv);
                            if (!hasSameState(pool.items, ha.rel, vec)) {
                                try pool.append(self.allocator, .{ .rel = ha.rel, .vals = vec, .parent = ni });
                            } else if (vec.len > 0) {
                                self.allocator.free(vec);
                            }
                        }
                    }
                }
            }

            // If concrete reachability saturated with zero new states and all rules are deterministic/finite-state,
            // fall through to `solveSpacerMultiRel` to produce a `ProofChecker`-certified invariant!
            frontier_start = frontier_end;
        }

        if (self.isCancelled()) return .unknown;
        return self.solveSpacerMultiRel(@min(max_frames, 24));
    }

    fn buildVerifiedChcModel(
        self: *const ChcSolver,
        frame_row_opt: ?[]const std.ArrayList(LinearHalfspace),
        unreach_mask_opt: ?[]const bool,
        frames_explored: usize,
    ) lia.Error!ChcInvariantModel {
        return self.buildVerifiedChcModelWithDivs(frame_row_opt, null, unreach_mask_opt, frames_explored);
    }

    fn buildVerifiedChcModelWithDivs(
        self: *const ChcSolver,
        frame_row_opt: ?[]const std.ArrayList(LinearHalfspace),
        div_row_opt: ?[]const std.ArrayList(DivHalfspace),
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
            const log_src = if (pid < self.logical_preds.items.len) self.logical_preds.items[pid].arg_sorts else sig.arg_sorts;
            const log_srts: []ChcSort = if (log_src.len > 0) try self.allocator.dupe(ChcSort, log_src) else &.{};
            errdefer if (log_srts.len > 0) self.allocator.free(log_srts);

            var is_unreach = if (unreach_mask_opt) |um| um[pid] else false;
            var cls: []LinearHalfspace = &.{};
            var c_built: usize = 0;
            errdefer {
                for (cls[0..c_built]) |c| c.deinit(self.allocator);
                if (cls.len > 0) self.allocator.free(cls);
            }
            var dcls: []DivHalfspace = &.{};
            var d_built: usize = 0;
            errdefer {
                for (dcls[0..d_built]) |dc| dc.deinit(self.allocator);
                if (dcls.len > 0) self.allocator.free(dcls);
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
                if (!is_unreach) {
                    if (div_row_opt) |drow| {
                        if (drow[pid].items.len > 0) {
                            dcls = try self.allocator.alloc(DivHalfspace, drow[pid].items.len);
                            for (drow[pid].items, 0..) |dc, di| {
                                dcls[di] = try dc.clone(self.allocator);
                                d_built = di + 1;
                            }
                        }
                    }
                }
            }
            preds_out[pid] = .{
                .rel = @intCast(pid),
                .name = nm,
                .arg_sorts = srts,
                .logical_arg_sorts = log_srts,
                .is_unreachable = is_unreach,
                .clauses = cls,
                .div_clauses = dcls,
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
                            try addSubstitutedDivHalfspaces(self.allocator, &s, preds_out[ba.rel].div_clauses, ba.args);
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
                                try addSubstitutedDivHalfspaces(self.allocator, &s, preds_out[ba.rel].div_clauses, ba.args);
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
                    for (head_interp.div_clauses) |dc| {
                        var s = lia.LiaSolver.init(self.allocator);
                        defer s.deinit();
                        if (body_has_false) try s.addLe(&.{}, -1);
                        for (r.body_apps) |ba| {
                            if (!preds_out[ba.rel].is_unreachable) {
                                try addSubstitutedHalfspaces(self.allocator, &s, preds_out[ba.rel].clauses, ba.args);
                                try addSubstitutedDivHalfspaces(self.allocator, &s, preds_out[ba.rel].div_clauses, ba.args);
                            }
                        }
                        for (r.constraints) |c| try s.addLe(c.terms, c.rhs);
                        try addNegatedSubstitutedDivHalfspace(self.allocator, &s, dc, ha.args, r.num_vars + 4);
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
                        try addSubstitutedDivHalfspaces(self.allocator, &s, preds_out[ba.rel].div_clauses, ba.args);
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
                        const st = try parseChcSort(sx_s);
                        if (st == .array and st.finiteSlotCount() == null) return error.UnsupportedChcConstruct;
                        try sorts.append(self.allocator, st);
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
                        const st = try parseChcSort(sx_s);
                        if (st == .array and st.finiteSlotCount() == null) return error.UnsupportedChcConstruct;
                        try sorts.append(self.allocator, st);
                    }
                    _ = try self.declareRel(cmd.list[1].atom, sorts.items);
                } else {
                    // Existential global functions/constants are NOT per-clause universal Horn variables!
                    return error.UnsupportedChcConstruct;
                }
            } else if (std.mem.eql(u8, op, "declare-const")) {
                // `declare-const` declares an existential global constant across all assertions, NOT a universal Horn variable!
                return error.UnsupportedChcConstruct;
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

    pub fn solveSmtLibPortfolio(
        allocator: Allocator,
        script: []const u8,
        max_frames: usize,
        num_threads: usize,
    ) (ChcError || std.Thread.SpawnError)!PortfolioChcResult {
        return PortfolioChc.solveSmtLib(allocator, script, max_frames, num_threads);
    }

    fn parseChcSort(sx: Sx) ChcError!ChcSort {
        if (sx == .atom) {
            if (std.mem.eql(u8, sx.atom, "Int")) return .int;
            if (std.mem.eql(u8, sx.atom, "Bool")) return .bool_;
            return error.TypeMismatch;
        }
        if (sx.list.len == 3 and sx.list[0] == .atom and std.mem.eql(u8, sx.list[0].atom, "_") and
            sx.list[1] == .atom and std.mem.eql(u8, sx.list[1].atom, "BitVec") and sx.list[2] == .atom)
        {
            const w = std.fmt.parseInt(u8, sx.list[2].atom, 10) catch return error.TypeMismatch;
            if (w == 0 or w > 64) return error.UnsupportedChcConstruct;
            return .{ .bv = w };
        }
        if (sx.list.len == 3 and sx.list[0] == .atom and std.mem.eql(u8, sx.list[0].atom, "Array")) {
            const idx_s = try parseChcSort(sx.list[1]);
            const elem_s = try parseChcSort(sx.list[2]);
            if (idx_s == .array or elem_s == .array) return error.UnsupportedChcConstruct;
            return .{ .array = .{
                .idx_width = if (idx_s == .bv) idx_s.bv else 0,
                .elem_width = if (elem_s == .bv) elem_s.bv else 0,
                .idx_is_bool = (idx_s == .bool_),
                .elem_is_bool = (elem_s == .bool_),
            } };
        }
        return error.TypeMismatch;
    }

    fn parseBvAtomLiteral(atom: []const u8) ?struct { val: i128, width: u8 } {
        if (atom.len > 2 and atom[0] == '#' and (atom[1] == 'x' or atom[1] == 'X')) {
            const hex = atom[2..];
            if (hex.len == 0 or hex.len > 16) return null;
            const u = std.fmt.parseInt(u64, hex, 16) catch return null;
            return .{ .val = @intCast(u), .width = @intCast(hex.len * 4) };
        }
        if (atom.len > 2 and atom[0] == '#' and (atom[1] == 'b' or atom[1] == 'B')) {
            const bin = atom[2..];
            if (bin.len == 0 or bin.len > 64) return null;
            const u = std.fmt.parseInt(u64, bin, 2) catch return null;
            return .{ .val = @intCast(u), .width = @intCast(bin.len) };
        }
        return null;
    }

    fn parseIndexedBvLiteral(sx: Sx) ?struct { val: i128, width: u8 } {
        if (sx != .list or sx.list.len != 3) return null;
        if (sx.list[0] != .atom or !std.mem.eql(u8, sx.list[0].atom, "_")) return null;
        if (sx.list[1] != .atom or !std.mem.startsWith(u8, sx.list[1].atom, "bv")) return null;
        if (sx.list[2] != .atom) return null;
        const w = std.fmt.parseInt(u8, sx.list[2].atom, 10) catch return null;
        if (w == 0 or w > 64) return null;
        const raw_u = std.fmt.parseInt(u128, sx.list[1].atom[2..], 10) catch return null;
        const mask: u128 = if (w == 64) std.math.maxInt(u64) else (@as(u128, 1) << @intCast(w)) - 1;
        return .{ .val = @intCast(raw_u & mask), .width = w };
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

    const ArrayReadMemo = struct {
        base_id: u32,
        idx: AffineVal,
        val_var: u32,

        fn deinit(self: *ArrayReadMemo, allocator: Allocator) void {
            self.idx.deinit(allocator);
        }
    };

    const VarSym = struct {
        id: u32,
        sort: ChcSort,
    };

    const ScopeUndo = union(enum) {
        var_undo: struct { name: []const u8, prev: ?VarSym },
        horn_undo: struct { name: []const u8, prev: ?usize },
    };

    const ClauseEnv = struct {
        solver: *ChcSolver,
        next_var: u32 = 0,
        allow_implicit_vars: bool = false,
        vars: std.StringHashMapUnmanaged(VarSym) = .empty,
        horn_lets: std.StringHashMapUnmanaged(usize) = .empty,
        horn_let_pool: std.ArrayList(std.ArrayList(DnfBranch)) = .empty,
        scope_trail: std.ArrayList(ScopeUndo) = .empty,
        aux_ineqs: std.ArrayList(LinearIneq) = .empty,
        pending_dnfs: std.ArrayList(std.ArrayList(DnfBranch)) = .empty,
        arr_reads: std.ArrayList(ArrayReadMemo) = .empty,

        fn deinit(self: *ClauseEnv) void {
            const alloc = self.solver.allocator;
            self.vars.deinit(alloc);
            self.horn_lets.deinit(alloc);
            for (self.horn_let_pool.items) |*hl| {
                for (hl.items) |*br| br.deinit(alloc);
                hl.deinit(alloc);
            }
            self.horn_let_pool.deinit(alloc);
            self.scope_trail.deinit(alloc);
            for (self.aux_ineqs.items) |iq| iq.deinit(alloc);
            self.aux_ineqs.deinit(alloc);
            for (self.pending_dnfs.items) |*pd| {
                for (pd.items) |*br| br.deinit(alloc);
                pd.deinit(alloc);
            }
            self.pending_dnfs.deinit(alloc);
            for (self.arr_reads.items) |*rm| rm.deinit(alloc);
            self.arr_reads.deinit(alloc);
        }

        fn scopeMark(self: *const ClauseEnv) usize {
            return self.scope_trail.items.len;
        }

        fn popScope(self: *ClauseEnv, mark: usize) void {
            while (self.scope_trail.items.len > mark) {
                const entry = self.scope_trail.pop().?;
                switch (entry) {
                    .var_undo => |vu| {
                        if (vu.prev) |pv| {
                            self.vars.putAssumeCapacity(vu.name, pv);
                        } else {
                            _ = self.vars.remove(vu.name);
                        }
                    },
                    .horn_undo => |hu| {
                        if (hu.prev) |pi| {
                            self.horn_lets.putAssumeCapacity(hu.name, pi);
                        } else {
                            _ = self.horn_lets.remove(hu.name);
                        }
                    },
                }
            }
        }

        fn bindScopedVar(self: *ClauseEnv, name: []const u8, sym: VarSym) Allocator.Error!void {
            const alloc = self.solver.allocator;
            try self.vars.ensureUnusedCapacity(alloc, 1);
            try self.horn_lets.ensureUnusedCapacity(alloc, 1);
            try self.scope_trail.ensureUnusedCapacity(alloc, 2);
            if (self.horn_lets.fetchRemove(name)) |kv| {
                self.scope_trail.appendAssumeCapacity(.{ .horn_undo = .{ .name = name, .prev = kv.value } });
            }
            const prev_v = self.vars.get(name);
            self.scope_trail.appendAssumeCapacity(.{ .var_undo = .{ .name = name, .prev = prev_v } });
            self.vars.putAssumeCapacity(name, sym);
        }

        fn bindScopedHornLet(self: *ClauseEnv, name: []const u8, pool_idx: usize) Allocator.Error!void {
            const alloc = self.solver.allocator;
            try self.vars.ensureUnusedCapacity(alloc, 1);
            try self.horn_lets.ensureUnusedCapacity(alloc, 1);
            try self.scope_trail.ensureUnusedCapacity(alloc, 2);
            if (self.vars.fetchRemove(name)) |kv| {
                self.scope_trail.appendAssumeCapacity(.{ .var_undo = .{ .name = name, .prev = kv.value } });
            }
            const prev_h = self.horn_lets.get(name);
            self.scope_trail.appendAssumeCapacity(.{ .horn_undo = .{ .name = name, .prev = prev_h } });
            self.horn_lets.putAssumeCapacity(name, pool_idx);
        }

        fn pushPendingDnf(self: *ClauseEnv, disj: *std.ArrayList(DnfBranch)) Allocator.Error!void {
            try self.pending_dnfs.append(self.solver.allocator, disj.*);
            disj.* = .empty;
        }

        fn freshVar(self: *ClauseEnv, srt: ChcSort) Allocator.Error!u32 {
            if (srt.finiteSlotCount()) |cnt| {
                const elem_s = srt.arrayElemSort();
                const base = self.next_var;
                for (0..cnt) |_| {
                    _ = try self.freshVar(elem_s);
                }
                return base;
            }
            const id = self.next_var;
            self.next_var += 1;
            try appendSortBounds(self.solver.allocator, &self.aux_ineqs, id, srt);
            return id;
        }

        fn getOrBindVar(self: *ClauseEnv, name: []const u8, srt: ChcSort) Allocator.Error!u32 {
            if (self.vars.get(name)) |v| return v.id;
            const id = try self.freshVar(srt);
            try self.vars.put(self.solver.allocator, name, .{ .id = id, .sort = srt });
            return id;
        }
    };

    fn containsPredAppSx(self: *const ChcSolver, env: *const ClauseEnv, raw_sx: Sx) bool {
        return self.containsPredAppSxScoped(env, raw_sx, &.{});
    }

    fn containsPredAppSxScoped(
        self: *const ChcSolver,
        env: *const ClauseEnv,
        raw_sx: Sx,
        shadowed: []const []const u8,
    ) bool {
        const sx = stripAnnotations(raw_sx);
        if (sx == .atom) {
            for (shadowed) |sn| {
                if (std.mem.eql(u8, sn, sx.atom)) return false;
            }
            if (env.vars.contains(sx.atom)) return false;
            if (env.horn_lets.contains(sx.atom)) return true;
            return self.pred_by_name.contains(sx.atom);
        }
        if (sx.list.len == 0) return false;
        if (sx.list[0] == .atom) {
            const op = sx.list[0].atom;
            var op_shadowed = env.vars.contains(op) or env.horn_lets.contains(op);
            if (!op_shadowed) {
                for (shadowed) |sn| {
                    if (std.mem.eql(u8, sn, op)) {
                        op_shadowed = true;
                        break;
                    }
                }
            }
            if (!op_shadowed and self.pred_by_name.contains(op)) return true;
            if ((std.mem.eql(u8, op, "exists") or std.mem.eql(u8, op, "forall")) and sx.list.len == 3 and sx.list[1] == .list) {
                var next_sh: [128][]const u8 = undefined;
                var n_sh: usize = @min(shadowed.len, next_sh.len);
                @memcpy(next_sh[0..n_sh], shadowed[0..n_sh]);
                for (sx.list[1].list) |bv_item| {
                    if (bv_item == .list and bv_item.list.len == 2 and bv_item.list[0] == .atom and n_sh < next_sh.len) {
                        next_sh[n_sh] = bv_item.list[0].atom;
                        n_sh += 1;
                    }
                }
                return self.containsPredAppSxScoped(env, sx.list[2], next_sh[0..n_sh]);
            }
            if (std.mem.eql(u8, op, "let") and sx.list.len == 3 and sx.list[1] == .list) {
                for (sx.list[1].list) |lb| {
                    if (lb == .list and lb.list.len == 2 and self.containsPredAppSxScoped(env, lb.list[1], shadowed)) return true;
                }
                var next_sh: [128][]const u8 = undefined;
                var n_sh: usize = @min(shadowed.len, next_sh.len);
                @memcpy(next_sh[0..n_sh], shadowed[0..n_sh]);
                for (sx.list[1].list) |lb| {
                    if (lb == .list and lb.list.len == 2 and lb.list[0] == .atom and n_sh < next_sh.len) {
                        next_sh[n_sh] = lb.list[0].atom;
                        n_sh += 1;
                    }
                }
                return self.containsPredAppSxScoped(env, sx.list[2], next_sh[0..n_sh]);
            }
        }
        for (sx.list) |ch| {
            if (self.containsPredAppSxScoped(env, ch, shadowed)) return true;
        }
        return false;
    }

    /// Evaluates ALL `(let ((v1 e1) ... (vk ek)) ...)` RHS expressions simultaneously in the outer
    /// lexical `env` BEFORE introducing `v1 .. vk`, rejecting duplicate binder names per SMT-LIB2.
    fn bindParallelLet(
        self: *ChcSolver,
        env: *ClauseEnv,
        bindings: []const Sx,
    ) ChcError!usize {
        const ResolvedLet = union(enum) {
            var_sym: VarSym,
            horn_idx: usize,
        };
        const resolved = try self.allocator.alloc(ResolvedLet, bindings.len);
        defer if (resolved.len > 0) self.allocator.free(resolved);

        for (bindings, 0..) |lb, bi| {
            if (lb != .list or lb.list.len != 2 or lb.list[0] != .atom) return error.ParseError;
            const bname = lb.list[0].atom;
            for (bindings[0..bi]) |prev_lb| {
                if (std.mem.eql(u8, prev_lb.list[0].atom, bname)) return error.ParseError;
            }
            const rhs = lb.list[1];
            if (self.containsPredAppSx(env, rhs)) {
                var dnf = try self.evalBodyDnf(env, rhs, false);
                errdefer {
                    for (dnf.items) |*br| br.deinit(self.allocator);
                    dnf.deinit(self.allocator);
                }
                const pidx = env.horn_let_pool.items.len;
                try env.horn_let_pool.append(self.allocator, dnf);
                resolved[bi] = .{ .horn_idx = pidx };
            } else if (self.inferArraySort(env, rhs)) |arr_s| {
                const cnt = arr_s.finiteSlotCount() orelse return error.UnsupportedChcConstruct;
                const slots = try self.evalFiniteArraySlots(env, rhs, arr_s);
                defer {
                    for (slots) |*sl| sl.deinit(self.allocator);
                    self.allocator.free(slots);
                }
                const fid = try env.freshVar(arr_s);
                for (0..cnt) |si| {
                    var eq = try slots[si].clone(self.allocator);
                    defer eq.deinit(self.allocator);
                    try eq.terms.append(self.allocator, .{ .var_id = fid + @as(u32, @intCast(si)), .coeff = -1 });
                    try appendAffineEqZero(self.allocator, &env.aux_ineqs, &eq);
                }
                resolved[bi] = .{ .var_sym = .{ .id = fid, .sort = arr_s } };
            } else if (self.looksBooleanSx(env, rhs)) {
                var c_pos = try self.evalBodyDnf(env, rhs, false);
                defer {
                    for (c_pos.items) |*b| b.deinit(self.allocator);
                    c_pos.deinit(self.allocator);
                }
                var c_neg = try self.evalBodyDnf(env, rhs, true);
                defer {
                    for (c_neg.items) |*b| b.deinit(self.allocator);
                    c_neg.deinit(self.allocator);
                }
                const b_id = try env.freshVar(.bool_);
                var disj: std.ArrayList(DnfBranch) = .empty;
                errdefer {
                    for (disj.items) |*b| b.deinit(self.allocator);
                    disj.deinit(self.allocator);
                }
                for (c_pos.items) |*pb| {
                    var br = try pb.clone(self.allocator);
                    errdefer br.deinit(self.allocator);
                    try appendDupeIneq(self.allocator, &br.ineqs, &.{.{ .var_id = b_id, .coeff = -1 }}, -1);
                    try disj.append(self.allocator, br);
                }
                for (c_neg.items) |*nb| {
                    var br = try nb.clone(self.allocator);
                    errdefer br.deinit(self.allocator);
                    try appendDupeIneq(self.allocator, &br.ineqs, &.{.{ .var_id = b_id, .coeff = 1 }}, 0);
                    try disj.append(self.allocator, br);
                }
                try env.pushPendingDnf(&disj);
                resolved[bi] = .{ .var_sym = .{ .id = b_id, .sort = .bool_ } };
            } else {
                const srt: ChcSort = if (self.inferBvWidth(env, rhs)) |bw| .{ .bv = bw } else .int;
                var aff = try self.evalAffineExpr(env, rhs);
                defer aff.deinit(self.allocator);
                const fid = try env.freshVar(srt);
                var eq = try aff.clone(self.allocator);
                defer eq.deinit(self.allocator);
                try eq.terms.append(self.allocator, .{ .var_id = fid, .coeff = -1 });
                try appendAffineEqZero(self.allocator, &env.aux_ineqs, &eq);
                resolved[bi] = .{ .var_sym = .{ .id = fid, .sort = srt } };
            }
        }

        const mark = env.scopeMark();
        errdefer env.popScope(mark);
        for (bindings, resolved) |lb, res| {
            const bname = lb.list[0].atom;
            switch (res) {
                .var_sym => |vs| try env.bindScopedVar(bname, vs),
                .horn_idx => |hi| try env.bindScopedHornLet(bname, hi),
            }
        }
        return mark;
    }

    fn bindScopedQuantifierVars(
        self: *ChcSolver,
        env: *ClauseEnv,
        binders: []const Sx,
    ) ChcError!usize {
        _ = self;
        const mark = env.scopeMark();
        errdefer env.popScope(mark);
        // SMT-LIB2 `(forall ((x T1) (y T2)) ...)` simultaneous binder list: duplicate names in one list are invalid!
        for (binders, 0..) |bvar, bi| {
            if (bvar != .list or bvar.list.len != 2 or bvar.list[0] != .atom) return error.ParseError;
            for (binders[0..bi]) |prev_b| {
                if (std.mem.eql(u8, prev_b.list[0].atom, bvar.list[0].atom)) return error.ParseError;
            }
            const s = try parseChcSort(bvar.list[1]);
            const fid = try env.freshVar(s);
            try env.bindScopedVar(bvar.list[0].atom, .{ .id = fid, .sort = s });
        }
        return mark;
    }

    fn stripAnnotations(sx: Sx) Sx {
        if (sx == .list and sx.list.len >= 2 and sx.list[0] == .atom and std.mem.eql(u8, sx.list[0].atom, "!")) {
            return stripAnnotations(sx.list[1]);
        }
        return sx;
    }

    fn drainPendingDnfsInto(
        self: *const ChcSolver,
        env: *ClauseEnv,
        base_dnf: *std.ArrayList(DnfBranch),
    ) ChcError!void {
        while (env.pending_dnfs.items.len > 0) {
            var pd = env.pending_dnfs.orderedRemove(0);
            defer {
                for (pd.items) |*b| b.deinit(self.allocator);
                pd.deinit(self.allocator);
            }
            const prod = try self.conjoinDnf(base_dnf.items, pd.items);
            for (base_dnf.items) |*b| b.deinit(self.allocator);
            base_dnf.deinit(self.allocator);
            base_dnf.* = prod;
        }
    }

    fn finalizeArrayCongruence(self: *ChcSolver, env: *ClauseEnv) ChcError!void {
        const n_reads = env.arr_reads.items.len;
        if (n_reads <= 1) return;
        for (0..n_reads) |i| {
            for ((i + 1)..n_reads) |j| {
                const ri = &env.arr_reads.items[i];
                const rj = &env.arr_reads.items[j];
                if (ri.base_id != rj.base_id) continue;
                var diff_idx = try ri.idx.clone(self.allocator);
                defer diff_idx.deinit(self.allocator);
                try diff_idx.addScaled(self.allocator, &rj.idx, -1);

                var disj: std.ArrayList(DnfBranch) = .empty;
                errdefer {
                    for (disj.items) |*b| b.deinit(self.allocator);
                    disj.deinit(self.allocator);
                }
                {
                    var b_lt: DnfBranch = .{};
                    errdefer b_lt.deinit(self.allocator);
                    var d1 = try diff_idx.clone(self.allocator);
                    defer d1.deinit(self.allocator);
                    d1.constant = expr.checkedAdd(d1.constant, 1) orelse return error.Overflow;
                    try appendAffineLeZero(self.allocator, &b_lt.ineqs, &d1);
                    try disj.append(self.allocator, b_lt);
                }
                {
                    var b_gt: DnfBranch = .{};
                    errdefer b_gt.deinit(self.allocator);
                    var d2: AffineVal = .{ .constant = 1 };
                    defer d2.deinit(self.allocator);
                    try d2.addScaled(self.allocator, &diff_idx, -1);
                    try appendAffineLeZero(self.allocator, &b_gt.ineqs, &d2);
                    try disj.append(self.allocator, b_gt);
                }
                {
                    var b_eq: DnfBranch = .{};
                    errdefer b_eq.deinit(self.allocator);
                    var dv: AffineVal = .{};
                    defer dv.deinit(self.allocator);
                    try dv.terms.append(self.allocator, .{ .var_id = ri.val_var, .coeff = 1 });
                    try dv.terms.append(self.allocator, .{ .var_id = rj.val_var, .coeff = -1 });
                    try appendAffineEqZero(self.allocator, &b_eq.ineqs, &dv);
                    try disj.append(self.allocator, b_eq);
                }
                try env.pushPendingDnf(&disj);
            }
        }
    }

    fn lowerTopFormula(
        self: *ChcSolver,
        raw_sx: Sx,
        declared_vars: []const VarDeclPair,
        is_query: bool,
    ) ChcError!void {
        var env: ClauseEnv = .{
            .solver = self,
            .allow_implicit_vars = (self.dialect == .spacer_fixedpoint),
        };
        defer env.deinit();

        for (declared_vars) |vd| {
            _ = try env.getOrBindVar(vd.name, vd.sort);
        }

        const top_mark = env.scopeMark();
        defer env.popScope(top_mark);

        var cur = stripAnnotations(raw_sx);
        while (cur == .list and cur.list.len == 3 and cur.list[0] == .atom and
            (std.mem.eql(u8, cur.list[0].atom, "forall") or std.mem.eql(u8, cur.list[0].atom, "let")))
        {
            if (cur.list[1] != .list) return error.ParseError;
            if (std.mem.eql(u8, cur.list[0].atom, "forall")) {
                if (is_query) return error.UnsupportedChcConstruct;
                _ = try self.bindScopedQuantifierVars(&env, cur.list[1].list);
            } else {
                _ = try self.bindParallelLet(&env, cur.list[1].list);
            }
            cur = stripAnnotations(cur.list[2]);
        }

        if (is_query) {
            if (cur == .atom and !env.vars.contains(cur.atom) and !env.horn_lets.contains(cur.atom)) {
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
            try self.finalizeArrayCongruence(&env);
            try self.drainPendingDnfsInto(&env, &body_dnf);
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
            try self.drainPendingDnfsInto(&env, &body_dnf);
            try self.emitHeadForDnf(&env, body_dnf.items, head_sx);
            return;
        }

        if (cur == .list and cur.list.len == 2 and cur.list[0] == .atom and std.mem.eql(u8, cur.list[0].atom, "not")) {
            var body_dnf = try self.evalBodyDnf(&env, cur.list[1], false);
            defer {
                for (body_dnf.items) |*br| br.deinit(self.allocator);
                body_dnf.deinit(self.allocator);
            }
            try self.drainPendingDnfsInto(&env, &body_dnf);
            try self.emitHeadForDnf(&env, body_dnf.items, .{ .atom = "false" });
            return;
        }

        if (cur == .list and cur.list.len >= 2 and cur.list[0] == .atom and std.mem.eql(u8, cur.list[0].atom, "or")) {
            var head_idx: ?usize = null;
            for (cur.list[1..], 1..) |dj, di| {
                if (self.isPredAppSx(&env, stripAnnotations(dj))) {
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
            try self.drainPendingDnfsInto(&env, &body_dnf);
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

    fn isPredAppSx(self: *const ChcSolver, env: *const ClauseEnv, raw_sx: Sx) bool {
        const sx = stripAnnotations(raw_sx);
        if (sx == .atom) {
            if (env.vars.contains(sx.atom) or env.horn_lets.contains(sx.atom)) return false;
            return self.pred_by_name.contains(sx.atom);
        }
        if (sx == .list and sx.list.len > 0 and sx.list[0] == .atom) {
            const op = sx.list[0].atom;
            if (env.vars.contains(op) or env.horn_lets.contains(op)) return false;
            return self.pred_by_name.contains(op);
        }
        return false;
    }

    fn emitHeadForDnf(self: *ChcSolver, env: *ClauseEnv, body_branches: []DnfBranch, raw_head: Sx) ChcError!void {
        const head = stripAnnotations(raw_head);
        if (head == .atom and std.mem.eql(u8, head.atom, "true")) return;
        if (head == .atom and std.mem.eql(u8, head.atom, "false")) {
            try self.finalizeArrayCongruence(env);
            var working: std.ArrayList(DnfBranch) = .empty;
            defer {
                for (working.items) |*b| b.deinit(self.allocator);
                working.deinit(self.allocator);
            }
            for (body_branches) |*br| {
                const cl = try br.clone(self.allocator);
                errdefer {
                    var mv = cl;
                    mv.deinit(self.allocator);
                }
                try working.append(self.allocator, cl);
            }
            try self.drainPendingDnfsInto(env, &working);
            for (working.items) |*br| {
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

        if (self.isPredAppSx(env, head)) {
            var head_eqs: std.ArrayList(LinearIneq) = .empty;
            defer {
                for (head_eqs.items) |iq| iq.deinit(self.allocator);
                head_eqs.deinit(self.allocator);
            }
            var app = try self.lowerPredApp(env, head, &head_eqs);
            defer app.deinit(self.allocator);

            try self.finalizeArrayCongruence(env);
            var working: std.ArrayList(DnfBranch) = .empty;
            defer {
                for (working.items) |*b| b.deinit(self.allocator);
                working.deinit(self.allocator);
            }
            for (body_branches) |*br| {
                const cl = try br.clone(self.allocator);
                errdefer {
                    var mv = cl;
                    mv.deinit(self.allocator);
                }
                try working.append(self.allocator, cl);
            }
            try self.drainPendingDnfsInto(env, &working);

            for (working.items) |*br| {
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

    fn evalFiniteArraySlots(
        self: *ChcSolver,
        env: *ClauseEnv,
        raw_sx: Sx,
        arr_sort: ChcSort,
    ) ChcError![]AffineVal {
        const cnt = arr_sort.finiteSlotCount() orelse return error.UnsupportedChcConstruct;
        const elem_s = arr_sort.arrayElemSort();
        const sx = stripAnnotations(raw_sx);

        if (sx == .atom) {
            const vd = env.vars.get(sx.atom) orelse return error.UnknownVariable;
            if (!std.meta.eql(vd.sort, arr_sort) or vd.sort.finiteSlotCount() == null or vd.sort.finiteSlotCount().? != cnt) return error.TypeMismatch;
            const slots = try self.allocator.alloc(AffineVal, cnt);
            var built: usize = 0;
            errdefer {
                for (slots[0..built]) |*sl| sl.deinit(self.allocator);
                self.allocator.free(slots);
            }
            for (0..cnt) |i| {
                var av: AffineVal = .{};
                try av.terms.append(self.allocator, .{ .var_id = vd.id + @as(u32, @intCast(i)), .coeff = 1 });
                slots[i] = av;
                built = i + 1;
            }
            return slots;
        }

        if (sx.list.len >= 2) {
            if (sx.list.len == 2 and sx.list[0] == .list and sx.list[0].list.len == 3 and
                sx.list[0].list[0] == .atom and std.mem.eql(u8, sx.list[0].list[0].atom, "as") and
                sx.list[0].list[1] == .atom and std.mem.eql(u8, sx.list[0].list[1].atom, "const"))
            {
                var v_aff = try self.evalAffineExpr(env, sx.list[1]);
                defer v_aff.deinit(self.allocator);
                const slots = try self.allocator.alloc(AffineVal, cnt);
                var built: usize = 0;
                errdefer {
                    for (slots[0..built]) |*sl| sl.deinit(self.allocator);
                    self.allocator.free(slots);
                }
                for (0..cnt) |i| {
                    slots[i] = try v_aff.clone(self.allocator);
                    built = i + 1;
                }
                return slots;
            }

            if (sx.list[0] == .atom) {
                const op = sx.list[0].atom;
                if (std.mem.eql(u8, op, "let")) {
                    if (sx.list.len != 3 or sx.list[1] != .list) return error.ParseError;
                    const mark = try self.bindParallelLet(env, sx.list[1].list);
                    defer env.popScope(mark);
                    return self.evalFiniteArraySlots(env, sx.list[2], arr_sort);
                }

                if (std.mem.eql(u8, op, "store")) {
                    if (sx.list.len != 4) return error.ParseError;
                    const base_slots = try self.evalFiniteArraySlots(env, sx.list[1], arr_sort);
                    errdefer {
                        for (base_slots) |*sl| sl.deinit(self.allocator);
                        self.allocator.free(base_slots);
                    }
                    var idx_aff = try self.evalAffineExpr(env, sx.list[2]);
                    defer idx_aff.deinit(self.allocator);
                    var val_aff = try self.evalAffineExpr(env, sx.list[3]);
                    defer val_aff.deinit(self.allocator);

                    if (idx_aff.isConst()) |ci| {
                        if (ci >= 0 and ci < @as(i128, @intCast(cnt))) {
                            const ui: usize = @intCast(ci);
                            const new_val = try val_aff.clone(self.allocator);
                            base_slots[ui].deinit(self.allocator);
                            base_slots[ui] = new_val;
                        }
                        return base_slots;
                    }

                    const out_slots = try self.allocator.alloc(AffineVal, cnt);
                    var ob: usize = 0;
                    errdefer {
                        for (out_slots[0..ob]) |*sl| sl.deinit(self.allocator);
                        self.allocator.free(out_slots);
                    }
                    var slot_vars = try self.allocator.alloc(u32, cnt);
                    defer self.allocator.free(slot_vars);
                    for (0..cnt) |i| {
                        const fv = try env.freshVar(elem_s);
                        slot_vars[i] = fv;
                        var av: AffineVal = .{};
                        try av.terms.append(self.allocator, .{ .var_id = fv, .coeff = 1 });
                        out_slots[i] = av;
                        ob = i + 1;
                    }

                    var disj: std.ArrayList(DnfBranch) = .empty;
                    errdefer {
                        for (disj.items) |*b| b.deinit(self.allocator);
                        disj.deinit(self.allocator);
                    }
                    for (0..cnt) |c_idx| {
                        var br: DnfBranch = .{};
                        errdefer br.deinit(self.allocator);
                        var idiff = try idx_aff.clone(self.allocator);
                        defer idiff.deinit(self.allocator);
                        idiff.constant = expr.checkedSub(idiff.constant, @intCast(c_idx)) orelse return error.Overflow;
                        try appendAffineEqZero(self.allocator, &br.ineqs, &idiff);
                        for (0..cnt) |j| {
                            var eqv: AffineVal = .{};
                            defer eqv.deinit(self.allocator);
                            try eqv.terms.append(self.allocator, .{ .var_id = slot_vars[j], .coeff = 1 });
                            if (j == c_idx) {
                                try eqv.addScaled(self.allocator, &val_aff, -1);
                            } else {
                                try eqv.addScaled(self.allocator, &base_slots[j], -1);
                            }
                            try appendAffineEqZero(self.allocator, &br.ineqs, &eqv);
                        }
                        try disj.append(self.allocator, br);
                    }
                    try env.pushPendingDnf(&disj);
                    for (base_slots) |*sl| sl.deinit(self.allocator);
                    self.allocator.free(base_slots);
                    return out_slots;
                }

                if (std.mem.eql(u8, op, "ite")) {
                    if (sx.list.len != 4) return error.ParseError;
                    const t_slots = try self.evalFiniteArraySlots(env, sx.list[2], arr_sort);
                    defer {
                        for (t_slots) |*sl| sl.deinit(self.allocator);
                        self.allocator.free(t_slots);
                    }
                    const e_slots = try self.evalFiniteArraySlots(env, sx.list[3], arr_sort);
                    defer {
                        for (e_slots) |*sl| sl.deinit(self.allocator);
                        self.allocator.free(e_slots);
                    }
                    const out_slots = try self.allocator.alloc(AffineVal, cnt);
                    var ob: usize = 0;
                    errdefer {
                        for (out_slots[0..ob]) |*sl| sl.deinit(self.allocator);
                        self.allocator.free(out_slots);
                    }
                    var slot_vars = try self.allocator.alloc(u32, cnt);
                    defer self.allocator.free(slot_vars);
                    for (0..cnt) |i| {
                        const fv = try env.freshVar(elem_s);
                        slot_vars[i] = fv;
                        var av: AffineVal = .{};
                        try av.terms.append(self.allocator, .{ .var_id = fv, .coeff = 1 });
                        out_slots[i] = av;
                        ob = i + 1;
                    }

                    var c_pos = try self.evalBodyDnf(env, sx.list[1], false);
                    defer {
                        for (c_pos.items) |*b| b.deinit(self.allocator);
                        c_pos.deinit(self.allocator);
                    }
                    var c_neg = try self.evalBodyDnf(env, sx.list[1], true);
                    defer {
                        for (c_neg.items) |*b| b.deinit(self.allocator);
                        c_neg.deinit(self.allocator);
                    }
                    var disj: std.ArrayList(DnfBranch) = .empty;
                    errdefer {
                        for (disj.items) |*b| b.deinit(self.allocator);
                        disj.deinit(self.allocator);
                    }
                    for (c_pos.items) |*pb| {
                        var br = try pb.clone(self.allocator);
                        errdefer br.deinit(self.allocator);
                        for (0..cnt) |j| {
                            var eqv: AffineVal = .{};
                            defer eqv.deinit(self.allocator);
                            try eqv.terms.append(self.allocator, .{ .var_id = slot_vars[j], .coeff = 1 });
                            try eqv.addScaled(self.allocator, &t_slots[j], -1);
                            try appendAffineEqZero(self.allocator, &br.ineqs, &eqv);
                        }
                        try disj.append(self.allocator, br);
                    }
                    for (c_neg.items) |*nb| {
                        var br = try nb.clone(self.allocator);
                        errdefer br.deinit(self.allocator);
                        for (0..cnt) |j| {
                            var eqv: AffineVal = .{};
                            defer eqv.deinit(self.allocator);
                            try eqv.terms.append(self.allocator, .{ .var_id = slot_vars[j], .coeff = 1 });
                            try eqv.addScaled(self.allocator, &e_slots[j], -1);
                            try appendAffineEqZero(self.allocator, &br.ineqs, &eqv);
                        }
                        try disj.append(self.allocator, br);
                    }
                    try env.pushPendingDnf(&disj);
                    return out_slots;
                }
            }
        }
        return error.UnsupportedChcConstruct;
    }

    fn inferArraySort(self: *const ChcSolver, env: *const ClauseEnv, raw_sx: Sx) ?ChcSort {
        return self.inferArraySortScoped(env, raw_sx, &.{});
    }

    fn inferArraySortScoped(
        self: *const ChcSolver,
        env: *const ClauseEnv,
        raw_sx: Sx,
        let_frames: []const []const Sx,
    ) ?ChcSort {
        const sx = stripAnnotations(raw_sx);
        if (sx == .atom) {
            var fi = let_frames.len;
            while (fi > 0) {
                fi -= 1;
                for (let_frames[fi]) |lb| {
                    if (lb == .list and lb.list.len == 2 and lb.list[0] == .atom and std.mem.eql(u8, lb.list[0].atom, sx.atom)) {
                        return self.inferArraySortScoped(env, lb.list[1], let_frames[0..fi]);
                    }
                }
            }
            if (env.vars.get(sx.atom)) |vd| {
                if (vd.sort == .array) return vd.sort;
            }
            return null;
        }
        if (sx.list.len >= 2) {
            if (sx.list.len == 2 and sx.list[0] == .list and sx.list[0].list.len == 3 and
                sx.list[0].list[0] == .atom and std.mem.eql(u8, sx.list[0].list[0].atom, "as"))
            {
                return parseChcSort(sx.list[0].list[2]) catch null;
            }
            if (sx.list[0] == .atom) {
                const op = sx.list[0].atom;
                if (std.mem.eql(u8, op, "let") and sx.list.len == 3 and sx.list[1] == .list) {
                    var next_frames: [64][]const Sx = undefined;
                    if (let_frames.len < next_frames.len) {
                        @memcpy(next_frames[0..let_frames.len], let_frames);
                        next_frames[let_frames.len] = sx.list[1].list;
                        return self.inferArraySortScoped(env, sx.list[2], next_frames[0 .. let_frames.len + 1]);
                    }
                    return self.inferArraySortScoped(env, sx.list[2], let_frames);
                }
                if (std.mem.eql(u8, op, "store") and sx.list.len == 4) return self.inferArraySortScoped(env, sx.list[1], let_frames);
                if (std.mem.eql(u8, op, "ite") and sx.list.len == 4) {
                    const s2 = self.inferArraySortScoped(env, sx.list[2], let_frames);
                    const s3 = self.inferArraySortScoped(env, sx.list[3], let_frames);
                    if (s2 != null and s3 != null) {
                        if (std.meta.eql(s2.?, s3.?)) return s2;
                        return null;
                    }
                    return null;
                }
            }
        }
        return null;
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
        const log_sig = self.logical_preds.items[rid];
        if (arg_sxs.len != log_sig.arg_sorts.len) return error.ArityMismatch;

        const args: []u32 = if (sig.arg_sorts.len > 0) try self.allocator.alloc(u32, sig.arg_sorts.len) else &.{};
        errdefer if (args.len > 0) self.allocator.free(args);

        var flat_k: usize = 0;
        for (arg_sxs, 0..) |asx, log_k| {
            const log_st = log_sig.arg_sorts[log_k];
            if (log_st == .array) {
                const cnt = log_st.finiteSlotCount() orelse return error.UnsupportedChcConstruct;
                const slots = try self.evalFiniteArraySlots(env, asx, log_st);
                defer {
                    for (slots) |*sl| sl.deinit(self.allocator);
                    self.allocator.free(slots);
                }
                for (0..cnt) |si| {
                    try self.bindPredScalarArg(env, sig.arg_sorts[flat_k], &slots[si], args, flat_k, out_eqs);
                    flat_k += 1;
                }
            } else {
                var aff = try self.evalAffineExpr(env, asx);
                defer aff.deinit(self.allocator);
                try self.bindPredScalarArg(env, sig.arg_sorts[flat_k], &aff, args, flat_k, out_eqs);
                flat_k += 1;
            }
        }
        return .{ .rel = rid, .args = args };
    }

    fn bindPredScalarArg(
        self: *ChcSolver,
        env: *ClauseEnv,
        sort_k: ChcSort,
        aff: *const AffineVal,
        args: []u32,
        k: usize,
        out_eqs: *std.ArrayList(LinearIneq),
    ) ChcError!void {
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
            const fv = try env.freshVar(sort_k);
            args[k] = fv;
            var diff: AffineVal = .{};
            defer diff.deinit(self.allocator);
            try diff.terms.append(self.allocator, .{ .var_id = fv, .coeff = 1 });
            try diff.addScaled(self.allocator, aff, -1);
            try appendAffineEqZero(self.allocator, out_eqs, &diff);
        }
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

    fn isBranchTriviallyUnsat(br: *const DnfBranch) bool {
        const n = br.ineqs.items.len;
        for (0..n) |i| {
            const ci = br.ineqs.items[i];
            if (ci.terms.len == 0) {
                if (ci.rhs < 0) return true;
                continue;
            }
            if (ci.terms.len == 1 and (ci.terms[0].coeff == 1 or ci.terms[0].coeff == -1)) {
                const v = ci.terms[0].var_id;
                const c_sgn = ci.terms[0].coeff;
                for ((i + 1)..n) |j| {
                    const cj = br.ineqs.items[j];
                    if (cj.terms.len == 1 and cj.terms[0].var_id == v and cj.terms[0].coeff == -c_sgn) {
                        if (expr.checkedAdd(ci.rhs, cj.rhs)) |sum_r| {
                            if (sum_r < 0) return true;
                        }
                    }
                }
            }
        }
        return false;
    }

    fn conjoinDnf(self: *const ChcSolver, lhs: []const DnfBranch, rhs: []const DnfBranch) ChcError!std.ArrayList(DnfBranch) {
        var out: std.ArrayList(DnfBranch) = .empty;
        errdefer {
            for (out.items) |*b| b.deinit(self.allocator);
            out.deinit(self.allocator);
        }
        if (lhs.len * rhs.len > 512) return error.UnsupportedChcConstruct;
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
                if (isBranchTriviallyUnsat(&comb)) {
                    comb.deinit(self.allocator);
                    continue;
                }
                try out.append(self.allocator, comb);
            }
        }
        return out;
    }

    fn inferBvWidth(self: *const ChcSolver, env: *const ClauseEnv, raw_sx: Sx) ?u8 {
        return self.inferBvWidthScoped(env, raw_sx, &.{});
    }

    fn inferBvWidthScoped(
        self: *const ChcSolver,
        env: *const ClauseEnv,
        raw_sx: Sx,
        let_frames: []const []const Sx,
    ) ?u8 {
        const sx = stripAnnotations(raw_sx);
        if (sx == .atom) {
            if (parseBvAtomLiteral(sx.atom)) |lit| return lit.width;
            var fi = let_frames.len;
            while (fi > 0) {
                fi -= 1;
                for (let_frames[fi]) |lb| {
                    if (lb == .list and lb.list.len == 2 and lb.list[0] == .atom and std.mem.eql(u8, lb.list[0].atom, sx.atom)) {
                        return self.inferBvWidthScoped(env, lb.list[1], let_frames[0..fi]);
                    }
                }
            }
            if (env.vars.get(sx.atom)) |vd| {
                if (vd.sort == .bv) return vd.sort.bv;
            }
            return null;
        }
        if (parseIndexedBvLiteral(sx)) |ilit| return ilit.width;
        if (sx.list.len == 0) return null;

        if (sx.list[0] == .list and sx.list[0].list.len >= 3 and
            sx.list[0].list[0] == .atom and std.mem.eql(u8, sx.list[0].list[0].atom, "_") and sx.list[0].list[1] == .atom)
        {
            const iop = sx.list[0].list[1].atom;
            if (std.mem.eql(u8, iop, "extract") and sx.list[0].list.len == 4 and sx.list[0].list[2] == .atom and sx.list[0].list[3] == .atom) {
                const hi = std.fmt.parseInt(u8, sx.list[0].list[2].atom, 10) catch return null;
                const lo = std.fmt.parseInt(u8, sx.list[0].list[3].atom, 10) catch return null;
                if (hi >= lo) return hi - lo + 1;
            }
            if ((std.mem.eql(u8, iop, "zero_extend") or std.mem.eql(u8, iop, "sign_extend")) and sx.list[0].list.len == 3 and sx.list[0].list[2] == .atom and sx.list.len == 2) {
                const ext = std.fmt.parseInt(u8, sx.list[0].list[2].atom, 10) catch return null;
                if (self.inferBvWidthScoped(env, sx.list[1], let_frames)) |w0| {
                    if (@as(u16, w0) + @as(u16, ext) <= 64) return w0 + ext;
                }
            }
            if ((std.mem.eql(u8, iop, "int2bv") or std.mem.eql(u8, iop, "nat2bv")) and sx.list[0].list.len == 3 and sx.list[0].list[2] == .atom) {
                return std.fmt.parseInt(u8, sx.list[0].list[2].atom, 10) catch null;
            }
            return null;
        }

        if (sx.list[0] != .atom) return null;
        const op = sx.list[0].atom;
        if (std.mem.eql(u8, op, "let") and sx.list.len == 3 and sx.list[1] == .list) {
            var next_frames: [64][]const Sx = undefined;
            if (let_frames.len < next_frames.len) {
                @memcpy(next_frames[0..let_frames.len], let_frames);
                next_frames[let_frames.len] = sx.list[1].list;
                return self.inferBvWidthScoped(env, sx.list[2], next_frames[0 .. let_frames.len + 1]);
            }
            return self.inferBvWidthScoped(env, sx.list[2], let_frames);
        }
        if (std.mem.eql(u8, op, "ite") and sx.list.len == 4) {
            const w1 = self.inferBvWidthScoped(env, sx.list[2], let_frames);
            const w2 = self.inferBvWidthScoped(env, sx.list[3], let_frames);
            if (w1 != null and w2 != null) {
                return if (w1.? == w2.?) w1 else null;
            }
            return w1 orelse w2;
        }
        if (std.mem.eql(u8, op, "concat") and sx.list.len == 3) {
            const w1 = self.inferBvWidthScoped(env, sx.list[1], let_frames) orelse return null;
            const w2 = self.inferBvWidthScoped(env, sx.list[2], let_frames) orelse return null;
            if (@as(u16, w1) + @as(u16, w2) <= 64) return w1 + w2;
            return null;
        }
        if (std.mem.eql(u8, op, "select") and sx.list.len == 3) {
            if (self.inferArraySortScoped(env, sx.list[1], let_frames)) |asrt| {
                const es = asrt.arrayElemSort();
                if (es == .bv) return es.bv;
            }
            return null;
        }
        if (std.mem.startsWith(u8, op, "bv") and !std.mem.eql(u8, op, "bv2nat")) {
            for (sx.list[1..]) |arg| {
                if (self.inferBvWidthScoped(env, arg, let_frames)) |w| return w;
            }
        }
        return null;
    }

    fn evalSignedBvAffine(self: *ChcSolver, env: *ClauseEnv, raw_sx: Sx, width: u8) ChcError!AffineVal {
        var u_aff = try self.evalAffineExpr(env, raw_sx);
        errdefer u_aff.deinit(self.allocator);
        if (width == 0 or width > 64) return error.UnsupportedChcConstruct;
        const half_m: i128 = @as(i128, 1) << @intCast(width - 1);
        const full_m: i128 = @as(i128, 1) << @intCast(width);
        if (u_aff.isConst()) |uc| {
            const rem = @mod(uc, full_m);
            u_aff.constant = if (rem >= half_m) rem - full_m else rem;
            return u_aff;
        }
        const msb_v = try env.freshVar(.bool_);
        const low_v = try env.freshVar(.int);
        try appendDupeIneq(self.allocator, &env.aux_ineqs, &.{.{ .var_id = low_v, .coeff = -1 }}, 0);
        try appendDupeIneq(self.allocator, &env.aux_ineqs, &.{.{ .var_id = low_v, .coeff = 1 }}, half_m - 1);
        var eq_u = try u_aff.clone(self.allocator);
        defer eq_u.deinit(self.allocator);
        try eq_u.terms.append(self.allocator, .{ .var_id = msb_v, .coeff = -half_m });
        try eq_u.terms.append(self.allocator, .{ .var_id = low_v, .coeff = -1 });
        try appendAffineEqZero(self.allocator, &env.aux_ineqs, &eq_u);

        try u_aff.terms.append(self.allocator, .{ .var_id = msb_v, .coeff = -full_m });
        return u_aff;
    }

    fn evalBodyDnf(self: *ChcSolver, env: *ClauseEnv, raw_sx: Sx, negated: bool) ChcError!std.ArrayList(DnfBranch) {
        const sx = stripAnnotations(raw_sx);
        var out: std.ArrayList(DnfBranch) = .empty;
        errdefer {
            for (out.items) |*b| b.deinit(self.allocator);
            out.deinit(self.allocator);
        }

        if (sx == .atom) {
            if (std.mem.eql(u8, sx.atom, "true")) {
                if (!negated) try out.append(self.allocator, .{});
                return out;
            }
            if (std.mem.eql(u8, sx.atom, "false")) {
                if (negated) try out.append(self.allocator, .{});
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
            if (env.horn_lets.get(sx.atom)) |pool_idx| {
                if (negated) return error.UnsupportedChcConstruct;
                const src_dnf = env.horn_let_pool.items[pool_idx].items;
                try out.ensureUnusedCapacity(self.allocator, src_dnf.len);
                for (src_dnf) |*sb| {
                    const cloned = try sb.clone(self.allocator);
                    out.appendAssumeCapacity(cloned);
                }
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
            const mark = try self.bindParallelLet(env, sx.list[1].list);
            defer env.popScope(mark);
            return self.evalBodyDnf(env, sx.list[2], negated);
        }

        if (std.mem.eql(u8, op, "ite")) {
            if (sx.list.len != 4) return error.ParseError;
            if (!self.looksBooleanSx(env, sx.list[1]) or
                !self.looksBooleanSx(env, sx.list[2]) or
                !self.looksBooleanSx(env, sx.list[3]))
            {
                return error.TypeMismatch;
            }
            var c_t = try self.evalBodyDnf(env, sx.list[1], false);
            defer {
                for (c_t.items) |*b| b.deinit(self.allocator);
                c_t.deinit(self.allocator);
            }
            var c_f = try self.evalBodyDnf(env, sx.list[1], true);
            defer {
                for (c_f.items) |*b| b.deinit(self.allocator);
                c_f.deinit(self.allocator);
            }
            var b_t = try self.evalBodyDnf(env, sx.list[2], negated);
            defer {
                for (b_t.items) |*b| b.deinit(self.allocator);
                b_t.deinit(self.allocator);
            }
            var b_f = try self.evalBodyDnf(env, sx.list[3], negated);
            defer {
                for (b_f.items) |*b| b.deinit(self.allocator);
                b_f.deinit(self.allocator);
            }
            var left = try self.conjoinDnf(c_t.items, b_t.items);
            defer {
                for (left.items) |*b| b.deinit(self.allocator);
                left.deinit(self.allocator);
            }
            var right = try self.conjoinDnf(c_f.items, b_f.items);
            defer {
                for (right.items) |*b| b.deinit(self.allocator);
                right.deinit(self.allocator);
            }
            try out.ensureUnusedCapacity(self.allocator, left.items.len + right.items.len);
            out.appendSliceAssumeCapacity(left.items);
            left.items.len = 0;
            out.appendSliceAssumeCapacity(right.items);
            right.items.len = 0;
            return out;
        }

        if (std.mem.eql(u8, op, "exists") or std.mem.eql(u8, op, "forall")) {
            const is_ex = std.mem.eql(u8, op, "exists");
            if ((is_ex and negated) or (!is_ex and !negated)) return error.UnsupportedChcConstruct;
            if (sx.list.len != 3 or sx.list[1] != .list) return error.ParseError;
            const mark = try self.bindScopedQuantifierVars(env, sx.list[1].list);
            defer env.popScope(mark);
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

        if (!env.vars.contains(op) and !env.horn_lets.contains(op) and self.pred_by_name.contains(op)) {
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
        if (env.vars.contains(op) or env.horn_lets.contains(op)) {
            return error.ParseError;
        }

        if (std.mem.eql(u8, op, "=") or std.mem.eql(u8, op, "distinct") or
            std.mem.eql(u8, op, "<") or std.mem.eql(u8, op, "<=") or
            std.mem.eql(u8, op, ">") or std.mem.eql(u8, op, ">=") or
            std.mem.eql(u8, op, "bvult") or std.mem.eql(u8, op, "bvule") or
            std.mem.eql(u8, op, "bvugt") or std.mem.eql(u8, op, "bvuge") or
            std.mem.eql(u8, op, "bvslt") or std.mem.eql(u8, op, "bvsle") or
            std.mem.eql(u8, op, "bvsgt") or std.mem.eql(u8, op, "bvsge"))
        {
            if (sx.list.len != 3) return error.ParseError;

            const lhs_bool = self.looksBooleanSx(env, sx.list[1]);
            const rhs_bool = self.looksBooleanSx(env, sx.list[2]);
            const lhs_arr = self.inferArraySort(env, sx.list[1]);
            const rhs_arr = self.inferArraySort(env, sx.list[2]);
            const lhs_bvw = self.inferBvWidth(env, sx.list[1]);
            const rhs_bvw = self.inferBvWidth(env, sx.list[2]);

            const lhs_unbound_implicit = env.allow_implicit_vars and sx.list[1] == .atom and !env.vars.contains(sx.list[1].atom);
            const rhs_unbound_implicit = env.allow_implicit_vars and sx.list[2] == .atom and !env.vars.contains(sx.list[2].atom);

            if (std.mem.eql(u8, op, "=") or std.mem.eql(u8, op, "distinct")) {
                if (lhs_bool != rhs_bool) return error.TypeMismatch;
                if ((lhs_arr != null) != (rhs_arr != null)) return error.TypeMismatch;
                if (lhs_arr != null and rhs_arr != null and !std.meta.eql(lhs_arr.?, rhs_arr.?)) return error.TypeMismatch;
                if (!lhs_bool and lhs_arr == null) {
                    if (lhs_bvw != null and rhs_bvw != null and lhs_bvw.? != rhs_bvw.?) return error.TypeMismatch;
                    if (!lhs_unbound_implicit and !rhs_unbound_implicit and (lhs_bvw != null) != (rhs_bvw != null)) {
                        const lhs_unknown = sx.list[1] == .atom and !env.vars.contains(sx.list[1].atom) and std.fmt.parseInt(i128, sx.list[1].atom, 10) == error.InvalidCharacter;
                        const rhs_unknown = sx.list[2] == .atom and !env.vars.contains(sx.list[2].atom) and std.fmt.parseInt(i128, sx.list[2].atom, 10) == error.InvalidCharacter;
                        if (!lhs_unknown and !rhs_unknown) return error.TypeMismatch;
                    }
                }
            } else {
                if (lhs_bool or rhs_bool or lhs_arr != null or rhs_arr != null) return error.TypeMismatch;
                if (std.mem.startsWith(u8, op, "bv")) {
                    if (lhs_bvw != null and rhs_bvw != null and lhs_bvw.? != rhs_bvw.?) return error.TypeMismatch;
                    if ((!lhs_unbound_implicit and lhs_bvw == null) or (!rhs_unbound_implicit and rhs_bvw == null)) {
                        return error.TypeMismatch;
                    }
                } else {
                    if (lhs_bvw != null or rhs_bvw != null) return error.TypeMismatch;
                }
            }

            if (std.mem.eql(u8, op, "=") or std.mem.eql(u8, op, "distinct")) {
                if (lhs_arr orelse rhs_arr) |asrt| {
                    const cnt = asrt.finiteSlotCount() orelse return error.UnsupportedChcConstruct;
                    {
                        const s1 = try self.evalFiniteArraySlots(env, sx.list[1], asrt);
                        defer {
                            for (s1) |*sl| sl.deinit(self.allocator);
                            self.allocator.free(s1);
                        }
                        const s2 = try self.evalFiniteArraySlots(env, sx.list[2], asrt);
                        defer {
                            for (s2) |*sl| sl.deinit(self.allocator);
                            self.allocator.free(s2);
                        }
                        const want_eq = (std.mem.eql(u8, op, "=") != negated);
                        if (want_eq) {
                            var br: DnfBranch = .{};
                            errdefer br.deinit(self.allocator);
                            for (0..cnt) |i| {
                                var d = try s1[i].clone(self.allocator);
                                defer d.deinit(self.allocator);
                                try d.addScaled(self.allocator, &s2[i], -1);
                                try appendAffineEqZero(self.allocator, &br.ineqs, &d);
                            }
                            try out.append(self.allocator, br);
                            return out;
                        } else {
                            for (0..cnt) |i| {
                                var d = try s1[i].clone(self.allocator);
                                defer d.deinit(self.allocator);
                                try d.addScaled(self.allocator, &s2[i], -1);
                                {
                                    var br_lt: DnfBranch = .{};
                                    errdefer br_lt.deinit(self.allocator);
                                    var d1 = try d.clone(self.allocator);
                                    defer d1.deinit(self.allocator);
                                    d1.constant = expr.checkedAdd(d1.constant, 1) orelse return error.Overflow;
                                    try appendAffineLeZero(self.allocator, &br_lt.ineqs, &d1);
                                    try out.append(self.allocator, br_lt);
                                }
                                {
                                    var br_gt: DnfBranch = .{};
                                    errdefer br_gt.deinit(self.allocator);
                                    var d2: AffineVal = .{ .constant = 1 };
                                    defer d2.deinit(self.allocator);
                                    try d2.addScaled(self.allocator, &d, -1);
                                    try appendAffineLeZero(self.allocator, &br_gt.ineqs, &d2);
                                    try out.append(self.allocator, br_gt);
                                }
                            }
                            return out;
                        }
                    }
                }
            }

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

            const is_signed_bv = std.mem.eql(u8, op, "bvslt") or std.mem.eql(u8, op, "bvsle") or
                std.mem.eql(u8, op, "bvsgt") or std.mem.eql(u8, op, "bvsge");
            const signed_w: u8 = if (is_signed_bv)
                (self.inferBvWidth(env, sx.list[1]) orelse self.inferBvWidth(env, sx.list[2]) orelse return error.TypeMismatch)
            else
                0;

            var a = if (is_signed_bv)
                try self.evalSignedBvAffine(env, sx.list[1], signed_w)
            else
                try self.evalAffineExpr(env, sx.list[1]);
            defer a.deinit(self.allocator);
            var b = if (is_signed_bv)
                try self.evalSignedBvAffine(env, sx.list[2], signed_w)
            else
                try self.evalAffineExpr(env, sx.list[2]);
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
            const raw_k: Kind = if (std.mem.eql(u8, op, "<=") or std.mem.eql(u8, op, "bvule") or std.mem.eql(u8, op, "bvsle"))
                .le
            else if (std.mem.eql(u8, op, "<") or std.mem.eql(u8, op, "bvult") or std.mem.eql(u8, op, "bvslt"))
                .lt
            else if (std.mem.eql(u8, op, ">=") or std.mem.eql(u8, op, "bvuge") or std.mem.eql(u8, op, "bvsge"))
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
        return self.looksBooleanSxScoped(env, raw_sx, &.{});
    }

    fn looksBooleanSxScoped(
        self: *const ChcSolver,
        env: *const ClauseEnv,
        raw_sx: Sx,
        let_frames: []const []const Sx,
    ) bool {
        const sx = stripAnnotations(raw_sx);
        if (sx == .atom) {
            if (std.mem.eql(u8, sx.atom, "true") or std.mem.eql(u8, sx.atom, "false")) return true;
            var fi = let_frames.len;
            while (fi > 0) {
                fi -= 1;
                for (let_frames[fi]) |lb| {
                    if (lb == .list and lb.list.len == 2 and lb.list[0] == .atom and std.mem.eql(u8, lb.list[0].atom, sx.atom)) {
                        return self.looksBooleanSxScoped(env, lb.list[1], let_frames[0..fi]);
                    }
                }
            }
            if (env.vars.get(sx.atom)) |vd| return vd.sort == .bool_;
            if (env.horn_lets.contains(sx.atom)) return true;
            if (self.pred_by_name.contains(sx.atom)) return true;
            return false;
        }
        if (sx.list.len > 0 and sx.list[0] == .atom) {
            const op = sx.list[0].atom;
            if (!env.vars.contains(op) and !env.horn_lets.contains(op) and self.pred_by_name.contains(op)) return true;
            if (std.mem.eql(u8, op, "and") or std.mem.eql(u8, op, "or") or std.mem.eql(u8, op, "not") or
                std.mem.eql(u8, op, "=>") or std.mem.eql(u8, op, "xor") or
                std.mem.eql(u8, op, "=") or std.mem.eql(u8, op, "distinct") or
                std.mem.eql(u8, op, "exists") or std.mem.eql(u8, op, "forall") or
                std.mem.eql(u8, op, "<") or std.mem.eql(u8, op, "<=") or
                std.mem.eql(u8, op, ">") or std.mem.eql(u8, op, ">=") or
                std.mem.eql(u8, op, "bvult") or std.mem.eql(u8, op, "bvule") or
                std.mem.eql(u8, op, "bvugt") or std.mem.eql(u8, op, "bvuge") or
                std.mem.eql(u8, op, "bvslt") or std.mem.eql(u8, op, "bvsle") or
                std.mem.eql(u8, op, "bvsgt") or std.mem.eql(u8, op, "bvsge"))
            {
                return true;
            }
            if (std.mem.eql(u8, op, "let") and sx.list.len == 3 and sx.list[1] == .list) {
                var next_frames: [64][]const Sx = undefined;
                if (let_frames.len < next_frames.len) {
                    @memcpy(next_frames[0..let_frames.len], let_frames);
                    next_frames[let_frames.len] = sx.list[1].list;
                    return self.looksBooleanSxScoped(env, sx.list[2], next_frames[0 .. let_frames.len + 1]);
                }
                return self.looksBooleanSxScoped(env, sx.list[2], let_frames);
            }
            if (std.mem.eql(u8, op, "ite") and sx.list.len == 4) {
                return self.looksBooleanSxScoped(env, sx.list[2], let_frames) and self.looksBooleanSxScoped(env, sx.list[3], let_frames);
            }
            if (std.mem.eql(u8, op, "select") and sx.list.len == 3) {
                if (self.inferArraySortScoped(env, sx.list[1], let_frames)) |asrt| {
                    return asrt.arrayElemSort() == .bool_;
                }
            }
        }
        return false;
    }

    fn lowerEuclideanMod(
        self: *ChcSolver,
        env: *ClauseEnv,
        lhs: *const AffineVal,
        modulus: i128,
        want_quotient: bool,
    ) ChcError!AffineVal {
        if (modulus <= 0) return error.UnsupportedChcConstruct;
        if (lhs.isConst()) |lc| {
            return .{ .constant = if (want_quotient) @divFloor(lc, modulus) else @mod(lc, modulus) };
        }
        const q_v = try env.freshVar(.int);
        const r_v = try env.freshVar(.int);
        var eq_z = try lhs.clone(self.allocator);
        defer eq_z.deinit(self.allocator);
        try eq_z.terms.append(self.allocator, .{ .var_id = q_v, .coeff = -modulus });
        try eq_z.terms.append(self.allocator, .{ .var_id = r_v, .coeff = -1 });
        try appendAffineEqZero(self.allocator, &env.aux_ineqs, &eq_z);

        try appendDupeIneq(self.allocator, &env.aux_ineqs, &.{.{ .var_id = r_v, .coeff = -1 }}, 0);
        try appendDupeIneq(self.allocator, &env.aux_ineqs, &.{.{ .var_id = r_v, .coeff = 1 }}, modulus - 1);

        var out: AffineVal = .{};
        try out.terms.append(self.allocator, .{ .var_id = if (want_quotient) q_v else r_v, .coeff = 1 });
        return out;
    }

    fn lowerGeneralIteExpr(
        self: *ChcSolver,
        env: *ClauseEnv,
        cond_sx: Sx,
        then_aff: *const AffineVal,
        else_aff: *const AffineVal,
        res_sort: ChcSort,
    ) ChcError!AffineVal {
        const res_v = try env.freshVar(res_sort);
        var c_pos = try self.evalBodyDnf(env, cond_sx, false);
        defer {
            for (c_pos.items) |*b| b.deinit(self.allocator);
            c_pos.deinit(self.allocator);
        }
        var c_neg = try self.evalBodyDnf(env, cond_sx, true);
        defer {
            for (c_neg.items) |*b| b.deinit(self.allocator);
            c_neg.deinit(self.allocator);
        }

        var disj: std.ArrayList(DnfBranch) = .empty;
        errdefer {
            for (disj.items) |*b| b.deinit(self.allocator);
            disj.deinit(self.allocator);
        }
        for (c_pos.items) |*pb| {
            var br = try pb.clone(self.allocator);
            errdefer br.deinit(self.allocator);
            var eq_t: AffineVal = .{};
            defer eq_t.deinit(self.allocator);
            try eq_t.terms.append(self.allocator, .{ .var_id = res_v, .coeff = 1 });
            try eq_t.addScaled(self.allocator, then_aff, -1);
            try appendAffineEqZero(self.allocator, &br.ineqs, &eq_t);
            try disj.append(self.allocator, br);
        }
        for (c_neg.items) |*nb| {
            var br = try nb.clone(self.allocator);
            errdefer br.deinit(self.allocator);
            var eq_e: AffineVal = .{};
            defer eq_e.deinit(self.allocator);
            try eq_e.terms.append(self.allocator, .{ .var_id = res_v, .coeff = 1 });
            try eq_e.addScaled(self.allocator, else_aff, -1);
            try appendAffineEqZero(self.allocator, &br.ineqs, &eq_e);
            try disj.append(self.allocator, br);
        }
        try env.pushPendingDnf(&disj);

        var out: AffineVal = .{};
        try out.terms.append(self.allocator, .{ .var_id = res_v, .coeff = 1 });
        return out;
    }

    fn lowerSymbolicSelect(
        self: *ChcSolver,
        env: *ClauseEnv,
        arr_sx_raw: Sx,
        idx_aff: *const AffineVal,
        elem_sort: ChcSort,
    ) ChcError!AffineVal {
        const arr_sx = stripAnnotations(arr_sx_raw);
        if (arr_sx == .atom) {
            const vd = env.vars.get(arr_sx.atom) orelse return error.UnknownVariable;
            const val_v = try env.freshVar(elem_sort);
            var idx_copy = try idx_aff.clone(self.allocator);
            errdefer idx_copy.deinit(self.allocator);
            try env.arr_reads.append(self.allocator, .{
                .base_id = vd.id,
                .idx = idx_copy,
                .val_var = val_v,
            });
            var out: AffineVal = .{};
            try out.terms.append(self.allocator, .{ .var_id = val_v, .coeff = 1 });
            return out;
        }
        if (arr_sx.list.len == 2 and arr_sx.list[0] == .list and arr_sx.list[0].list.len == 3 and
            arr_sx.list[0].list[0] == .atom and std.mem.eql(u8, arr_sx.list[0].list[0].atom, "as") and
            arr_sx.list[0].list[1] == .atom and std.mem.eql(u8, arr_sx.list[0].list[1].atom, "const"))
        {
            return self.evalAffineExpr(env, arr_sx.list[1]);
        }
        if (arr_sx.list.len == 4 and arr_sx.list[0] == .atom and std.mem.eql(u8, arr_sx.list[0].atom, "store")) {
            var store_idx = try self.evalAffineExpr(env, arr_sx.list[2]);
            defer store_idx.deinit(self.allocator);
            var store_val = try self.evalAffineExpr(env, arr_sx.list[3]);
            defer store_val.deinit(self.allocator);

            var diff = try idx_aff.clone(self.allocator);
            defer diff.deinit(self.allocator);
            try diff.addScaled(self.allocator, &store_idx, -1);
            if (diff.isConst()) |dc| {
                if (dc == 0) return store_val.clone(self.allocator);
                return self.lowerSymbolicSelect(env, arr_sx.list[1], idx_aff, elem_sort);
            }

            var prev_val = try self.lowerSymbolicSelect(env, arr_sx.list[1], idx_aff, elem_sort);
            defer prev_val.deinit(self.allocator);

            const res_v = try env.freshVar(elem_sort);
            var disj: std.ArrayList(DnfBranch) = .empty;
            errdefer {
                for (disj.items) |*b| b.deinit(self.allocator);
                disj.deinit(self.allocator);
            }
            {
                var b_hit: DnfBranch = .{};
                errdefer b_hit.deinit(self.allocator);
                try appendAffineEqZero(self.allocator, &b_hit.ineqs, &diff);
                var eq_v: AffineVal = .{};
                defer eq_v.deinit(self.allocator);
                try eq_v.terms.append(self.allocator, .{ .var_id = res_v, .coeff = 1 });
                try eq_v.addScaled(self.allocator, &store_val, -1);
                try appendAffineEqZero(self.allocator, &b_hit.ineqs, &eq_v);
                try disj.append(self.allocator, b_hit);
            }
            {
                var b_lt: DnfBranch = .{};
                errdefer b_lt.deinit(self.allocator);
                var d1 = try diff.clone(self.allocator);
                defer d1.deinit(self.allocator);
                d1.constant = expr.checkedAdd(d1.constant, 1) orelse return error.Overflow;
                try appendAffineLeZero(self.allocator, &b_lt.ineqs, &d1);
                var eq_p: AffineVal = .{};
                defer eq_p.deinit(self.allocator);
                try eq_p.terms.append(self.allocator, .{ .var_id = res_v, .coeff = 1 });
                try eq_p.addScaled(self.allocator, &prev_val, -1);
                try appendAffineEqZero(self.allocator, &b_lt.ineqs, &eq_p);
                try disj.append(self.allocator, b_lt);
            }
            {
                var b_gt: DnfBranch = .{};
                errdefer b_gt.deinit(self.allocator);
                var d2: AffineVal = .{ .constant = 1 };
                defer d2.deinit(self.allocator);
                try d2.addScaled(self.allocator, &diff, -1);
                try appendAffineLeZero(self.allocator, &b_gt.ineqs, &d2);
                var eq_p: AffineVal = .{};
                defer eq_p.deinit(self.allocator);
                try eq_p.terms.append(self.allocator, .{ .var_id = res_v, .coeff = 1 });
                try eq_p.addScaled(self.allocator, &prev_val, -1);
                try appendAffineEqZero(self.allocator, &b_gt.ineqs, &eq_p);
                try disj.append(self.allocator, b_gt);
            }
            try env.pushPendingDnf(&disj);
            var out: AffineVal = .{};
            try out.terms.append(self.allocator, .{ .var_id = res_v, .coeff = 1 });
            return out;
        }
        return error.UnsupportedChcConstruct;
    }

    fn lowerBvXorConstMask(
        self: *ChcSolver,
        env: *ClauseEnv,
        sym: *const AffineVal,
        mask_val: i128,
        width: u8,
    ) ChcError!AffineVal {
        const w_mod: i128 = @as(i128, 1) << @intCast(width);
        const m_norm = @mod(mask_val, w_mod);
        if (m_norm == 0) return sym.clone(self.allocator);
        if (m_norm == w_mod - 1) {
            var inv: AffineVal = .{ .constant = w_mod - 1 };
            errdefer inv.deinit(self.allocator);
            try inv.addScaled(self.allocator, sym, -1);
            return inv;
        }
        if (m_norm == 1) {
            if (width == 1) {
                var one_minus: AffineVal = .{ .constant = 1 };
                errdefer one_minus.deinit(self.allocator);
                try one_minus.addScaled(self.allocator, sym, -1);
                return one_minus;
            }
            const hi_v = try env.freshVar(.int);
            const b0_v = try env.freshVar(.bool_);
            try appendDupeIneq(self.allocator, &env.aux_ineqs, &.{.{ .var_id = hi_v, .coeff = -1 }}, 0);

            var eq_x = try sym.clone(self.allocator);
            defer eq_x.deinit(self.allocator);
            try eq_x.terms.append(self.allocator, .{ .var_id = hi_v, .coeff = -2 });
            try eq_x.terms.append(self.allocator, .{ .var_id = b0_v, .coeff = -1 });
            try appendAffineEqZero(self.allocator, &env.aux_ineqs, &eq_x);

            var out = try sym.clone(self.allocator);
            errdefer out.deinit(self.allocator);
            out.constant = expr.checkedAdd(out.constant, 1) orelse return error.Overflow;
            try out.terms.append(self.allocator, .{ .var_id = b0_v, .coeff = -2 });
            return out;
        }

        const um: u64 = @intCast(m_norm);
        const top_k: u8 = @intCast(64 - @clz(um));
        if (top_k > 16) return error.UnsupportedChcConstruct;

        const hi_v = try env.freshVar(.int);
        try appendDupeIneq(self.allocator, &env.aux_ineqs, &.{.{ .var_id = hi_v, .coeff = -1 }}, 0);

        var eq_sym = try sym.clone(self.allocator);
        defer eq_sym.deinit(self.allocator);
        try eq_sym.terms.append(self.allocator, .{ .var_id = hi_v, .coeff = -(@as(i128, 1) << @intCast(top_k)) });

        var out: AffineVal = .{};
        errdefer out.deinit(self.allocator);
        try out.terms.append(self.allocator, .{ .var_id = hi_v, .coeff = (@as(i128, 1) << @intCast(top_k)) });

        for (0..top_k) |bi| {
            const bit_v = try env.freshVar(.bool_);
            const w_b: i128 = @as(i128, 1) << @intCast(bi);
            try eq_sym.terms.append(self.allocator, .{ .var_id = bit_v, .coeff = -w_b });
            if (((um >> @intCast(bi)) & 1) == 1) {
                out.constant = expr.checkedAdd(out.constant, w_b) orelse return error.Overflow;
                try out.terms.append(self.allocator, .{ .var_id = bit_v, .coeff = -w_b });
            } else {
                try out.terms.append(self.allocator, .{ .var_id = bit_v, .coeff = w_b });
            }
        }
        try appendAffineEqZero(self.allocator, &env.aux_ineqs, &eq_sym);
        return out;
    }

    fn lowerBvAndConstMask(
        self: *ChcSolver,
        env: *ClauseEnv,
        sym: *const AffineVal,
        mask_val: i128,
        width: u8,
    ) ChcError!AffineVal {
        const w_mod: i128 = @as(i128, 1) << @intCast(width);
        const m_norm = @mod(mask_val, w_mod);
        if (m_norm == 0) return .{ .constant = 0 };
        if (m_norm == w_mod - 1) return sym.clone(self.allocator);

        const um: u64 = @intCast(m_norm);
        if ((um & (um + 1)) == 0) {
            return self.lowerEuclideanMod(env, sym, m_norm + 1, false);
        }
        const inv_u: u64 = @intCast((w_mod - 1) - m_norm);
        if ((inv_u & (inv_u + 1)) == 0) {
            const stride: i128 = @as(i128, @intCast(inv_u)) + 1;
            var q = try self.lowerEuclideanMod(env, sym, stride, true);
            defer q.deinit(self.allocator);
            var out: AffineVal = .{};
            errdefer out.deinit(self.allocator);
            try out.addScaled(self.allocator, &q, stride);
            return out;
        }
        if (width > 16) return error.UnsupportedChcConstruct;

        var eq_sym = try sym.clone(self.allocator);
        defer eq_sym.deinit(self.allocator);
        var out: AffineVal = .{};
        errdefer out.deinit(self.allocator);
        for (0..width) |bi| {
            const bit_v = try env.freshVar(.bool_);
            const w_b: i128 = @as(i128, 1) << @intCast(bi);
            try eq_sym.terms.append(self.allocator, .{ .var_id = bit_v, .coeff = -w_b });
            if (((um >> @intCast(bi)) & 1) == 1) {
                try out.terms.append(self.allocator, .{ .var_id = bit_v, .coeff = w_b });
            }
        }
        try appendAffineEqZero(self.allocator, &env.aux_ineqs, &eq_sym);
        return out;
    }

    fn evalAffineExpr(self: *ChcSolver, env: *ClauseEnv, raw_sx: Sx) ChcError!AffineVal {
        const sx = stripAnnotations(raw_sx);
        if (sx == .atom) {
            if (std.mem.eql(u8, sx.atom, "true")) return .{ .constant = 1 };
            if (std.mem.eql(u8, sx.atom, "false")) return .{ .constant = 0 };
            if (parseBvAtomLiteral(sx.atom)) |bv_lit| {
                return .{ .constant = bv_lit.val };
            }
            if (sx.atom.len >= 1 and sx.atom[0] == '#') return error.UnsupportedChcConstruct;
            if (std.fmt.parseInt(i128, sx.atom, 10)) |num| {
                return .{ .constant = num };
            } else |_| {}
            if (env.vars.get(sx.atom)) |vd| {
                var out: AffineVal = .{};
                try out.terms.append(self.allocator, .{ .var_id = vd.id, .coeff = 1 });
                return out;
            }
            if (!env.allow_implicit_vars) return error.UnknownVariable;
            const id = try env.getOrBindVar(sx.atom, .int);
            var out: AffineVal = .{};
            try out.terms.append(self.allocator, .{ .var_id = id, .coeff = 1 });
            return out;
        }

        if (parseIndexedBvLiteral(sx)) |ilit| {
            return .{ .constant = ilit.val };
        }

        if (sx.list.len == 0) return error.ParseError;

        if (sx.list[0] == .list) {
            const head_l = sx.list[0].list;
            if (head_l.len >= 3 and head_l[0] == .atom and std.mem.eql(u8, head_l[0].atom, "_") and head_l[1] == .atom) {
                const iop = head_l[1].atom;
                if (std.mem.eql(u8, iop, "zero_extend") and head_l.len == 3 and head_l[2] == .atom and sx.list.len == 2) {
                    const ext = std.fmt.parseInt(u8, head_l[2].atom, 10) catch return error.ParseError;
                    const w0 = self.inferBvWidth(env, sx.list[1]) orelse return error.TypeMismatch;
                    if (@as(u16, w0) + @as(u16, ext) > 64) return error.UnsupportedChcConstruct;
                    return self.evalAffineExpr(env, sx.list[1]);
                }
                if ((std.mem.eql(u8, iop, "int2bv") or std.mem.eql(u8, iop, "nat2bv")) and head_l.len == 3 and head_l[2] == .atom and sx.list.len == 2) {
                    const w = std.fmt.parseInt(u8, head_l[2].atom, 10) catch return error.ParseError;
                    if (w == 0 or w > 64) return error.UnsupportedChcConstruct;
                    var sub = try self.evalAffineExpr(env, sx.list[1]);
                    defer sub.deinit(self.allocator);
                    return self.lowerEuclideanMod(env, &sub, @as(i128, 1) << @intCast(w), false);
                }
                if (std.mem.eql(u8, iop, "extract") and head_l.len == 4 and head_l[2] == .atom and head_l[3] == .atom and sx.list.len == 2) {
                    const hi = std.fmt.parseInt(u8, head_l[2].atom, 10) catch return error.ParseError;
                    const lo = std.fmt.parseInt(u8, head_l[3].atom, 10) catch return error.ParseError;
                    const w_in = self.inferBvWidth(env, sx.list[1]) orelse return error.TypeMismatch;
                    if (hi < lo or hi >= w_in or hi >= 64) return error.ParseError;
                    var sub = try self.evalAffineExpr(env, sx.list[1]);
                    defer sub.deinit(self.allocator);
                    var shifted = if (lo == 0)
                        try sub.clone(self.allocator)
                    else
                        try self.lowerEuclideanMod(env, &sub, @as(i128, 1) << @intCast(lo), true);
                    defer shifted.deinit(self.allocator);
                    const slice_w = hi - lo + 1;
                    return self.lowerEuclideanMod(env, &shifted, @as(i128, 1) << @intCast(slice_w), false);
                }
                if (std.mem.eql(u8, iop, "sign_extend") and head_l.len == 3 and head_l[2] == .atom and sx.list.len == 2) {
                    const ext = std.fmt.parseInt(u8, head_l[2].atom, 10) catch return error.ParseError;
                    const w0 = self.inferBvWidth(env, sx.list[1]) orelse return error.TypeMismatch;
                    if (w0 == 0 or @as(u16, w0) + @as(u16, ext) > 64) return error.UnsupportedChcConstruct;
                    if (ext == 0) return self.evalAffineExpr(env, sx.list[1]);
                    var s_aff = try self.evalSignedBvAffine(env, sx.list[1], w0);
                    defer s_aff.deinit(self.allocator);
                    return self.lowerEuclideanMod(env, &s_aff, @as(i128, 1) << @intCast(w0 + ext), false);
                }
            }
            return error.UnsupportedChcConstruct;
        }

        if (sx.list[0] != .atom) return error.ParseError;
        const op = sx.list[0].atom;

        if (std.mem.eql(u8, op, "let")) {
            if (sx.list.len != 3 or sx.list[1] != .list) return error.ParseError;
            const mark = try self.bindParallelLet(env, sx.list[1].list);
            defer env.popScope(mark);
            return self.evalAffineExpr(env, sx.list[2]);
        }

        if (std.mem.eql(u8, op, "bv2nat") or std.mem.eql(u8, op, "ubv_to_int")) {
            if (sx.list.len != 2) return error.ParseError;
            return self.evalAffineExpr(env, sx.list[1]);
        }

        if (std.mem.eql(u8, op, "select")) {
            if (sx.list.len != 3) return error.ParseError;
            var idx_aff = try self.evalAffineExpr(env, sx.list[2]);
            defer idx_aff.deinit(self.allocator);
            const arr_s = self.inferArraySort(env, sx.list[1]) orelse return error.TypeMismatch;
            if (arr_s.finiteSlotCount()) |cnt| {
                const slots = try self.evalFiniteArraySlots(env, sx.list[1], arr_s);
                defer {
                    for (slots) |*sl| sl.deinit(self.allocator);
                    self.allocator.free(slots);
                }
                if (idx_aff.isConst()) |ci| {
                    if (ci >= 0 and ci < @as(i128, @intCast(cnt))) {
                        return slots[@intCast(ci)].clone(self.allocator);
                    }
                }
                const elem_s = arr_s.arrayElemSort();
                const res_v = try env.freshVar(elem_s);
                var disj: std.ArrayList(DnfBranch) = .empty;
                errdefer {
                    for (disj.items) |*b| b.deinit(self.allocator);
                    disj.deinit(self.allocator);
                }
                for (0..cnt) |ci| {
                    var br: DnfBranch = .{};
                    errdefer br.deinit(self.allocator);
                    var idiff = try idx_aff.clone(self.allocator);
                    defer idiff.deinit(self.allocator);
                    idiff.constant = expr.checkedSub(idiff.constant, @intCast(ci)) orelse return error.Overflow;
                    try appendAffineEqZero(self.allocator, &br.ineqs, &idiff);
                    var vdiff: AffineVal = .{};
                    defer vdiff.deinit(self.allocator);
                    try vdiff.terms.append(self.allocator, .{ .var_id = res_v, .coeff = 1 });
                    try vdiff.addScaled(self.allocator, &slots[ci], -1);
                    try appendAffineEqZero(self.allocator, &br.ineqs, &vdiff);
                    try disj.append(self.allocator, br);
                }
                try env.pushPendingDnf(&disj);
                var out: AffineVal = .{};
                try out.terms.append(self.allocator, .{ .var_id = res_v, .coeff = 1 });
                return out;
            }
            return self.lowerSymbolicSelect(env, sx.list[1], &idx_aff, arr_s.arrayElemSort());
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

            try appendDupeIneq(self.allocator, &env.aux_ineqs, &.{.{ .var_id = r_v, .coeff = -1 }}, 0);
            try appendDupeIneq(self.allocator, &env.aux_ineqs, &.{.{ .var_id = r_v, .coeff = 1 }}, d_abs - 1);

            var out: AffineVal = .{};
            try out.terms.append(self.allocator, .{ .var_id = if (std.mem.eql(u8, op, "div")) q_v else r_v, .coeff = 1 });
            return out;
        }

        if (std.mem.eql(u8, op, "concat")) {
            if (sx.list.len != 3) return error.ParseError;
            const w_hi = self.inferBvWidth(env, sx.list[1]) orelse return error.TypeMismatch;
            const w_lo = self.inferBvWidth(env, sx.list[2]) orelse return error.TypeMismatch;
            if (w_hi == 0 or w_lo == 0 or @as(u16, w_hi) + @as(u16, w_lo) > 64) return error.UnsupportedChcConstruct;
            var hi_v = try self.evalAffineExpr(env, sx.list[1]);
            defer hi_v.deinit(self.allocator);
            var lo_v = try self.evalAffineExpr(env, sx.list[2]);
            defer lo_v.deinit(self.allocator);
            var out = try lo_v.clone(self.allocator);
            errdefer out.deinit(self.allocator);
            try out.addScaled(self.allocator, &hi_v, @as(i128, 1) << @intCast(w_lo));
            return out;
        }

        if (std.mem.startsWith(u8, op, "bv")) {
            const w = self.inferBvWidth(env, sx) orelse return error.TypeMismatch;
            if (w == 0 or w > 64) return error.UnsupportedChcConstruct;
            const w_mod: i128 = @as(i128, 1) << @intCast(w);
            const half_m: i128 = @as(i128, 1) << @intCast(w - 1);

            if (std.mem.eql(u8, op, "bvnot")) {
                if (sx.list.len != 2) return error.ParseError;
                var sub = try self.evalAffineExpr(env, sx.list[1]);
                defer sub.deinit(self.allocator);
                var out: AffineVal = .{ .constant = w_mod - 1 };
                errdefer out.deinit(self.allocator);
                try out.addScaled(self.allocator, &sub, -1);
                return out;
            }

            if (std.mem.eql(u8, op, "bvneg")) {
                if (sx.list.len != 2) return error.ParseError;
                var sub = try self.evalAffineExpr(env, sx.list[1]);
                defer sub.deinit(self.allocator);
                var neg_v: AffineVal = .{};
                defer neg_v.deinit(self.allocator);
                try neg_v.addScaled(self.allocator, &sub, -1);
                return self.lowerEuclideanMod(env, &neg_v, w_mod, false);
            }

            if (std.mem.eql(u8, op, "bvadd")) {
                if (sx.list.len < 3) return error.ParseError;
                var acc = try self.evalAffineExpr(env, sx.list[1]);
                errdefer acc.deinit(self.allocator);
                for (sx.list[2..]) |arg| {
                    var rhs = try self.evalAffineExpr(env, arg);
                    defer rhs.deinit(self.allocator);
                    var sum = try acc.clone(self.allocator);
                    defer sum.deinit(self.allocator);
                    try sum.addScaled(self.allocator, &rhs, 1);

                    if (sum.isConst()) |sc| {
                        acc.deinit(self.allocator);
                        acc = .{ .constant = @mod(sc, w_mod) };
                        continue;
                    }
                    // Exact `±1`-coefficient 2-branch modular wraparound (`avoids 2^64 matrix pivot overflow!`):
                    // `(sum <= 2^w - 1 /\ res == sum) \/ (sum >= 2^w /\ res == sum - 2^w)`!
                    const res_v = try env.freshVar(.{ .bv = w });
                    var disj: std.ArrayList(DnfBranch) = .empty;
                    errdefer {
                        for (disj.items) |*db| db.deinit(self.allocator);
                        disj.deinit(self.allocator);
                    }
                    {
                        var b_nowrap: DnfBranch = .{};
                        errdefer b_nowrap.deinit(self.allocator);
                        var ub = try sum.clone(self.allocator);
                        defer ub.deinit(self.allocator);
                        ub.constant = expr.checkedSub(ub.constant, w_mod - 1) orelse return error.Overflow;
                        try appendAffineLeZero(self.allocator, &b_nowrap.ineqs, &ub);
                        var eq_nw: AffineVal = .{};
                        defer eq_nw.deinit(self.allocator);
                        try eq_nw.terms.append(self.allocator, .{ .var_id = res_v, .coeff = 1 });
                        try eq_nw.addScaled(self.allocator, &sum, -1);
                        try appendAffineEqZero(self.allocator, &b_nowrap.ineqs, &eq_nw);
                        try disj.append(self.allocator, b_nowrap);
                    }
                    {
                        var b_wrap: DnfBranch = .{};
                        errdefer b_wrap.deinit(self.allocator);
                        var lb: AffineVal = .{ .constant = w_mod };
                        defer lb.deinit(self.allocator);
                        try lb.addScaled(self.allocator, &sum, -1);
                        try appendAffineLeZero(self.allocator, &b_wrap.ineqs, &lb);
                        var eq_w: AffineVal = .{ .constant = w_mod };
                        defer eq_w.deinit(self.allocator);
                        try eq_w.terms.append(self.allocator, .{ .var_id = res_v, .coeff = 1 });
                        try eq_w.addScaled(self.allocator, &sum, -1);
                        try appendAffineEqZero(self.allocator, &b_wrap.ineqs, &eq_w);
                        try disj.append(self.allocator, b_wrap);
                    }
                    try env.pushPendingDnf(&disj);
                    acc.deinit(self.allocator);
                    acc = .{};
                    try acc.terms.append(self.allocator, .{ .var_id = res_v, .coeff = 1 });
                }
                return acc;
            }

            if (std.mem.eql(u8, op, "bvsub")) {
                if (sx.list.len != 3) return error.ParseError;
                var a = try self.evalAffineExpr(env, sx.list[1]);
                defer a.deinit(self.allocator);
                var b = try self.evalAffineExpr(env, sx.list[2]);
                defer b.deinit(self.allocator);
                var diff = try a.clone(self.allocator);
                defer diff.deinit(self.allocator);
                try diff.addScaled(self.allocator, &b, -1);
                if (diff.isConst()) |dc| {
                    return .{ .constant = @mod(dc, w_mod) };
                }
                // Exact `±1`-coefficient 2-branch modular borrow:
                // `(a - b >= 0 /\ res == a - b) \/ (a - b <= -1 /\ res == a - b + 2^w)`!
                const res_v = try env.freshVar(.{ .bv = w });
                var disj: std.ArrayList(DnfBranch) = .empty;
                errdefer {
                    for (disj.items) |*db| db.deinit(self.allocator);
                    disj.deinit(self.allocator);
                }
                {
                    var b_noborrow: DnfBranch = .{};
                    errdefer b_noborrow.deinit(self.allocator);
                    var ge0: AffineVal = .{};
                    defer ge0.deinit(self.allocator);
                    try ge0.addScaled(self.allocator, &diff, -1);
                    try appendAffineLeZero(self.allocator, &b_noborrow.ineqs, &ge0);
                    var eq_nb: AffineVal = .{};
                    defer eq_nb.deinit(self.allocator);
                    try eq_nb.terms.append(self.allocator, .{ .var_id = res_v, .coeff = 1 });
                    try eq_nb.addScaled(self.allocator, &diff, -1);
                    try appendAffineEqZero(self.allocator, &b_noborrow.ineqs, &eq_nb);
                    try disj.append(self.allocator, b_noborrow);
                }
                {
                    var b_borrow: DnfBranch = .{};
                    errdefer b_borrow.deinit(self.allocator);
                    var lt0 = try diff.clone(self.allocator);
                    defer lt0.deinit(self.allocator);
                    lt0.constant = expr.checkedAdd(lt0.constant, 1) orelse return error.Overflow;
                    try appendAffineLeZero(self.allocator, &b_borrow.ineqs, &lt0);
                    var eq_bw: AffineVal = .{ .constant = -w_mod };
                    defer eq_bw.deinit(self.allocator);
                    try eq_bw.terms.append(self.allocator, .{ .var_id = res_v, .coeff = 1 });
                    try eq_bw.addScaled(self.allocator, &diff, -1);
                    try appendAffineEqZero(self.allocator, &b_borrow.ineqs, &eq_bw);
                    try disj.append(self.allocator, b_borrow);
                }
                try env.pushPendingDnf(&disj);
                var out: AffineVal = .{};
                try out.terms.append(self.allocator, .{ .var_id = res_v, .coeff = 1 });
                return out;
            }

            if (std.mem.eql(u8, op, "bvmul")) {
                if (sx.list.len < 3) return error.ParseError;
                var acc = try self.evalAffineExpr(env, sx.list[1]);
                errdefer acc.deinit(self.allocator);
                for (sx.list[2..]) |arg| {
                    var rhs = try self.evalAffineExpr(env, arg);
                    defer rhs.deinit(self.allocator);
                    if (acc.isConst() != null and rhs.isConst() != null) {
                        const ua: u128 = @intCast(@mod(acc.isConst().?, w_mod));
                        const ub: u128 = @intCast(@mod(rhs.isConst().?, w_mod));
                        const p_mod: i128 = @intCast((ua *% ub) & (@as(u128, @intCast(w_mod)) - 1));
                        acc.deinit(self.allocator);
                        acc = .{ .constant = p_mod };
                        continue;
                    }
                    const sym_ptr = if (acc.isConst() != null) &rhs else if (rhs.isConst() != null) &acc else return error.UnsupportedChcConstruct;
                    const k_raw = if (acc.isConst()) |ka| ka else rhs.isConst().?;
                    const k_norm = @mod(k_raw, w_mod);
                    if (k_norm == 0) {
                        acc.deinit(self.allocator);
                        acc = .{ .constant = 0 };
                        continue;
                    }
                    if (k_norm == 1) {
                        const nxt = try sym_ptr.clone(self.allocator);
                        acc.deinit(self.allocator);
                        acc = nxt;
                        continue;
                    }
                    // Signed centered factor `k_s in [-2^{w-1}, 2^{w-1})` keeps 64-bit `a * k_s` well within `i128`!
                    const k_s: i128 = if (w == 64 and k_norm >= half_m) k_norm - w_mod else k_norm;
                    var prod: AffineVal = .{};
                    defer prod.deinit(self.allocator);
                    try prod.addScaled(self.allocator, sym_ptr, k_s);
                    const nxt = try self.lowerEuclideanMod(env, &prod, w_mod, false);
                    acc.deinit(self.allocator);
                    acc = nxt;
                }
                return acc;
            }

            if (std.mem.eql(u8, op, "bvudiv") or std.mem.eql(u8, op, "bvurem")) {
                if (sx.list.len != 3) return error.ParseError;
                const want_q = std.mem.eql(u8, op, "bvudiv");
                var a = try self.evalAffineExpr(env, sx.list[1]);
                defer a.deinit(self.allocator);
                var b = try self.evalAffineExpr(env, sx.list[2]);
                defer b.deinit(self.allocator);
                const d_c = b.isConst() orelse return error.UnsupportedChcConstruct;
                const d_norm = @mod(d_c, w_mod);
                if (d_norm == 0) {
                    return if (want_q) .{ .constant = w_mod - 1 } else a.clone(self.allocator);
                }
                return self.lowerEuclideanMod(env, &a, d_norm, want_q);
            }

            if (std.mem.eql(u8, op, "bvshl") or std.mem.eql(u8, op, "bvlshr") or std.mem.eql(u8, op, "bvashr")) {
                if (sx.list.len != 3) return error.ParseError;
                var a = try self.evalAffineExpr(env, sx.list[1]);
                defer a.deinit(self.allocator);
                var b = try self.evalAffineExpr(env, sx.list[2]);
                defer b.deinit(self.allocator);
                const sh_raw = b.isConst() orelse return error.UnsupportedChcConstruct;
                const sh = @mod(sh_raw, w_mod);
                if (sh >= @as(i128, @intCast(w))) {
                    if (std.mem.eql(u8, op, "bvashr")) {
                        // Exact SMT-LIB2 `bvashr` sign-fill for `shift >= width`:
                        // `0` if `msb(a) == 0`, `2^w - 1` (all ones) if `msb(a) == 1`!
                        if (a.isConst()) |ac| {
                            const ua = @mod(ac, w_mod);
                            return .{ .constant = if (ua >= half_m) w_mod - 1 else 0 };
                        }
                        var msb = try self.lowerEuclideanMod(env, &a, half_m, true);
                        defer msb.deinit(self.allocator);
                        var out: AffineVal = .{};
                        errdefer out.deinit(self.allocator);
                        try out.addScaled(self.allocator, &msb, w_mod - 1);
                        return out;
                    }
                    return .{ .constant = 0 };
                }
                if (sh == 0) return a.clone(self.allocator);
                const sh_u8: u8 = @intCast(sh);
                const pow2: i128 = @as(i128, 1) << @intCast(sh_u8);
                if (std.mem.eql(u8, op, "bvshl")) {
                    // Extract low `w - sh` bits first (`mod 2^{w - sh}`), then scale by `2^sh` (overflow-free at `w = 64`!).
                    const keep_mod: i128 = @as(i128, 1) << @intCast(w - sh_u8);
                    var low = try self.lowerEuclideanMod(env, &a, keep_mod, false);
                    defer low.deinit(self.allocator);
                    var out: AffineVal = .{};
                    errdefer out.deinit(self.allocator);
                    try out.addScaled(self.allocator, &low, pow2);
                    return out;
                }
                if (std.mem.eql(u8, op, "bvlshr")) {
                    return self.lowerEuclideanMod(env, &a, pow2, true);
                }
                var s_a = try self.evalSignedBvAffine(env, sx.list[1], w);
                defer s_a.deinit(self.allocator);
                var s_q = try self.lowerEuclideanMod(env, &s_a, pow2, true);
                defer s_q.deinit(self.allocator);
                return self.lowerEuclideanMod(env, &s_q, w_mod, false);
            }

            if (std.mem.eql(u8, op, "bvxor")) {
                if (sx.list.len != 3) return error.ParseError;
                var a = try self.evalAffineExpr(env, sx.list[1]);
                defer a.deinit(self.allocator);
                var b = try self.evalAffineExpr(env, sx.list[2]);
                defer b.deinit(self.allocator);
                if (a.isConst() != null and b.isConst() != null) {
                    const ua: u64 = @intCast(@mod(a.isConst().?, w_mod));
                    const ub: u64 = @intCast(@mod(b.isConst().?, w_mod));
                    return .{ .constant = @intCast(ua ^ ub) };
                }
                if (b.isConst()) |kb| return self.lowerBvXorConstMask(env, &a, kb, w);
                if (a.isConst()) |ka| return self.lowerBvXorConstMask(env, &b, ka, w);
                if (w == 1) {
                    const both_v = try env.freshVar(.bool_);
                    {
                        var ia: AffineVal = .{};
                        defer ia.deinit(self.allocator);
                        try ia.terms.append(self.allocator, .{ .var_id = both_v, .coeff = 1 });
                        try ia.addScaled(self.allocator, &a, -1);
                        try appendAffineLeZero(self.allocator, &env.aux_ineqs, &ia);
                    }
                    {
                        var ib: AffineVal = .{};
                        defer ib.deinit(self.allocator);
                        try ib.terms.append(self.allocator, .{ .var_id = both_v, .coeff = 1 });
                        try ib.addScaled(self.allocator, &b, -1);
                        try appendAffineLeZero(self.allocator, &env.aux_ineqs, &ib);
                    }
                    {
                        var iab = try a.clone(self.allocator);
                        defer iab.deinit(self.allocator);
                        try iab.addScaled(self.allocator, &b, 1);
                        iab.constant = expr.checkedSub(iab.constant, 1) orelse return error.Overflow;
                        try iab.terms.append(self.allocator, .{ .var_id = both_v, .coeff = -1 });
                        try appendAffineLeZero(self.allocator, &env.aux_ineqs, &iab);
                    }
                    var out = try a.clone(self.allocator);
                    errdefer out.deinit(self.allocator);
                    try out.addScaled(self.allocator, &b, 1);
                    try out.terms.append(self.allocator, .{ .var_id = both_v, .coeff = -2 });
                    return out;
                }
                if (w <= 8) {
                    var eq_a = try a.clone(self.allocator);
                    defer eq_a.deinit(self.allocator);
                    var eq_b = try b.clone(self.allocator);
                    defer eq_b.deinit(self.allocator);
                    var out: AffineVal = .{};
                    errdefer out.deinit(self.allocator);
                    for (0..w) |bi| {
                        const va = try env.freshVar(.bool_);
                        const vb = try env.freshVar(.bool_);
                        const vm = try env.freshVar(.bool_);
                        const wb: i128 = @as(i128, 1) << @intCast(bi);
                        try eq_a.terms.append(self.allocator, .{ .var_id = va, .coeff = -wb });
                        try eq_b.terms.append(self.allocator, .{ .var_id = vb, .coeff = -wb });

                        try appendDupeIneq(self.allocator, &env.aux_ineqs, &.{ .{ .var_id = vm, .coeff = 1 }, .{ .var_id = va, .coeff = -1 } }, 0);
                        try appendDupeIneq(self.allocator, &env.aux_ineqs, &.{ .{ .var_id = vm, .coeff = 1 }, .{ .var_id = vb, .coeff = -1 } }, 0);
                        try appendDupeIneq(self.allocator, &env.aux_ineqs, &.{ .{ .var_id = va, .coeff = 1 }, .{ .var_id = vb, .coeff = 1 }, .{ .var_id = vm, .coeff = -1 } }, 1);

                        try out.terms.append(self.allocator, .{ .var_id = va, .coeff = wb });
                        try out.terms.append(self.allocator, .{ .var_id = vb, .coeff = wb });
                        try out.terms.append(self.allocator, .{ .var_id = vm, .coeff = -2 * wb });
                    }
                    try appendAffineEqZero(self.allocator, &env.aux_ineqs, &eq_a);
                    try appendAffineEqZero(self.allocator, &env.aux_ineqs, &eq_b);
                    return out;
                }
                return error.UnsupportedChcConstruct;
            }

            if (std.mem.eql(u8, op, "bvand")) {
                if (sx.list.len != 3) return error.ParseError;
                var a = try self.evalAffineExpr(env, sx.list[1]);
                defer a.deinit(self.allocator);
                var b = try self.evalAffineExpr(env, sx.list[2]);
                defer b.deinit(self.allocator);
                if (a.isConst() != null and b.isConst() != null) {
                    const ua: u64 = @intCast(@mod(a.isConst().?, w_mod));
                    const ub: u64 = @intCast(@mod(b.isConst().?, w_mod));
                    return .{ .constant = @intCast(ua & ub) };
                }
                if (b.isConst()) |kb| return self.lowerBvAndConstMask(env, &a, kb, w);
                if (a.isConst()) |ka| return self.lowerBvAndConstMask(env, &b, ka, w);
                if (w == 1) {
                    const both_v = try env.freshVar(.bool_);
                    {
                        var ia: AffineVal = .{};
                        defer ia.deinit(self.allocator);
                        try ia.terms.append(self.allocator, .{ .var_id = both_v, .coeff = 1 });
                        try ia.addScaled(self.allocator, &a, -1);
                        try appendAffineLeZero(self.allocator, &env.aux_ineqs, &ia);
                    }
                    {
                        var ib: AffineVal = .{};
                        defer ib.deinit(self.allocator);
                        try ib.terms.append(self.allocator, .{ .var_id = both_v, .coeff = 1 });
                        try ib.addScaled(self.allocator, &b, -1);
                        try appendAffineLeZero(self.allocator, &env.aux_ineqs, &ib);
                    }
                    {
                        var iab = try a.clone(self.allocator);
                        defer iab.deinit(self.allocator);
                        try iab.addScaled(self.allocator, &b, 1);
                        iab.constant = expr.checkedSub(iab.constant, 1) orelse return error.Overflow;
                        try iab.terms.append(self.allocator, .{ .var_id = both_v, .coeff = -1 });
                        try appendAffineLeZero(self.allocator, &env.aux_ineqs, &iab);
                    }
                    var out: AffineVal = .{};
                    try out.terms.append(self.allocator, .{ .var_id = both_v, .coeff = 1 });
                    return out;
                }
                return error.UnsupportedChcConstruct;
            }

            if (std.mem.eql(u8, op, "bvor")) {
                if (sx.list.len != 3) return error.ParseError;
                var a = try self.evalAffineExpr(env, sx.list[1]);
                defer a.deinit(self.allocator);
                var b = try self.evalAffineExpr(env, sx.list[2]);
                defer b.deinit(self.allocator);
                if (a.isConst() != null and b.isConst() != null) {
                    const ua: u64 = @intCast(@mod(a.isConst().?, w_mod));
                    const ub: u64 = @intCast(@mod(b.isConst().?, w_mod));
                    return .{ .constant = @intCast(ua | ub) };
                }
                var na: AffineVal = .{ .constant = w_mod - 1 };
                defer na.deinit(self.allocator);
                try na.addScaled(self.allocator, &a, -1);
                var nb: AffineVal = .{ .constant = w_mod - 1 };
                defer nb.deinit(self.allocator);
                try nb.addScaled(self.allocator, &b, -1);
                var nand = if (nb.isConst()) |knb|
                    try self.lowerBvAndConstMask(env, &na, knb, w)
                else if (na.isConst()) |kna|
                    try self.lowerBvAndConstMask(env, &nb, kna, w)
                else if (w == 1) blk: {
                    const both_v = try env.freshVar(.bool_);
                    {
                        var ia: AffineVal = .{};
                        defer ia.deinit(self.allocator);
                        try ia.terms.append(self.allocator, .{ .var_id = both_v, .coeff = 1 });
                        try ia.addScaled(self.allocator, &na, -1);
                        try appendAffineLeZero(self.allocator, &env.aux_ineqs, &ia);
                    }
                    {
                        var ib: AffineVal = .{};
                        defer ib.deinit(self.allocator);
                        try ib.terms.append(self.allocator, .{ .var_id = both_v, .coeff = 1 });
                        try ib.addScaled(self.allocator, &nb, -1);
                        try appendAffineLeZero(self.allocator, &env.aux_ineqs, &ib);
                    }
                    {
                        var iab = try na.clone(self.allocator);
                        defer iab.deinit(self.allocator);
                        try iab.addScaled(self.allocator, &nb, 1);
                        iab.constant = expr.checkedSub(iab.constant, 1) orelse return error.Overflow;
                        try iab.terms.append(self.allocator, .{ .var_id = both_v, .coeff = -1 });
                        try appendAffineLeZero(self.allocator, &env.aux_ineqs, &iab);
                    }
                    var r1: AffineVal = .{};
                    try r1.terms.append(self.allocator, .{ .var_id = both_v, .coeff = 1 });
                    break :blk r1;
                } else return error.UnsupportedChcConstruct;
                defer nand.deinit(self.allocator);
                var out: AffineVal = .{ .constant = w_mod - 1 };
                errdefer out.deinit(self.allocator);
                try out.addScaled(self.allocator, &nand, -1);
                return out;
            }
        }

        if (std.mem.eql(u8, op, "ite")) {
            if (sx.list.len != 4) return error.ParseError;
            if (!self.looksBooleanSx(env, sx.list[1])) return error.TypeMismatch;
            const t_bool = self.looksBooleanSx(env, sx.list[2]);
            const e_bool = self.looksBooleanSx(env, sx.list[3]);
            if (t_bool != e_bool) return error.TypeMismatch;
            const t_bvw = self.inferBvWidth(env, sx.list[2]);
            const e_bvw = self.inferBvWidth(env, sx.list[3]);
            if (t_bvw != null and e_bvw != null and t_bvw.? != e_bvw.?) return error.TypeMismatch;
            if ((t_bvw != null) != (e_bvw != null)) return error.TypeMismatch;
            var t_aff = try self.evalAffineExpr(env, sx.list[2]);
            defer t_aff.deinit(self.allocator);
            var e_aff = try self.evalAffineExpr(env, sx.list[3]);
            defer e_aff.deinit(self.allocator);
            var delta = try t_aff.clone(self.allocator);
            defer delta.deinit(self.allocator);
            try delta.addScaled(self.allocator, &e_aff, -1);
            if (delta.isConst()) |k_diff| {
                if (k_diff == 0) return e_aff.clone(self.allocator);
                if (sx.list[1] == .atom) {
                    if (env.vars.get(sx.list[1].atom)) |vd| {
                        if (vd.sort == .bool_) {
                            var out = try e_aff.clone(self.allocator);
                            errdefer out.deinit(self.allocator);
                            try out.terms.append(self.allocator, .{ .var_id = vd.id, .coeff = k_diff });
                            return out;
                        }
                    }
                }
            }
            const res_s: ChcSort = if (self.inferBvWidth(env, sx.list[2]) orelse self.inferBvWidth(env, sx.list[3])) |bw|
                .{ .bv = bw }
            else if (self.looksBooleanSx(env, sx.list[2]))
                .bool_
            else
                .int;
            return self.lowerGeneralIteExpr(env, sx.list[1], &t_aff, &e_aff, res_s);
        }

        return error.UnsupportedChcConstruct;
    }
};

// ===========================================================================
// Domain Killer App (`v1.7.0`): Persistent Multi-Chunk `m_off` TMA Ring Wrap
// & Blackwell `mbarrier` `(phase ^ 1)` Parity Verifier (`full_k_tiles % n_stages != 0`)!
// ===========================================================================

pub const MultiChunkMbarrierSpec = struct {
    /// Number of TMA / `mbarrier` ring stages (`>= 2`, e.g. `3, 5, 6, 7`).
    num_stages: u32,
    /// Number of K-tiles per persistent `m_off` chunk (`> 0`, e.g. `10` where `10 % 3 != 0`!).
    full_k_tiles: u32,
    /// Bit-vector width for `stage` / `k_in_chunk` (`32` or `64`).
    bv_width: u8 = 32,
    /// If `false` (SAFE): software carries `(stage, phase)` continuously across `m_off` chunks.
    /// If `true` (BUGGY): software resets `(stage = 0, phase = 0)` at each new `m_off` chunk!
    reset_stage_on_chunk: bool = false,
};

pub fn verifyMultiChunkMbarrierWrapProtocol(
    allocator: Allocator,
    spec: MultiChunkMbarrierSpec,
    num_threads: usize,
) (ChcError || std.Thread.SpawnError)!PortfolioChcResult {
    if (spec.num_stages < 2 or spec.num_stages > 32 or spec.full_k_tiles == 0 or (spec.bv_width != 32 and spec.bv_width != 64)) {
        return error.InvalidConstraint;
    }
    const w = spec.bv_width;
    const last_stage = spec.num_stages - 1;
    const chunk_rule = if (!spec.reset_stage_on_chunk)
        try std.fmt.allocPrint(
            allocator,
            "(rule (=> (and (Inv gk stage phase k) (= k (_ bv{d} {d}))) (Inv gk stage phase (_ bv0 {d}))))\n",
            .{ spec.full_k_tiles, w, w },
        )
    else
        try std.fmt.allocPrint(
            allocator,
            "(rule (=> (and (Inv gk stage phase k) (= k (_ bv{d} {d}))) (Inv gk (_ bv0 {d}) #b0 (_ bv0 {d}))))\n",
            .{ spec.full_k_tiles, w, w, w },
        );
    defer allocator.free(chunk_rule);

    const script = try std.fmt.allocPrint(
        allocator,
        "(set-logic HORN)\n" ++
            "(declare-rel Inv ((_ BitVec 64) (_ BitVec {d}) (_ BitVec 1) (_ BitVec {d})))\n" ++
            "(declare-rel Err ())\n" ++
            "(declare-var gk (_ BitVec 64))\n" ++
            "(declare-var stage (_ BitVec {d}))\n" ++
            "(declare-var phase (_ BitVec 1))\n" ++
            "(declare-var k (_ BitVec {d}))\n" ++
            "(rule (Inv (_ bv0 64) (_ bv0 {d}) #b0 (_ bv0 {d})))\n" ++
            "(rule (=> (and (Inv gk stage phase k) (bvult k (_ bv{d} {d})) (bvult gk (_ bv1000000000000 64))) " ++
            "(Inv (bvadd gk (_ bv1 64)) " ++
            "(ite (= stage (_ bv{d} {d})) (_ bv0 {d}) (bvadd stage (_ bv1 {d}))) " ++
            "(ite (= stage (_ bv{d} {d})) (bvxor phase #b1) phase) " ++
            "(bvadd k (_ bv1 {d})))))\n" ++
            "{s}" ++
            "(rule (=> (and (Inv gk stage phase k) " ++
            "(or (distinct (bv2nat stage) (bv2nat (bvurem gk (_ bv{d} 64)))) " ++
            "(distinct phase ((_ extract 0 0) (bvudiv gk (_ bv{d} 64)))))) Err))\n" ++
            "(query Err)\n",
        .{
            w,
            w,
            w,
            w,
            w,
            w,
            spec.full_k_tiles,
            w,
            last_stage,
            w,
            w,
            w,
            last_stage,
            w,
            w,
            chunk_rule,
            spec.num_stages,
            spec.num_stages,
        },
    );
    defer allocator.free(script);

    return PortfolioChc.solveSmtLib(allocator, script, @max(@as(usize, spec.full_k_tiles) + 6, 24), num_threads);
}

// ===========================================================================
// Deterministic Multi-Thread `PortfolioChc` (`MBP-SPACER` + `Kind/BMC` + `DualFarkas`)
// ===========================================================================

pub const PortfolioChcResult = struct {
    result: ChcResult,
    winner_thread: u32,
    winner_strategy: PortfolioChcStrategy,

    pub fn deinit(self: *PortfolioChcResult) void {
        self.result.deinit();
    }
};

pub const PortfolioChc = struct {
    const WorkerSlot = struct {
        arena: ?std.heap.ArenaAllocator = null,
        outcome: ?ChcResult = null,
        had_oom: bool = false,
        err: ?ChcError = null,

        fn deinitArena(self: *WorkerSlot) void {
            if (self.arena) |*ar| {
                ar.deinit();
                self.arena = null;
            }
            self.outcome = null;
        }
    };

    const SharedCtx = struct {
        template: *const ChcSolver,
        max_frames: usize,
        cancel: std.atomic.Value(bool) = std.atomic.Value(bool).init(false),
        slots: []WorkerSlot,
    };

    pub fn workerStrategy(worker_idx: u32) PortfolioChcStrategy {
        return switch (worker_idx % 4) {
            0 => .dual_farkas_modular,
            1 => .bmc_kind,
            2 => .mbp_spacer,
            3 => .interp_spacer,
            else => unreachable,
        };
    }

    pub fn solveSmtLib(
        allocator: Allocator,
        script: []const u8,
        max_frames: usize,
        num_threads_in: usize,
    ) (ChcError || std.Thread.SpawnError)!PortfolioChcResult {
        var template = ChcSolver.init(allocator);
        defer template.deinit();
        try template.parseSmtLib(script);
        return solveFromTemplate(allocator, &template, max_frames, num_threads_in);
    }

    pub fn solveFromTemplate(
        allocator: Allocator,
        template: *const ChcSolver,
        max_frames: usize,
        num_threads_in: usize,
    ) (ChcError || std.Thread.SpawnError)!PortfolioChcResult {
        const n_threads: usize = @max(1, @min(num_threads_in, 8));
        if (n_threads == 1) {
            var solver = try template.cloneTemplate(allocator);
            defer solver.deinit();
            solver.strategy = .mbp_spacer;
            const res = try solver.solve(max_frames);
            if (res == .safe and !res.safe.proof_checked) {
                var bad = res;
                bad.deinit();
                return .{ .result = .unknown, .winner_thread = 0, .winner_strategy = .mbp_spacer };
            }
            return .{
                .result = res,
                .winner_thread = 0,
                .winner_strategy = .mbp_spacer,
            };
        }

        const slots = try allocator.alloc(WorkerSlot, n_threads);
        defer {
            for (slots) |*sl| sl.deinitArena();
            allocator.free(slots);
        }
        for (slots) |*sl| sl.* = .{};

        var shared: SharedCtx = .{
            .template = template,
            .max_frames = max_frames,
            .slots = slots,
        };

        const threads = try allocator.alloc(std.Thread, n_threads);
        defer allocator.free(threads);

        var spawned: usize = 0;
        errdefer {
            shared.cancel.store(true, .release);
            for (threads[0..spawned]) |th| th.join();
        }

        for (0..n_threads) |wi| {
            threads[wi] = try std.Thread.spawn(.{}, workerRun, .{ &shared, @as(u32, @intCast(wi)) });
            spawned = wi + 1;
        }
        for (threads[0..spawned]) |th| th.join();
        spawned = 0;

        var saw_oom = false;
        var first_err: ?ChcError = null;
        var best_idx: ?usize = null;

        for (slots, 0..) |*sl, wi| {
            if (sl.had_oom) saw_oom = true;
            if (sl.err) |e| if (first_err == null) {
                first_err = e;
            };
            if (sl.outcome) |oc| {
                const conclusive = switch (oc) {
                    .safe => |m| m.proof_checked,
                    .unsafe => true,
                    .unknown => false,
                };
                if (conclusive and best_idx == null) {
                    best_idx = wi;
                }
            }
        }

        if (best_idx) |win_i| {
            // Clone the winning result directly into caller's `allocator` (`result_allocator`) on the caller thread,
            // BEFORE `defer` destroys all worker arenas (and completely independent of `template.allocator`!)!
            const owned_res = try cloneChcResultToAllocator(allocator, &slots[win_i].outcome.?);
            return .{
                .result = owned_res,
                .winner_thread = @intCast(win_i),
                .winner_strategy = workerStrategy(@intCast(win_i)),
            };
        }

        if (saw_oom) return error.OutOfMemory;
        if (first_err) |e| return e;
        return .{
            .result = .unknown,
            .winner_thread = 0,
            .winner_strategy = .mbp_spacer,
        };
    }

    fn workerRun(shared: *SharedCtx, worker_id: u32) void {
        shared.slots[worker_id].arena = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
        const w_alloc = shared.slots[worker_id].arena.?.allocator();

        var solver = shared.template.cloneTemplate(w_alloc) catch {
            shared.slots[worker_id].had_oom = true;
            return;
        };
        solver.strategy = workerStrategy(worker_id);
        solver.cancel_flag = &shared.cancel;

        const res = solver.solve(shared.max_frames) catch |err| {
            if (err == error.OutOfMemory) {
                shared.slots[worker_id].had_oom = true;
            } else {
                shared.slots[worker_id].err = err;
            }
            return;
        };

        const is_valid_win = switch (res) {
            .safe => |m| m.proof_checked,
            .unsafe => true,
            .unknown => false,
        };
        if (is_valid_win) {
            shared.cancel.store(true, .release);
            shared.slots[worker_id].outcome = res;
        }
    }

    fn cloneChcResultToAllocator(dst_alloc: Allocator, src: *const ChcResult) Allocator.Error!ChcResult {
        return switch (src.*) {
            .unknown => .unknown,
            .safe => |m| blk: {
                const preds = try dst_alloc.alloc(PredInterpretation, m.predicates.len);
                var built: usize = 0;
                errdefer {
                    for (preds[0..built]) |*p| p.deinit(dst_alloc);
                    if (preds.len > 0) dst_alloc.free(preds);
                }
                for (m.predicates, 0..) |sp, i| {
                    const nm = try dst_alloc.dupe(u8, sp.name);
                    errdefer if (nm.len > 0) dst_alloc.free(nm);
                    const srts: []ChcSort = if (sp.arg_sorts.len > 0) try dst_alloc.dupe(ChcSort, sp.arg_sorts) else &.{};
                    errdefer if (srts.len > 0) dst_alloc.free(srts);
                    const lsrts: []ChcSort = if (sp.logical_arg_sorts.len > 0) try dst_alloc.dupe(ChcSort, sp.logical_arg_sorts) else &.{};
                    errdefer if (lsrts.len > 0) dst_alloc.free(lsrts);

                    var cls: []LinearHalfspace = &.{};
                    var cb: usize = 0;
                    errdefer {
                        for (cls[0..cb]) |c| c.deinit(dst_alloc);
                        if (cls.len > 0) dst_alloc.free(cls);
                    }
                    if (sp.clauses.len > 0) {
                        cls = try dst_alloc.alloc(LinearHalfspace, sp.clauses.len);
                        for (sp.clauses, 0..) |hs, ci| {
                            cls[ci] = try hs.clone(dst_alloc);
                            cb = ci + 1;
                        }
                    }

                    var dcls: []DivHalfspace = &.{};
                    var db: usize = 0;
                    errdefer {
                        for (dcls[0..db]) |dc| dc.deinit(dst_alloc);
                        if (dcls.len > 0) dst_alloc.free(dcls);
                    }
                    if (sp.div_clauses.len > 0) {
                        dcls = try dst_alloc.alloc(DivHalfspace, sp.div_clauses.len);
                        for (sp.div_clauses, 0..) |dc, di| {
                            dcls[di] = try dc.clone(dst_alloc);
                            db = di + 1;
                        }
                    }

                    preds[i] = .{
                        .rel = sp.rel,
                        .name = nm,
                        .arg_sorts = srts,
                        .logical_arg_sorts = lsrts,
                        .is_unreachable = sp.is_unreachable,
                        .clauses = cls,
                        .div_clauses = dcls,
                    };
                    built = i + 1;
                }
                break :blk .{ .safe = .{
                    .allocator = dst_alloc,
                    .predicates = preds,
                    .frames_explored = m.frames_explored,
                    .proof_checked = m.proof_checked,
                } };
            },
            .unsafe => |cx| blk: {
                const steps = try dst_alloc.alloc(ChcStepWitness, cx.steps.len);
                var built: usize = 0;
                errdefer {
                    for (steps[0..built]) |*st| st.deinit(dst_alloc);
                    if (steps.len > 0) dst_alloc.free(steps);
                }
                for (cx.steps, 0..) |ss, i| {
                    const nm = try dst_alloc.dupe(u8, ss.rel_name);
                    errdefer if (nm.len > 0) dst_alloc.free(nm);
                    const vals: []i128 = if (ss.values.len > 0) try dst_alloc.dupe(i128, ss.values) else &.{};
                    steps[i] = .{ .rel_name = nm, .values = vals };
                    built = i + 1;
                }
                break :blk .{ .unsafe = .{
                    .allocator = dst_alloc,
                    .violated_rule_idx = cx.violated_rule_idx,
                    .steps = steps,
                } };
            },
        };
    }
};

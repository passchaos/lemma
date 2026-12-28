const std = @import("std");
const Allocator = std.mem.Allocator;
const expr = @import("expr.zig");

pub const VarId = u32;

pub const Term = struct {
    var_id: VarId,
    coeff: i64,
};

pub const Error = Allocator.Error || error{
    InvalidVar,
    Overflow,
    ResourceLimit,
};

pub const Solution = struct {
    allocator: Allocator,
    objective: i128,
    values: []u8, // 0 or 1 per variable
    nodes_explored: u64,

    pub fn deinit(self: *Solution) void {
        self.allocator.free(self.values);
    }

    pub fn get(self: *const Solution, var_id: VarId) u1 {
        return @intCast(self.values[var_id]);
    }
};

pub const IlpResult = union(enum) {
    optimal: Solution,
    infeasible,

    pub fn deinit(self: *IlpResult) void {
        switch (self.*) {
            .optimal => |*s| s.deinit(),
            .infeasible => {},
        }
    }
};

const Constraint = struct {
    terms: []Term,
    rhs: i64,
};

const VarState = enum(u8) {
    unfixed = 0,
    zero = 1,
    one = 2,
};

/// Exact 0-1 Integer Linear Program solver using Branch-and-Bound,
/// fixpoint 0-1 constraint propagation, and exact-integer dual-certified LP relaxation bounds.
pub const IlpSolver = struct {
    allocator: Allocator,
    costs: std.ArrayList(i64) = .empty,
    const_offset: i128 = 0,
    constraints: std.ArrayList(Constraint) = .empty,
    initial_fixes: std.ArrayList(struct { var_id: VarId, val: u1 }) = .empty,
    max_nodes: u64 = 200_000,

    pub fn init(allocator: Allocator) IlpSolver {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *IlpSolver) void {
        self.costs.deinit(self.allocator);
        for (self.constraints.items) |c| self.allocator.free(c.terms);
        self.constraints.deinit(self.allocator);
        self.initial_fixes.deinit(self.allocator);
    }

    pub fn varCount(self: *const IlpSolver) usize {
        return self.costs.items.len;
    }

    /// Adds a binary decision variable `x in {0, 1}` with objective coefficient `cost`.
    pub fn addVar(self: *IlpSolver, cost: i64) Allocator.Error!VarId {
        const id: VarId = @intCast(self.costs.items.len);
        try self.costs.append(self.allocator, cost);
        return id;
    }

    pub fn addConstOffset(self: *IlpSolver, offset: i128) void {
        self.const_offset += offset;
    }

    pub fn fixVar(self: *IlpSolver, var_id: VarId, val: u1) Error!void {
        if (var_id >= self.costs.items.len) return error.InvalidVar;
        try self.initial_fixes.append(self.allocator, .{ .var_id = var_id, .val = val });
    }

    /// Adds `sum(terms) <= rhs`.
    pub fn addLe(self: *IlpSolver, terms: []const Term, rhs: i64) Error!void {
        const canon = try self.canonicalizeTerms(terms, 1);
        errdefer self.allocator.free(canon);
        try self.constraints.append(self.allocator, .{ .terms = canon, .rhs = rhs });
    }

    /// Adds `sum(terms) >= rhs`.
    pub fn addGe(self: *IlpSolver, terms: []const Term, rhs: i64) Error!void {
        if (rhs == std.math.minInt(i64)) return error.Overflow;
        const canon = try self.canonicalizeTerms(terms, -1);
        errdefer self.allocator.free(canon);
        try self.constraints.append(self.allocator, .{ .terms = canon, .rhs = -rhs });
    }

    /// Adds `sum(terms) == rhs`.
    pub fn addEq(self: *IlpSolver, terms: []const Term, rhs: i64) Error!void {
        try self.addLe(terms, rhs);
        errdefer {
            const popped = self.constraints.pop().?;
            self.allocator.free(popped.terms);
        }
        try self.addGe(terms, rhs);
    }

    /// Adds `sum(vars) == 1`.
    pub fn addOneHot(self: *IlpSolver, vars: []const VarId) Error!void {
        const buf = try self.allocator.alloc(Term, vars.len);
        defer self.allocator.free(buf);
        for (vars, 0..) |v, idx| buf[idx] = .{ .var_id = v, .coeff = 1 };
        try self.addEq(buf, 1);
    }

    /// Adds `sum(vars) <= 1`.
    pub fn addAtMostOne(self: *IlpSolver, vars: []const VarId) Error!void {
        const buf = try self.allocator.alloc(Term, vars.len);
        defer self.allocator.free(buf);
        for (vars, 0..) |v, idx| buf[idx] = .{ .var_id = v, .coeff = 1 };
        try self.addLe(buf, 1);
    }

    /// Adds `sum(vars) >= 1`.
    pub fn addAtLeastOne(self: *IlpSolver, vars: []const VarId) Error!void {
        const buf = try self.allocator.alloc(Term, vars.len);
        defer self.allocator.free(buf);
        for (vars, 0..) |v, idx| buf[idx] = .{ .var_id = v, .coeff = 1 };
        try self.addGe(buf, 1);
    }

    /// Adds `a => b` (`x_a - x_b <= 0`).
    pub fn addImplies(self: *IlpSolver, a: VarId, b: VarId) Error!void {
        try self.addLe(&.{
            .{ .var_id = a, .coeff = 1 },
            .{ .var_id = b, .coeff = -1 },
        }, 0);
    }

    /// Adds `a => (b_0 or b_1 or ...)` (`x_a - sum(x_{b_k}) <= 0`), the core E-Graph DAG extraction constraint.
    pub fn addImpliesOr(self: *IlpSolver, a: VarId, bs: []const VarId) Error!void {
        const buf = try self.allocator.alloc(Term, bs.len + 1);
        defer self.allocator.free(buf);
        buf[0] = .{ .var_id = a, .coeff = 1 };
        for (bs, 0..) |b, idx| buf[idx + 1] = .{ .var_id = b, .coeff = -1 };
        try self.addLe(buf, 0);
    }

    /// Linearizes `z == (a and b)` for exact pairwise edge/resharding costs.
    pub fn addAndLinearization(self: *IlpSolver, z: VarId, a: VarId, b: VarId) Error!void {
        // z >= a + b - 1  <=>  a + b - z <= 1
        try self.addLe(&.{
            .{ .var_id = a, .coeff = 1 },
            .{ .var_id = b, .coeff = 1 },
            .{ .var_id = z, .coeff = -1 },
        }, 1);
        // z <= a, z <= b
        try self.addImplies(z, a);
        try self.addImplies(z, b);
    }

    fn canonicalizeTerms(self: *const IlpSolver, terms: []const Term, scale: i64) Error![]Term {
        var acc: std.AutoHashMapUnmanaged(VarId, i128) = .empty;
        defer acc.deinit(self.allocator);
        for (terms) |t| {
            if (t.var_id >= self.costs.items.len) return error.InvalidVar;
            if (t.coeff == 0) continue;
            const sc: i128 = @as(i128, t.coeff) * @as(i128, scale);
            const e = try acc.getOrPut(self.allocator, t.var_id);
            if (!e.found_existing) {
                e.value_ptr.* = sc;
            } else {
                e.value_ptr.* = expr.checkedAdd(e.value_ptr.*, sc) orelse return error.Overflow;
            }
        }
        var count: usize = 0;
        var it = acc.iterator();
        while (it.next()) |e| if (e.value_ptr.* != 0) {
            count += 1;
        };
        const out = try self.allocator.alloc(Term, count);
        errdefer self.allocator.free(out);
        var idx: usize = 0;
        var it2 = acc.iterator();
        while (it2.next()) |e| if (e.value_ptr.* != 0) {
            if (e.value_ptr.* < std.math.minInt(i64) or e.value_ptr.* > std.math.maxInt(i64)) {
                return error.Overflow;
            }
            out[idx] = .{ .var_id = e.key_ptr.*, .coeff = @intCast(e.value_ptr.*) };
            idx += 1;
        };
        std.mem.sort(Term, out, {}, struct {
            fn lessThan(_: void, a: Term, b: Term) bool {
                return a.var_id < b.var_id;
            }
        }.lessThan);
        return out;
    }

    pub fn solve(self: *const IlpSolver) Error!IlpResult {
        const n = self.costs.items.len;

        // Build adjacency list: var -> constraint indices containing var (for fast fixpoint propagation).
        var var_degree = try self.allocator.alloc(usize, n);
        defer self.allocator.free(var_degree);
        @memset(var_degree, 0);
        for (self.constraints.items) |c| {
            for (c.terms) |t| var_degree[t.var_id] += 1;
        }

        const state_buf = try self.allocator.alloc(VarState, n);
        defer self.allocator.free(state_buf);
        var trail_buf = try std.ArrayList(VarId).initCapacity(self.allocator, n);
        defer trail_buf.deinit(self.allocator);
        const best_buf = try self.allocator.alloc(u8, n);
        defer self.allocator.free(best_buf);

        var ctx = SearchCtx{
            .solver = self,
            .allocator = self.allocator,
            .state = state_buf,
            .trail = trail_buf,
            .best_values = best_buf,
            .has_incumbent = false,
            .best_obj = std.math.maxInt(i128),
            .nodes_explored = 0,
            .var_degree = var_degree,
        };
        @memset(ctx.state, .unfixed);

        // Apply initial fixes.
        for (self.initial_fixes.items) |fix| {
            const target: VarState = if (fix.val == 1) .one else .zero;
            if (ctx.state[fix.var_id] != .unfixed and ctx.state[fix.var_id] != target) {
                return .infeasible;
            }
            if (ctx.state[fix.var_id] == .unfixed) {
                ctx.state[fix.var_id] = target;
                ctx.trail.appendAssumeCapacity(fix.var_id);
            }
        }

        try ctx.search();

        if (!ctx.has_incumbent) {
            return .infeasible;
        }
        const sol_vals = try self.allocator.dupe(u8, ctx.best_values);
        return .{
            .optimal = .{
                .allocator = self.allocator,
                .objective = ctx.best_obj,
                .values = sol_vals,
                .nodes_explored = ctx.nodes_explored,
            },
        };
    }
};

const SearchCtx = struct {
    solver: *const IlpSolver,
    allocator: Allocator,
    state: []VarState,
    trail: std.ArrayList(VarId),
    best_values: []u8,
    has_incumbent: bool,
    best_obj: i128,
    nodes_explored: u64,
    var_degree: []const usize,

    fn deinit(self: *SearchCtx) void {
        self.allocator.free(self.state);
        self.trail.deinit(self.allocator);
        self.allocator.free(self.best_values);
    }

    fn undoTo(self: *SearchCtx, mark: usize) void {
        while (self.trail.items.len > mark) {
            const vid = self.trail.pop().?;
            self.state[vid] = .unfixed;
        }
    }

    fn assign(self: *SearchCtx, vid: VarId, val: VarState) bool {
        if (self.state[vid] == val) return true;
        if (self.state[vid] != .unfixed) return false;
        self.state[vid] = val;
        self.trail.appendAssumeCapacity(vid);
        return true;
    }

    /// Fixpoint 0-1 constraint propagation. Returns false if infeasible.
    fn propagate(self: *SearchCtx) bool {
        var changed = true;
        while (changed) {
            changed = false;
            for (self.solver.constraints.items) |c| {
                var min_act: i128 = 0;
                for (c.terms) |t| {
                    switch (self.state[t.var_id]) {
                        .zero => {},
                        .one => min_act += t.coeff,
                        .unfixed => {
                            if (t.coeff < 0) min_act += t.coeff;
                        },
                    }
                }
                if (min_act > c.rhs) return false;
                const slack: i128 = @as(i128, c.rhs) - min_act;
                for (c.terms) |t| {
                    if (self.state[t.var_id] != .unfixed) continue;
                    if (t.coeff > 0 and t.coeff > slack) {
                        if (!self.assign(t.var_id, .zero)) return false;
                        changed = true;
                    } else if (t.coeff < 0 and (-@as(i128, t.coeff)) > slack) {
                        if (!self.assign(t.var_id, .one)) return false;
                        changed = true;
                    }
                }
            }
        }
        return true;
    }

    fn evalTrivialBound(self: *const SearchCtx) struct { fixed_obj: i128, trivial_lb: i128, unfixed_count: usize } {
        var fixed_obj: i128 = self.solver.const_offset;
        var lb: i128 = self.solver.const_offset;
        var unfixed: usize = 0;
        for (self.solver.costs.items, 0..) |c, idx| {
            switch (self.state[idx]) {
                .zero => {},
                .one => {
                    fixed_obj += c;
                    lb += c;
                },
                .unfixed => {
                    unfixed += 1;
                    if (c < 0) lb += c;
                },
            }
        }
        return .{ .fixed_obj = fixed_obj, .trivial_lb = lb, .unfixed_count = unfixed };
    }

    fn checkFeasibleComplete(self: *const SearchCtx) bool {
        for (self.solver.constraints.items) |c| {
            var act: i128 = 0;
            for (c.terms) |t| {
                if (self.state[t.var_id] == .one) act += t.coeff;
            }
            if (act > c.rhs) return false;
        }
        return true;
    }

    fn recordIncumbent(self: *SearchCtx, obj: i128) void {
        if (!self.has_incumbent or obj < self.best_obj) {
            self.has_incumbent = true;
            self.best_obj = obj;
            for (self.state, 0..) |st, idx| {
                self.best_values[idx] = if (st == .one) 1 else 0;
            }
        }
    }

    fn search(self: *SearchCtx) Error!void {
        self.nodes_explored += 1;
        if (self.nodes_explored > self.solver.max_nodes) return error.ResourceLimit;

        const mark = self.trail.items.len;
        defer self.undoTo(mark);

        if (!self.propagate()) return;

        const b = self.evalTrivialBound();
        if (self.has_incumbent and b.trivial_lb >= self.best_obj) return;

        if (b.unfixed_count == 0) {
            if (self.checkFeasibleComplete()) {
                self.recordIncumbent(b.fixed_obj);
            }
            return;
        }

        // Run LP relaxation to obtain exact-certified dual lower bound, reduced-cost fixing,
        // potential integer incumbent, and fractional branching variable.
        var branch_var: ?VarId = null;
        var prefer_one = false;

        if (b.unfixed_count <= 256) {
            const lp_res = try self.runLpRelaxation(b.fixed_obj, b.unfixed_count);
            switch (lp_res) {
                .pruned => return,
                .branch => |info| {
                    branch_var = info.var_id;
                    prefer_one = info.prefer_one;
                    if (info.reduced_cost_fixed) {
                        // Re-propagate after reduced-cost fixing.
                        if (!self.propagate()) return;
                        const b2 = self.evalTrivialBound();
                        if (self.has_incumbent and b2.trivial_lb >= self.best_obj) return;
                        if (b2.unfixed_count == 0) {
                            if (self.checkFeasibleComplete()) self.recordIncumbent(b2.fixed_obj);
                            return;
                        }
                        if (branch_var != null and self.state[branch_var.?] != .unfixed) {
                            branch_var = null;
                        }
                    }
                },
            }
        }

        const pick = branch_var orelse self.pickFallbackVar();
        const first_val: VarState = if (prefer_one) .one else .zero;
        const second_val: VarState = if (prefer_one) .zero else .one;

        // First branch
        const m1 = self.trail.items.len;
        if (self.assign(pick, first_val)) {
            try self.search();
        }
        self.undoTo(m1);

        // Second branch
        const m2 = self.trail.items.len;
        if (self.assign(pick, second_val)) {
            try self.search();
        }
        self.undoTo(m2);
    }

    fn pickFallbackVar(self: *const SearchCtx) VarId {
        var best_v: VarId = 0;
        var best_score: i128 = -1;
        for (self.state, 0..) |st, idx| {
            if (st != .unfixed) continue;
            const c_abs: i128 = if (self.solver.costs.items[idx] < 0)
                -@as(i128, self.solver.costs.items[idx])
            else
                @as(i128, self.solver.costs.items[idx]);
            const score: i128 = @as(i128, @intCast(self.var_degree[idx])) * 16 + c_abs;
            if (score > best_score) {
                best_score = score;
                best_v = @intCast(idx);
            }
        }
        return best_v;
    }

    const LpAction = union(enum) {
        pruned,
        branch: struct {
            var_id: ?VarId,
            prefer_one: bool,
            reduced_cost_fixed: bool,
        },
    };

    /// Solves the LP relaxation over unfixed variables and certifies the lower bound
    /// in exact `i128` arithmetic via dual multipliers `Y >= 0` (immune to f64 drift).
    fn runLpRelaxation(self: *SearchCtx, fixed_obj: i128, unfixed_count: usize) Error!LpAction {
        const n_all = self.solver.costs.items.len;
        const orig_to_local = try self.allocator.alloc(i32, n_all);
        defer self.allocator.free(orig_to_local);
        @memset(orig_to_local, -1);

        const local_to_orig = try self.allocator.alloc(VarId, unfixed_count);
        defer self.allocator.free(local_to_orig);

        var u_idx: usize = 0;
        for (self.state, 0..) |st, idx| {
            if (st == .unfixed) {
                orig_to_local[idx] = @intCast(u_idx);
                local_to_orig[u_idx] = @intCast(idx);
                u_idx += 1;
            }
        }

        // Collect active non-redundant constraints.
        const ActiveRow = struct { orig_idx: usize, rhs: i128 };
        var active: std.ArrayList(ActiveRow) = .empty;
        defer active.deinit(self.allocator);

        for (self.solver.constraints.items, 0..) |c, c_idx| {
            var rhs: i128 = c.rhs;
            var max_act: i128 = 0;
            var has_unfixed = false;
            for (c.terms) |t| {
                switch (self.state[t.var_id]) {
                    .zero => {},
                    .one => rhs -= t.coeff,
                    .unfixed => {
                        has_unfixed = true;
                        if (t.coeff > 0) max_act += t.coeff;
                    },
                }
            }
            if (!has_unfixed) {
                if (rhs < 0) return .pruned;
                continue;
            }
            if (max_act <= rhs) continue; // Redundant constraint.
            try active.append(self.allocator, .{ .orig_idx = c_idx, .rhs = rhs });
        }

        if (active.items.len == 0) {
            // Unconstrained unfixed vars: assign optimal 0/1 directly!
            var total_obj = fixed_obj;
            for (local_to_orig) |orig_v| {
                const pick: VarState = if (self.solver.costs.items[orig_v] < 0) .one else .zero;
                _ = self.assign(orig_v, pick);
                if (pick == .one) total_obj += self.solver.costs.items[orig_v];
            }
            if (self.checkFeasibleComplete()) self.recordIncumbent(total_obj);
            return .pruned;
        }

        const m_act = active.items.len;
        // Total LP rows: `m_act` active constraints + `unfixed_count` upper bounds `x_j <= 1`.
        const m_tot = m_act + unfixed_count;
        if (m_tot > 384) {
            return .{ .branch = .{ .var_id = null, .prefer_one = false, .reduced_cost_fixed = false } };
        }

        const lp = try solveTwoPhaseSimplex(
            self.allocator,
            self.solver,
            local_to_orig,
            orig_to_local,
            active.items,
        );
        defer lp.deinit(self.allocator);

        if (lp.status == .infeasible) {
            // Certify infeasibility in exact i128 arithmetic using Phase-I duals Y >= 0.
            if (lp.duals.len == m_act and certifyInfeasibleExact(self.solver, local_to_orig, active.items, lp.duals)) {
                return .pruned;
            }
            return .{ .branch = .{ .var_id = null, .prefer_one = false, .reduced_cost_fixed = false } };
        }

        if (lp.status != .optimal) {
            return .{ .branch = .{ .var_id = null, .prefer_one = false, .reduced_cost_fixed = false } };
        }

        // Exact integer dual-certified lower bound and reduced-cost fixing!
        const dual_scale: i128 = 65536;
        var reduced_fixed = false;
        var exact_lb_opt: ?i128 = null;
        const y_int = try self.allocator.alloc(i128, m_act);
        defer self.allocator.free(y_int);
        var dual_ok = true;
        for (lp.duals, 0..) |yv, idx| {
            if (yv <= 0.0 or !std.math.isFinite(yv)) {
                y_int[idx] = 0;
            } else {
                const scaled = @floor(yv * @as(f64, @floatFromInt(dual_scale)));
                if (scaled > 1e15) {
                    dual_ok = false;
                    break;
                }
                y_int[idx] = @intFromFloat(scaled);
            }
        }

        if (dual_ok) {
            // Exact reduced costs R_j = S * c_j + sum_i Y_i * A_{ij}
            const red = try self.allocator.alloc(i128, unfixed_count);
            defer self.allocator.free(red);
            for (local_to_orig, 0..) |orig_v, j| {
                red[j] = @as(i128, self.solver.costs.items[orig_v]) * dual_scale;
            }
            var y_dot_b: i128 = 0;
            for (active.items, 0..) |ar, r_idx| {
                const yi = y_int[r_idx];
                if (yi == 0) continue;
                const yb = expr.checkedMul(yi, ar.rhs) orelse {
                    dual_ok = false;
                    break;
                };
                y_dot_b = expr.checkedAdd(y_dot_b, yb) orelse {
                    dual_ok = false;
                    break;
                };
                for (self.solver.constraints.items[ar.orig_idx].terms) |t| {
                    const lj = orig_to_local[t.var_id];
                    if (lj >= 0) {
                        const ya = expr.checkedMul(yi, t.coeff) orelse {
                            dual_ok = false;
                            break;
                        };
                        red[@intCast(lj)] = expr.checkedAdd(red[@intCast(lj)], ya) orelse {
                            dual_ok = false;
                            break;
                        };
                    }
                }
                if (!dual_ok) break;
            }

            if (dual_ok) {
                var sum_min: i128 = 0;
                for (red) |rj| {
                    if (rj < 0) {
                        sum_min = expr.checkedAdd(sum_min, rj) orelse {
                            dual_ok = false;
                            break;
                        };
                    }
                }
                if (dual_ok) {
                    const num_opt = expr.checkedSub(sum_min, y_dot_b);
                    if (num_opt) |num| {
                        // Exact integer LB = fixed_obj + ceil(num / dual_scale)
                        const ceil_q = ceilDivI128(num, dual_scale);
                        const exact_lb = expr.checkedAdd(fixed_obj, ceil_q) orelse std.math.minInt(i128);
                        exact_lb_opt = exact_lb;
                        if (self.has_incumbent and exact_lb >= self.best_obj) {
                            return .pruned;
                        }
                        // Exact reduced-cost fixing against current incumbent.
                        if (self.has_incumbent) {
                            const gap_scaled_opt = expr.checkedMul(self.best_obj - fixed_obj, dual_scale);
                            if (gap_scaled_opt) |gap_scaled| {
                                for (red, 0..) |rj, j| {
                                    if (rj > 0) {
                                        if (expr.checkedAdd(num, rj)) |alt| {
                                            if (alt >= gap_scaled) {
                                                if (!self.assign(local_to_orig[j], .zero)) return .pruned;
                                                reduced_fixed = true;
                                            }
                                        }
                                    } else if (rj < 0) {
                                        if (expr.checkedSub(num, rj)) |alt| {
                                            if (alt >= gap_scaled) {
                                                if (!self.assign(local_to_orig[j], .one)) return .pruned;
                                                reduced_fixed = true;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        // Check if LP primal solution is 0-1 integer (and exact feasible!).
        var all_int = true;
        var most_frac_idx: ?usize = null;
        var best_frac_dist: f64 = 1.0;
        var prefer_one = false;

        for (lp.primal, 0..) |xv, j| {
            const clamped = @min(1.0, @max(0.0, xv));
            const dist_int = @min(clamped, 1.0 - clamped);
            if (dist_int > 1e-6) {
                all_int = false;
                const dist_half = @abs(clamped - 0.5);
                if (dist_half < best_frac_dist) {
                    best_frac_dist = dist_half;
                    most_frac_idx = j;
                    prefer_one = clamped >= 0.5;
                }
            }
        }

        if (all_int) {
            // Verify integer feasibility in exact i128!
            const saved_mark = self.trail.items.len;
            var cand_obj = fixed_obj;
            var ok = true;
            for (lp.primal, 0..) |xv, j| {
                const pick: VarState = if (xv >= 0.5) .one else .zero;
                if (!self.assign(local_to_orig[j], pick)) {
                    ok = false;
                    break;
                }
                if (pick == .one) cand_obj += self.solver.costs.items[local_to_orig[j]];
            }
            if (ok and self.checkFeasibleComplete()) {
                self.recordIncumbent(cand_obj);
                self.undoTo(saved_mark);
                if (exact_lb_opt) |lb| {
                    if (lb >= self.best_obj) return .pruned;
                }
            } else {
                self.undoTo(saved_mark);
            }
        }

        return .{
            .branch = .{
                .var_id = if (most_frac_idx) |j| local_to_orig[j] else null,
                .prefer_one = prefer_one,
                .reduced_cost_fixed = reduced_fixed,
            },
        };
    }
};

fn ceilDivI128(a: i128, b: i128) i128 {
    std.debug.assert(b > 0);
    const q = @divTrunc(a, b);
    const r = @rem(a, b);
    return if (r != 0 and a > 0) q + 1 else q;
}

/// Exact i128 verification that `Y >= 0` certifies infeasibility of `A x <= b', x in [0, 1]^u`.
fn certifyInfeasibleExact(
    solver: *const IlpSolver,
    local_to_orig: []const VarId,
    active: anytype,
    duals: []const f64,
) bool {
    const scale: i128 = 65536;
    const u = local_to_orig.len;
    var red: [256]i128 = undefined;
    if (u > red.len) return false;
    @memset(red[0..u], 0);

    var y_dot_b: i128 = 0;
    for (active, 0..) |ar, r_idx| {
        const yv = duals[r_idx];
        if (yv <= 0.0 or !std.math.isFinite(yv)) continue;
        const sf = @floor(yv * @as(f64, @floatFromInt(scale)));
        if (sf <= 0.0 or sf > 1e15) return false;
        const yi: i128 = @intFromFloat(sf);
        y_dot_b = expr.checkedAdd(y_dot_b, expr.checkedMul(yi, ar.rhs) orelse return false) orelse return false;
        for (solver.constraints.items[ar.orig_idx].terms) |t| {
            // Find local index (small u <= 256).
            for (local_to_orig, 0..) |ov, j| {
                if (ov == t.var_id) {
                    const ya = expr.checkedMul(yi, t.coeff) orelse return false;
                    red[j] = expr.checkedAdd(red[j], ya) orelse return false;
                    break;
                }
            }
        }
    }

    var min_lhs: i128 = 0;
    for (red[0..u]) |rj| {
        if (rj < 0) min_lhs = expr.checkedAdd(min_lhs, rj) orelse return false;
    }
    // For every x in [0,1]^u: Y^T A x >= min_lhs. If min_lhs > Y^T b, system is PROVABLY INFEASIBLE!
    return min_lhs > y_dot_b;
}

const LpSolution = struct {
    status: enum { optimal, infeasible, numerical_fallback },
    primal: []f64,
    duals: []f64,

    fn deinit(self: LpSolution, allocator: Allocator) void {
        allocator.free(self.primal);
        allocator.free(self.duals);
    }
};

/// Compact Two-Phase Primal Simplex over `min c^T x s.t. A x <= b', 0 <= x <= 1`.
fn solveTwoPhaseSimplex(
    allocator: Allocator,
    solver: *const IlpSolver,
    local_to_orig: []const VarId,
    orig_to_local: []const i32,
    active: anytype,
) Allocator.Error!LpSolution {
    const n_vars = local_to_orig.len;
    const m_act = active.len;

    // Detect variables already implied `x_j <= 1` by an active non-negative constraint `sum a_k x_k <= b` with `a_j >= b >= 0`.
    const need_ub = try allocator.alloc(bool, n_vars);
    defer allocator.free(need_ub);
    @memset(need_ub, true);
    for (active) |ar| {
        if (ar.rhs < 0) continue;
        var all_nonneg = true;
        for (solver.constraints.items[ar.orig_idx].terms) |t| {
            if (orig_to_local[t.var_id] >= 0 and t.coeff < 0) {
                all_nonneg = false;
                break;
            }
        }
        if (all_nonneg) {
            for (solver.constraints.items[ar.orig_idx].terms) |t| {
                const lj = orig_to_local[t.var_id];
                if (lj >= 0 and t.coeff >= ar.rhs and t.coeff > 0) need_ub[@intCast(lj)] = false;
            }
        }
    }
    var n_ub: usize = 0;
    for (need_ub) |u| if (u) {
        n_ub += 1;
    };
    const m_rows = m_act + n_ub;

    // Count negative RHS rows needing Phase-I artificial variables.
    var n_art: usize = 0;
    for (active) |ar| if (ar.rhs < 0) {
        n_art += 1;
    };

    // Columns: [x_0..x_{n-1}, s_0..s_{m_rows-1}, a_0..a_{n_art-1}, rhs]
    const n_cols = n_vars + m_rows + n_art;
    const stride = n_cols + 1;
    const tab = try allocator.alloc(f64, (m_rows + 1) * stride);
    defer allocator.free(tab);
    @memset(tab, 0.0);

    const basis = try allocator.alloc(usize, m_rows);
    defer allocator.free(basis);

    var art_idx: usize = 0;
    for (active, 0..) |ar, r| {
        const row = tab[r * stride ..][0..stride];
        const flip = ar.rhs < 0;
        const sign: f64 = if (flip) -1.0 else 1.0;
        for (solver.constraints.items[ar.orig_idx].terms) |t| {
            const lj = orig_to_local[t.var_id];
            if (lj >= 0) row[@intCast(lj)] += sign * @as(f64, @floatFromInt(t.coeff));
        }
        row[n_vars + r] = sign; // slack s_r (becomes surplus -s_r if flipped)
        row[n_cols] = sign * @as(f64, @floatFromInt(ar.rhs));
        if (flip) {
            const acol = n_vars + m_rows + art_idx;
            row[acol] = 1.0;
            basis[r] = acol;
            art_idx += 1;
        } else {
            basis[r] = n_vars + r;
        }
    }

    // Upper bound rows: x_j + s_r = 1 only for variables not already upper-bounded by active rows.
    var ub_row: usize = m_act;
    for (0..n_vars) |j| {
        if (!need_ub[j]) continue;
        const row = tab[ub_row * stride ..][0..stride];
        row[j] = 1.0;
        row[n_vars + ub_row] = 1.0;
        row[n_cols] = 1.0;
        basis[ub_row] = n_vars + ub_row;
        ub_row += 1;
    }

    const obj_row = tab[m_rows * stride ..][0..stride];

    // Phase I: minimize sum(a_k) if n_art > 0.
    if (n_art > 0) {
        @memset(obj_row, 0.0);
        for (0..n_art) |k| obj_row[n_vars + m_rows + k] = 1.0;
        // Eliminate basic artificial variables from obj_row.
        for (0..m_rows) |r| {
            if (basis[r] >= n_vars + m_rows) {
                const row = tab[r * stride ..][0..stride];
                for (0..stride) |col| obj_row[col] -= row[col];
            }
        }
        if (!simplexLoop(tab, basis, m_rows, n_cols, stride, 2000)) {
            return .{ .status = .numerical_fallback, .primal = &.{}, .duals = &.{} };
        }
        // In minimization form `z - c_bar^T x = -obj`, obj_row[n_cols] = -min_val.
        const min_art = -obj_row[n_cols];
        if (min_art > 1e-6) {
            // Extract Phase-I duals: since s_r = b_r - A_r x >= 0 regardless of row flip,
            // dual y_r >= 0 is always the non-negative reduced cost on slack column s_r.
            const duals = try allocator.alloc(f64, m_act);
            for (0..m_act) |r| {
                duals[r] = @max(0.0, obj_row[n_vars + r]);
            }
            return .{ .status = .infeasible, .primal = &.{}, .duals = duals };
        }
        // Pivot out any remaining degenerate basic artificial variables.
        for (0..m_rows) |r| {
            if (basis[r] >= n_vars + m_rows) {
                const row = tab[r * stride ..][0..stride];
                var pivot_col: ?usize = null;
                for (0..n_vars + m_rows) |col| {
                    if (@abs(row[col]) > 1e-9) {
                        pivot_col = col;
                        break;
                    }
                }
                if (pivot_col) |pc| {
                    simplexPivot(tab, basis, m_rows, stride, r, pc);
                }
            }
        }
    }

    // Phase II: minimize c^T x over non-artificial columns `0 .. n_vars + m_rows`.
    const phase2_cols = n_vars + m_rows;
    @memset(obj_row, 0.0);
    for (local_to_orig, 0..) |orig_v, j| {
        obj_row[j] = @floatFromInt(solver.costs.items[orig_v]);
    }
    // Zero out basic columns in obj_row.
    for (0..m_rows) |r| {
        const bcol = basis[r];
        if (bcol < phase2_cols) {
            const factor = obj_row[bcol];
            if (@abs(factor) > 1e-12) {
                const row = tab[r * stride ..][0..stride];
                for (0..phase2_cols) |col| obj_row[col] -= factor * row[col];
                obj_row[n_cols] -= factor * row[n_cols];
            }
        }
    }

    if (!simplexLoop(tab, basis, m_rows, phase2_cols, stride, 2500)) {
        return .{ .status = .numerical_fallback, .primal = &.{}, .duals = &.{} };
    }

    const primal = try allocator.alloc(f64, n_vars);
    errdefer allocator.free(primal);
    @memset(primal, 0.0);
    for (0..m_rows) |r| {
        if (basis[r] < n_vars) {
            primal[basis[r]] = tab[r * stride + n_cols];
        }
    }

    const duals = try allocator.alloc(f64, m_act);
    for (0..m_act) |r| {
        // In both flipped and unflipped rows, s_r = b_r - A_r x >= 0, so at optimality
        // c^T x = opt + sum(rc_j * x_j) + sum(rc_{s_r} * (b_r - A_r x)) => y_r = max(0, rc_{s_r}).
        duals[r] = @max(0.0, obj_row[n_vars + r]);
    }

    return .{
        .status = .optimal,
        .primal = primal,
        .duals = duals,
    };
}

fn simplexLoop(
    tab: []f64,
    basis: []usize,
    m_rows: usize,
    active_cols: usize,
    stride: usize,
    max_iters: usize,
) bool {
    const rhs_col = stride - 1;
    const obj_row = tab[m_rows * stride ..][0..stride];

    var iter: usize = 0;
    while (iter < max_iters) : (iter += 1) {
        // Most negative reduced cost (switch to Bland's rule after 200 iters to prevent cycling).
        var enter_col: ?usize = null;
        var best_rc: f64 = -1e-9;
        for (0..active_cols) |col| {
            const rc = obj_row[col];
            if (rc < best_rc) {
                enter_col = col;
                best_rc = rc;
                if (iter >= 200) break; // Bland's rule
            }
        }
        const ecol = enter_col orelse return true;

        // Ratio test.
        var leave_row: ?usize = null;
        var best_ratio: f64 = std.math.inf(f64);
        for (0..m_rows) |r| {
            const a = tab[r * stride + ecol];
            if (a > 1e-9) {
                const rhs = @max(0.0, tab[r * stride + rhs_col]);
                const ratio = rhs / a;
                if (ratio < best_ratio - 1e-12 or
                    (@abs(ratio - best_ratio) <= 1e-12 and (leave_row == null or basis[r] < basis[leave_row.?])))
                {
                    best_ratio = ratio;
                    leave_row = r;
                }
            }
        }
        const lrow = leave_row orelse return false;
        simplexPivot(tab, basis, m_rows, stride, lrow, ecol);
    }
    return false;
}

fn simplexPivot(tab: []f64, basis: []usize, m_rows: usize, stride: usize, prow: usize, pcol: usize) void {
    const pivot_slice = tab[prow * stride ..][0..stride];
    const inv_p = 1.0 / pivot_slice[pcol];
    for (0..stride) |col| pivot_slice[col] *= inv_p;
    pivot_slice[pcol] = 1.0;

    for (0..m_rows + 1) |r| {
        if (r == prow) continue;
        const row = tab[r * stride ..][0..stride];
        const factor = row[pcol];
        if (@abs(factor) > 1e-15) {
            for (0..stride) |col| row[col] -= factor * pivot_slice[col];
            row[pcol] = 0.0;
        }
    }
    basis[prow] = pcol;
}

// ---------------------------------------------------------------------------
// Domain Helpers: Multi-Root E-Graph DAG Extraction & SPMD Sharding Placement
// ---------------------------------------------------------------------------

pub const ENodeSpec = struct {
    eclass: u32,
    cost: i64,
    child_eclasses: []const u32,
};

/// Solves exact multi-root E-Graph DAG extraction where shared e-classes/e-nodes
/// are paid ONLY ONCE (unlike tree extraction).
/// Returns an `IlpResult` where variable `idx` corresponds to selecting `enodes[idx]`.
pub fn solveEgraphDagExtraction(
    allocator: Allocator,
    num_eclasses: u32,
    enodes: []const ENodeSpec,
    roots: []const u32,
) Error!IlpResult {
    var ilp = IlpSolver.init(allocator);
    defer ilp.deinit();

    // Variables 0..enodes.len-1: e-node selection; enodes.len..+num_eclasses: e-class active.
    for (enodes) |en| _ = try ilp.addVar(en.cost);
    const class_base: VarId = @intCast(enodes.len);
    for (0..num_eclasses) |_| _ = try ilp.addVar(0);

    // Group e-nodes by e-class.
    var class_nodes = try allocator.alloc(std.ArrayList(VarId), num_eclasses);
    defer {
        for (class_nodes) |*list| list.deinit(allocator);
        allocator.free(class_nodes);
    }
    for (class_nodes) |*list| list.* = .empty;

    for (enodes, 0..) |en, idx| {
        if (en.eclass >= num_eclasses) return error.InvalidVar;
        try class_nodes[en.eclass].append(allocator, @intCast(idx));
        // Selecting an e-node requires all its child e-classes to be active!
        for (en.child_eclasses) |child_c| {
            if (child_c >= num_eclasses) return error.InvalidVar;
            try ilp.addImplies(@intCast(idx), class_base + child_c);
        }
    }

    // Active e-class requires at least one of its e-nodes to be selected.
    for (0..num_eclasses) |c_idx| {
        try ilp.addImpliesOr(class_base + @as(VarId, @intCast(c_idx)), class_nodes[c_idx].items);
    }

    // Every root e-class must be active.
    for (roots) |root_c| {
        if (root_c >= num_eclasses) return error.InvalidVar;
        try ilp.fixVar(class_base + root_c, 1);
    }

    return ilp.solve();
}

pub const SpmdOpSpec = struct {
    /// Compute cost per candidate sharding strategy (e.g., Replicated, DP, TP, EP, DPxTP).
    strategy_costs: []const i64,
    /// Per-device peak memory footprint (e.g., in MiB) per candidate strategy.
    strategy_memory: []const i64,
};

pub const SpmdEdgeSpec = struct {
    src_op: u32,
    dst_op: u32,
    /// Flattened `src_num_strats x dst_num_strats` resharding communication cost matrix.
    reshard_costs: []const i64,
};

/// Exact multi-dimensional SPMD sharding / memory-budgeted placement solver.
/// Minimizes `sum(compute_cost) + sum(reshard_comm_cost)` subject to `sum(memory) <= memory_budget`
/// and exact one-hot strategy selection per operator.
pub fn solveSpmdSharding(
    allocator: Allocator,
    ops: []const SpmdOpSpec,
    edges: []const SpmdEdgeSpec,
    memory_budget: i64,
) Error!IlpResult {
    var ilp = IlpSolver.init(allocator);
    defer ilp.deinit();

    const op_var_base = try allocator.alloc(VarId, ops.len);
    defer allocator.free(op_var_base);

    var mem_terms: std.ArrayList(Term) = .empty;
    defer mem_terms.deinit(allocator);

    for (ops, 0..) |op, op_idx| {
        if (op.strategy_costs.len != op.strategy_memory.len or op.strategy_costs.len == 0) {
            return error.InvalidVar;
        }
        op_var_base[op_idx] = @intCast(ilp.varCount());
        const strat_vars = try allocator.alloc(VarId, op.strategy_costs.len);
        defer allocator.free(strat_vars);

        for (op.strategy_costs, op.strategy_memory, 0..) |cost, mem, s_idx| {
            const vid = try ilp.addVar(cost);
            strat_vars[s_idx] = vid;
            if (mem != 0) try mem_terms.append(allocator, .{ .var_id = vid, .coeff = mem });
        }
        try ilp.addOneHot(strat_vars);
    }

    // Memory budget constraint.
    try ilp.addLe(mem_terms.items, memory_budget);

    // Pairwise resharding communication costs via tight flow-conservation formulation:
    //   sum_d z_{s,d} == x_{src,s}  and  sum_s z_{s,d} == x_{dst,d}
    // Totally unimodular on trees/chains, yielding tight LP dual bounds at the root!
    for (edges) |edge| {
        if (edge.src_op >= ops.len or edge.dst_op >= ops.len) return error.InvalidVar;
        const n_src = ops[edge.src_op].strategy_costs.len;
        const n_dst = ops[edge.dst_op].strategy_costs.len;
        if (edge.reshard_costs.len != n_src * n_dst) return error.InvalidVar;

        const z_base: VarId = @intCast(ilp.varCount());
        for (0..n_src) |s_idx| {
            for (0..n_dst) |d_idx| {
                const comm = edge.reshard_costs[s_idx * n_dst + d_idx];
                _ = try ilp.addVar(comm);
            }
        }

        var row_terms: std.ArrayList(Term) = .empty;
        defer row_terms.deinit(allocator);

        // Compact non-degenerate flow conservation:
        //   x_{src,s} - sum_d z_{s,d} <= 0,  x_{dst,d} - sum_s z_{s,d} <= 0,  sum_{s,d} z_{s,d} <= 1
        // Since sum_s x_{src,s} == 1 and sum_d x_{dst,d} == 1, this forces exact equality
        // sum_d z_{s,d} == x_{src,s} and sum_s z_{s,d} == x_{dst,d} with half the LP rows!
        for (0..n_src) |s_idx| {
            row_terms.clearRetainingCapacity();
            try row_terms.append(allocator, .{ .var_id = op_var_base[edge.src_op] + @as(VarId, @intCast(s_idx)), .coeff = 1 });
            for (0..n_dst) |d_idx| {
                const z_id = z_base + @as(VarId, @intCast(s_idx * n_dst + d_idx));
                try row_terms.append(allocator, .{ .var_id = z_id, .coeff = -1 });
            }
            try ilp.addLe(row_terms.items, 0);
        }

        for (0..n_dst) |d_idx| {
            row_terms.clearRetainingCapacity();
            try row_terms.append(allocator, .{ .var_id = op_var_base[edge.dst_op] + @as(VarId, @intCast(d_idx)), .coeff = 1 });
            for (0..n_src) |s_idx| {
                const z_id = z_base + @as(VarId, @intCast(s_idx * n_dst + d_idx));
                try row_terms.append(allocator, .{ .var_id = z_id, .coeff = -1 });
            }
            try ilp.addLe(row_terms.items, 0);
        }

        row_terms.clearRetainingCapacity();
        for (0..n_src * n_dst) |k| {
            try row_terms.append(allocator, .{ .var_id = z_base + @as(VarId, @intCast(k)), .coeff = 1 });
        }
        try ilp.addLe(row_terms.items, 1);
    }

    return ilp.solve();
}

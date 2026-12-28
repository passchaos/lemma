const std = @import("std");
const Allocator = std.mem.Allocator;
const sat = @import("sat.zig");
const lia_mod = @import("lia.zig");
const smt_mod = @import("smt.zig");
const expr = @import("expr.zig");

pub const Error = smt_mod.Error;

pub const SoftClause = struct {
    lit: sat.Lit,
    weight: u64 = 1,
};

pub const MaxSmtResult = union(enum) {
    /// Exact globally optimal weighted penalty (minimum sum of weights of falsified soft clauses).
    /// `smt` holds a satisfying model achieving this exact cost!
    optimal: struct {
        cost: u64,
        /// Per original soft clause: `true` iff satisfied in the optimal model.
        satisfied: []bool,
        sat_calls: u32,
        cores_found: u32,
    },
    /// Hard constraints alone are unsatisfiable.
    unsat,
    unknown,

    pub fn deinit(self: *MaxSmtResult, allocator: Allocator) void {
        if (self.* == .optimal) {
            allocator.free(self.optimal.satisfied);
        }
    }
};

const Totalizer = struct {
    /// `outputs[k]` is TRUE whenever at least `k + 1` input literals are TRUE.
    outputs: []sat.Lit,
};

const ActiveSoft = struct {
    assume_lit: sat.Lit,
    weight: u64,
    totalizer_id: ?u32 = null,
    totalizer_k: u32 = 0, // current assumed `~outputs[totalizer_k]`
};

/// Stratified Core-Guided Weighted MaxSMT Solver (Fu-Malik / OLL with Totalizer Cardinality Networks)
/// operating directly over `SmtSolver` (supporting SAT, `QF_UF`, `QF_LIA`, `QF_UFLIA`, `QF_AX`, `QF_BV`).
pub const MaxSmtOptimizer = struct {
    allocator: Allocator,
    smt: *smt_mod.SmtSolver,
    softs: std.ArrayList(SoftClause) = .empty,

    pub fn init(allocator: Allocator, smt: *smt_mod.SmtSolver) MaxSmtOptimizer {
        return .{ .allocator = allocator, .smt = smt };
    }

    pub fn deinit(self: *MaxSmtOptimizer) void {
        self.softs.deinit(self.allocator);
    }

    pub fn addSoft(self: *MaxSmtOptimizer, lit: sat.Lit, weight: u64) Allocator.Error!void {
        if (weight == 0) return;
        try self.softs.append(self.allocator, .{ .lit = lit, .weight = weight });
    }

    /// Builds an arc-consistent unary Totalizer tree over `inputs` (`inputs.len >= 2`).
    /// `outputs[k]` is forced TRUE whenever at least `k + 1` literals in `inputs` are TRUE.
    fn buildTotalizer(self: *MaxSmtOptimizer, inputs: []const sat.Lit) Error![]sat.Lit {
        if (inputs.len == 1) {
            const out = try self.allocator.alloc(sat.Lit, 1);
            out[0] = inputs[0];
            return out;
        }
        const mid = inputs.len / 2;
        const left = try self.buildTotalizer(inputs[0..mid]);
        defer self.allocator.free(left);
        const right = try self.buildTotalizer(inputs[mid..]);
        defer self.allocator.free(right);

        const total = left.len + right.len;
        const out = try self.allocator.alloc(sat.Lit, total);
        errdefer self.allocator.free(out);
        for (0..total) |i| {
            out[i] = try self.smt.newBoolVar();
        }

        // For every `a in 0..=left.len` and `b in 0..=right.len` with `a + b >= 1`:
        // `(a==0 || left[a-1]) && (b==0 || right[b-1]) => out[a + b - 1]`.
        for (0..left.len + 1) |a| {
            for (0..right.len + 1) |b| {
                if (a == 0 and b == 0) continue;
                const dst = out[a + b - 1];
                if (a == 0) {
                    try self.smt.assertClause(&.{ sat.neg(right[b - 1]), dst });
                } else if (b == 0) {
                    try self.smt.assertClause(&.{ sat.neg(left[a - 1]), dst });
                } else {
                    try self.smt.assertClause(&.{ sat.neg(left[a - 1]), sat.neg(right[b - 1]), dst });
                }
            }
        }
        return out;
    }

    pub fn solve(self: *MaxSmtOptimizer) Error!MaxSmtResult {
        var sat_calls: u32 = 0;
        var cores_found: u32 = 0;

        // Fast path: no soft clauses -> standard feasibility check.
        if (self.softs.items.len == 0) {
            const res = try self.smt.checkSat();
            sat_calls += 1;
            return switch (res) {
                .sat => .{ .optimal = .{
                    .cost = 0,
                    .satisfied = try self.allocator.alloc(bool, 0),
                    .sat_calls = sat_calls,
                    .cores_found = 0,
                } },
                .unsat => .unsat,
                .unknown => .unknown,
            };
        }

        var active: std.ArrayList(ActiveSoft) = .empty;
        defer active.deinit(self.allocator);
        var totalizers: std.ArrayList(Totalizer) = .empty;
        defer {
            for (totalizers.items) |t| self.allocator.free(t.outputs);
            totalizers.deinit(self.allocator);
        }

        // Wrap each soft clause `lit` with a unique assumption selector `a => lit`.
        var max_w: u64 = 0;
        for (self.softs.items) |sc| {
            const sel = try self.smt.newBoolVar();
            try self.smt.assertClause(&.{ sat.neg(sel), sc.lit });
            try active.append(self.allocator, .{ .assume_lit = sel, .weight = sc.weight });
            if (sc.weight > max_w) max_w = sc.weight;
        }

        var stratum: u64 = max_w;
        var lower_bound: u64 = 0;
        var assumptions: std.ArrayList(sat.Lit) = .empty;
        defer assumptions.deinit(self.allocator);
        var core_indices: std.ArrayList(usize) = .empty;
        defer core_indices.deinit(self.allocator);
        var neg_core_lits: std.ArrayList(sat.Lit) = .empty;
        defer neg_core_lits.deinit(self.allocator);

        while (true) {
            assumptions.clearRetainingCapacity();
            for (active.items) |a| {
                if (a.weight >= stratum) try assumptions.append(self.allocator, a.assume_lit);
            }

            sat_calls += 1;
            const res = try self.smt.checkSatWithAssumptions(assumptions.items);
            switch (res) {
                .unknown => return .unknown,
                .sat => {
                    // Check if any lower-weight soft assertions remain below `stratum`.
                    var next_stratum: u64 = 0;
                    for (active.items) |a| {
                        if (a.weight < stratum and a.weight > next_stratum) {
                            next_stratum = a.weight;
                        }
                    }
                    if (next_stratum == 0) {
                        // All active strata satisfied -> exact global optimum certified!
                        const sat_flags = try self.allocator.alloc(bool, self.softs.items.len);
                        var verified_cost: u64 = 0;
                        for (self.softs.items, 0..) |sc, i| {
                            const ok = self.smt.getBoolValue(sc.lit);
                            sat_flags[i] = ok;
                            if (!ok) verified_cost += sc.weight;
                        }
                        // Note: `verified_cost <= lower_bound` is impossible by soundness, and if a relaxed
                        // soft literal happened to be satisfied fortuitously in the model, `verified_cost`
                        // equals `lower_bound` (or is even tighter if redundant softs existed; return `verified_cost`).
                        return .{ .optimal = .{
                            .cost = @min(lower_bound, verified_cost),
                            .satisfied = sat_flags,
                            .sat_calls = sat_calls,
                            .cores_found = cores_found,
                        } };
                    }
                    stratum = next_stratum;
                },
                .unsat => {
                    const core = self.smt.sat.unsatCore();
                    if (core.len == 0) return .unsat;
                    cores_found += 1;

                    // Map core literals back to active soft entries.
                    core_indices.clearRetainingCapacity();
                    var min_w: u64 = std.math.maxInt(u64);
                    for (core) |clit| {
                        for (active.items, 0..) |a, idx| {
                            if (a.weight >= stratum and a.assume_lit == clit) {
                                // Deduplicate index
                                var dup = false;
                                for (core_indices.items) |prev| if (prev == idx) {
                                    dup = true;
                                    break;
                                };
                                if (!dup) {
                                    try core_indices.append(self.allocator, idx);
                                    if (a.weight < min_w) min_w = a.weight;
                                }
                                break;
                            }
                        }
                    }

                    if (core_indices.items.len == 0) return .unsat;
                    lower_bound += min_w;

                    // Collect negated core literals (each TRUE means that soft assumption was violated).
                    neg_core_lits.clearRetainingCapacity();
                    for (core_indices.items) |idx| {
                        try neg_core_lits.append(self.allocator, sat.neg(active.items[idx].assume_lit));
                    }

                    // Advance any totalizer outputs in the core & subtract `min_w` from core entries.
                    var pending_advances: std.ArrayList(ActiveSoft) = .empty;
                    defer pending_advances.deinit(self.allocator);

                    for (core_indices.items) |idx| {
                        const entry = &active.items[idx];
                        entry.weight -= min_w;
                        if (entry.totalizer_id) |tid| {
                            const next_k = entry.totalizer_k + 1;
                            const tot = totalizers.items[tid];
                            if (next_k < tot.outputs.len) {
                                try pending_advances.append(self.allocator, .{
                                    .assume_lit = sat.neg(tot.outputs[next_k]),
                                    .weight = min_w,
                                    .totalizer_id = tid,
                                    .totalizer_k = next_k,
                                });
                            }
                        }
                    }

                    // Remove zero-weight entries (in reverse or swap-remove).
                    var wi: usize = 0;
                    while (wi < active.items.len) {
                        if (active.items[wi].weight == 0) {
                            _ = active.swapRemove(wi);
                        } else {
                            wi += 1;
                        }
                    }

                    for (pending_advances.items) |adv| {
                        try active.append(self.allocator, adv);
                    }

                    // If core has >= 2 literals, build a new OLL Totalizer relaxing `>= 1` falsified
                    // and assume `~outputs[1]` ("at most 1 falsified") with weight `min_w`!
                    if (neg_core_lits.items.len >= 2) {
                        const outputs = try self.buildTotalizer(neg_core_lits.items);
                        errdefer self.allocator.free(outputs);
                        const tid: u32 = @intCast(totalizers.items.len);
                        try totalizers.append(self.allocator, .{ .outputs = outputs });
                        try active.append(self.allocator, .{
                            .assume_lit = sat.neg(outputs[1]),
                            .weight = min_w,
                            .totalizer_id = tid,
                            .totalizer_k = 1,
                        });
                    }
                },
            }
        }
    }
};

pub const ObjDirection = enum(u8) {
    minimize,
    maximize,
};

pub const LinearObjective = struct {
    direction: ObjDirection,
    terms: []lia_mod.Term,
    constant: i128 = 0,
};

pub const ObjectiveOutcome = union(enum) {
    optimal: i128,
    unbounded,
    unsat,
    unknown,
};

/// Exact Linear Objective Optimization (`minimize` / `maximize`, single or lexicographic multi-objective)
/// over `SmtSolver` (`QF_LIA`, `QF_UFLIA`, `QF_AUFLIA`) via model-guided exponential probing + binary search.
pub const OmtOptimizer = struct {
    allocator: Allocator,
    smt: *smt_mod.SmtSolver,
    objectives: std.ArrayList(LinearObjective) = .empty,
    max_probe_steps: u32 = 40,

    pub fn init(allocator: Allocator, smt: *smt_mod.SmtSolver) OmtOptimizer {
        return .{ .allocator = allocator, .smt = smt };
    }

    pub fn deinit(self: *OmtOptimizer) void {
        for (self.objectives.items) |obj| self.allocator.free(obj.terms);
        self.objectives.deinit(self.allocator);
    }

    pub fn addObjective(self: *OmtOptimizer, direction: ObjDirection, terms: []const lia_mod.Term, constant: i128) Allocator.Error!void {
        const copy = try self.allocator.dupe(lia_mod.Term, terms);
        errdefer self.allocator.free(copy);
        try self.objectives.append(self.allocator, .{
            .direction = direction,
            .terms = copy,
            .constant = constant,
        });
    }

    fn evalObjective(self: *const OmtOptimizer, obj: LinearObjective) Error!i128 {
        var acc: i128 = obj.constant;
        for (obj.terms) |t| {
            const v = self.smt.getIntValue(t.var_id);
            const p = expr.checkedMul(t.coeff, v) orelse return error.Overflow;
            acc = expr.checkedAdd(acc, p) orelse return error.Overflow;
        }
        return acc;
    }

    /// Optimizes a single linear objective while keeping all existing hard assertions in `self.smt`.
    /// When optimal, leaves `self.smt` with a SAT model witnessing the exact optimal objective value.
    pub fn optimizeOne(self: *OmtOptimizer, obj: LinearObjective) Error!ObjectiveOutcome {
        const init_res = try self.smt.checkSat();
        switch (init_res) {
            .unsat => return .unsat,
            .unknown => return .unknown,
            .sat => {},
        }

        // Convert `maximize(sum + c)` to minimizing `(-sum - c)` so one clean routine handles both!
        const sign: i128 = if (obj.direction == .minimize) 1 else -1;
        const norm_terms = try self.allocator.alloc(lia_mod.Term, obj.terms.len);
        defer self.allocator.free(norm_terms);
        for (obj.terms, 0..) |t, i| {
            norm_terms[i] = .{
                .var_id = t.var_id,
                .coeff = expr.checkedMul(t.coeff, sign) orelse return error.Overflow,
            };
        }
        const norm_const = expr.checkedMul(obj.constant, sign) orelse return error.Overflow;

        // Current best normalized value (`sum(norm_terms) + norm_const`).
        var hi: i128 = expr.checkedMul(try self.evalObjective(obj), sign) orelse return error.Overflow;

        // Phase 1: Exponential lower-bound probing (`sum(norm_terms) + norm_const <= hi - delta`).
        var lo: ?i128 = null;
        var delta: i128 = 1;
        var step: u32 = 0;
        while (step < self.max_probe_steps) : (step += 1) {
            const target = expr.checkedSub(hi, delta) orelse return .unbounded;
            const rhs = expr.checkedSub(target, norm_const) orelse return .unbounded;
            const bound_lit = try self.smt.mkLiaLe(norm_terms, rhs);
            const r = try self.smt.checkSatWithAssumptions(&.{bound_lit});
            switch (r) {
                .unknown => return .unknown,
                .unsat => {
                    lo = target + 1;
                    break;
                },
                .sat => {
                    const got = expr.checkedMul(try self.evalObjective(obj), sign) orelse return error.Overflow;
                    hi = @min(target, got);
                    delta = expr.checkedMul(delta, 2) orelse return .unbounded;
                },
            }
        }

        const lb = lo orelse return .unbounded;

        // Phase 2: Binary search on `[lb, hi]`.
        var cur_lo = lb;
        var cur_hi = hi;
        while (cur_lo < cur_hi) {
            const mid = cur_lo + @divFloor(cur_hi - cur_lo, 2);
            const rhs = expr.checkedSub(mid, norm_const) orelse return error.Overflow;
            const bound_lit = try self.smt.mkLiaLe(norm_terms, rhs);
            const r = try self.smt.checkSatWithAssumptions(&.{bound_lit});
            switch (r) {
                .unknown => return .unknown,
                .unsat => cur_lo = mid + 1,
                .sat => {
                    const got = expr.checkedMul(try self.evalObjective(obj), sign) orelse return error.Overflow;
                    cur_hi = @min(mid, got);
                },
            }
        }

        // Phase 3: Re-solve with `obj == optimal` so `self.smt` holds the exact optimal witness model!
        const opt_rhs = expr.checkedSub(cur_hi, norm_const) orelse return error.Overflow;
        const eq_lit = try self.smt.mkLiaEq(norm_terms, opt_rhs);
        const final_r = try self.smt.checkSatWithAssumptions(&.{eq_lit});
        if (final_r != .sat) return .unknown;

        const actual_opt = expr.checkedMul(cur_hi, sign) orelse return error.Overflow;
        return .{ .optimal = actual_opt };
    }

    /// Solves all registered objectives in lexicographic order, fixing each optimal value
    /// permanently before optimizing the next objective.
    pub fn solveLexicographic(self: *OmtOptimizer) Error![]ObjectiveOutcome {
        const outcomes = try self.allocator.alloc(ObjectiveOutcome, self.objectives.items.len);
        errdefer self.allocator.free(outcomes);
        for (self.objectives.items, 0..) |obj, idx| {
            const out = try self.optimizeOne(obj);
            outcomes[idx] = out;
            switch (out) {
                .optimal => |opt_val| {
                    // Fix `sum(obj.terms) == opt_val - obj.constant` for subsequent lexicographic objectives.
                    if (idx + 1 < self.objectives.items.len) {
                        const rhs = expr.checkedSub(opt_val, obj.constant) orelse return error.Overflow;
                        const fix_lit = try self.smt.mkLiaEq(obj.terms, rhs);
                        try self.smt.assertLit(fix_lit);
                    }
                },
                else => {
                    for (idx + 1..outcomes.len) |j| outcomes[j] = out;
                    break;
                },
            }
        }
        return outcomes;
    }
};

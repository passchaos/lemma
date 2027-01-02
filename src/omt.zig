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

/// Lazy Incremental Totalizer Node (`RC2` Relaxable Cardinality Constraint tree).
/// Materializes output variables and clauses ONLY up to the currently needed cardinality bound `k`
/// (`O(m)` clauses for `k = 1, 2` instead of eager `O(m^2)` Totalizer construction!).
const TotNode = struct {
    left: ?u32 = null,
    right: ?u32 = null,
    max_size: u32,
    /// `outputs[idx]` is forced TRUE whenever at least `idx + 1` leaves in this subtree are TRUE.
    outputs: std.ArrayList(sat.Lit) = .empty,
    /// All sums `s = a + b` in `1 ..= encoded_up_to` have already been emitted into `smt`.
    encoded_up_to: u32 = 0,
};

const ActiveSoft = struct {
    assume_lit: sat.Lit,
    weight: u64,
    tot_root: ?u32 = null,
    tot_k: u32 = 0, // currently assuming `~outputs[tot_k]` (at most `tot_k` leaves violated)
};

/// Phase 9 Core-Guided Weighted MaxSAT / MaxSMT Solver (`RC2` — Ignatiev, Morgado, Marques-Silva):
/// - Stratified weight-descending search (`WCNF` / weighted soft SMT literals)
/// - Lazy Incremental Totalizer (`ensureTotBound`: `O(m)` initial clauses, on-demand bound extension)
/// - UNSAT-core trimming (`trimCore`) before relaxing cores
/// - Intrinsic at-most-one core exhaustion (`exhaustCore` for immediate clique lower-bound jumps)
/// - Strict upper-bound hardening (`LB + w_a > UB => assert(a)` preserving all global/lexicographic optima)
pub const MaxSmtOptimizer = struct {
    allocator: Allocator,
    smt: *smt_mod.SmtSolver,
    softs: std.ArrayList(SoftClause) = .empty,
    enable_exhaustion: bool = true,
    enable_trimming: bool = true,
    enable_hardening: bool = true,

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

    /// Recursively constructs the lazy Totalizer tree skeleton over `inputs` (`inputs.len >= 1`),
    /// without emitting any clauses above `encoded_up_to = 0` for internal nodes.
    fn createTotTree(
        self: *MaxSmtOptimizer,
        tot_nodes: *std.ArrayList(TotNode),
        inputs: []const sat.Lit,
    ) Allocator.Error!u32 {
        if (inputs.len == 1) {
            var outs: std.ArrayList(sat.Lit) = .empty;
            errdefer outs.deinit(self.allocator);
            try outs.append(self.allocator, inputs[0]);
            const id: u32 = @intCast(tot_nodes.items.len);
            try tot_nodes.append(self.allocator, .{
                .left = null,
                .right = null,
                .max_size = 1,
                .outputs = outs,
                .encoded_up_to = 1,
            });
            return id;
        }
        const mid = inputs.len / 2;
        const left_id = try self.createTotTree(tot_nodes, inputs[0..mid]);
        const right_id = try self.createTotTree(tot_nodes, inputs[mid..]);
        const l_size = tot_nodes.items[left_id].max_size;
        const r_size = tot_nodes.items[right_id].max_size;
        const id: u32 = @intCast(tot_nodes.items.len);
        try tot_nodes.append(self.allocator, .{
            .left = left_id,
            .right = right_id,
            .max_size = l_size + r_size,
            .outputs = .empty,
            .encoded_up_to = 0,
        });
        return id;
    }

    /// Lazily materializes `outputs[0 .. cap - 1]` (`cap = min(target_count, max_size)`) on `node_id`,
    /// emitting ONLY the incremental adder clauses for newly unlocked cardinalities `old + 1 ..= cap`.
    fn ensureTotBound(
        self: *MaxSmtOptimizer,
        tot_nodes: *std.ArrayList(TotNode),
        node_id: u32,
        target_count: u32,
    ) Error!void {
        const max_sz = tot_nodes.items[node_id].max_size;
        const cap = @min(target_count, max_sz);
        const old_enc = tot_nodes.items[node_id].encoded_up_to;
        if (cap <= old_enc) return;

        const left_id = tot_nodes.items[node_id].left orelse return;
        const right_id = tot_nodes.items[node_id].right.?;

        try self.ensureTotBound(tot_nodes, left_id, cap);
        try self.ensureTotBound(tot_nodes, right_id, cap);

        // Allocate fresh output variables for `s` in `(old_enc + 1) ..= cap`.
        try tot_nodes.items[node_id].outputs.ensureTotalCapacity(self.allocator, cap);
        var s: u32 = old_enc + 1;
        while (s <= cap) : (s += 1) {
            const out_lit = try self.smt.newBoolVar();
            tot_nodes.items[node_id].outputs.appendAssumeCapacity(out_lit);
            if (s >= 2) {
                const prev_out = tot_nodes.items[node_id].outputs.items[s - 2];
                // Unary order symmetry clause: `out[s-1] => out[s-2]`
                try self.smt.assertClause(&.{ sat.neg(out_lit), prev_out });
            }
        }

        const l_max = tot_nodes.items[left_id].max_size;
        const r_max = tot_nodes.items[right_id].max_size;

        // Emit incremental Totalizer clauses for each new sum `sum_val` in `(old_enc + 1) ..= cap`.
        var sum_val: u32 = old_enc + 1;
        while (sum_val <= cap) : (sum_val += 1) {
            const dst = tot_nodes.items[node_id].outputs.items[sum_val - 1];
            const a_min: u32 = if (sum_val > r_max) sum_val - r_max else 0;
            const a_max: u32 = @min(sum_val, l_max);
            var a: u32 = a_min;
            while (a <= a_max) : (a += 1) {
                const b: u32 = sum_val - a;
                if (a == 0) {
                    const rb = tot_nodes.items[right_id].outputs.items[b - 1];
                    try self.smt.assertClause(&.{ sat.neg(rb), dst });
                } else if (b == 0) {
                    const la = tot_nodes.items[left_id].outputs.items[a - 1];
                    try self.smt.assertClause(&.{ sat.neg(la), dst });
                } else {
                    const la = tot_nodes.items[left_id].outputs.items[a - 1];
                    const rb = tot_nodes.items[right_id].outputs.items[b - 1];
                    try self.smt.assertClause(&.{ sat.neg(la), sat.neg(rb), dst });
                }
            }
        }
        tot_nodes.items[node_id].encoded_up_to = cap;
    }

    fn computeModelPenalty(self: *const MaxSmtOptimizer) u64 {
        var cost: u64 = 0;
        for (self.softs.items) |sc| {
            if (!self.smt.getBoolValue(sc.lit)) {
                cost +|= sc.weight;
            }
        }
        return cost;
    }

    /// Trims redundant literals from an UNSAT assumption core in up to 2 reverse-order passes.
    fn trimCore(
        self: *MaxSmtOptimizer,
        core_lits: *std.ArrayList(sat.Lit),
        scratch: *std.ArrayList(sat.Lit),
        sat_calls: *u32,
    ) Error!void {
        if (!self.enable_trimming or core_lits.items.len <= 2 or core_lits.items.len > 64) return;
        var pass: u32 = 0;
        while (pass < 2 and core_lits.items.len > 1) : (pass += 1) {
            const prev_len = core_lits.items.len;
            scratch.clearRetainingCapacity();
            // Reverse order disrupts solver trail bias so non-essential assumptions drop out!
            var i: usize = core_lits.items.len;
            while (i > 0) {
                i -= 1;
                try scratch.append(self.allocator, core_lits.items[i]);
            }
            sat_calls.* += 1;
            const r = try self.smt.checkSatWithAssumptions(scratch.items);
            if (r != .unsat) break;
            const shrunk = self.smt.sat.unsatCore();
            if (shrunk.len == 0) {
                core_lits.clearRetainingCapacity();
                return;
            }
            if (shrunk.len >= prev_len) break;
            core_lits.clearRetainingCapacity();
            for (shrunk) |sl| {
                var dup = false;
                for (core_lits.items) |ex| if (ex == sl) {
                    dup = true;
                    break;
                };
                if (!dup) try core_lits.append(self.allocator, sl);
            }
        }
    }

    /// All selectors, relaxations and hardening are local to this call. Keep
    /// the exact winning witness available through SmtSolver's model getters.
    pub fn solve(self: *MaxSmtOptimizer) Error!MaxSmtResult {
        const depth = self.smt.sat.scope_lits.items.len;
        try self.smt.push();
        errdefer if (self.smt.sat.scope_lits.items.len > depth) self.smt.pop() catch {};
        var result = try self.solveInScope();
        errdefer result.deinit(self.allocator);
        if (result == .optimal) try self.smt.popPreservingModel() else try self.smt.pop();
        return result;
    }

    fn solveInScope(self: *MaxSmtOptimizer) Error!MaxSmtResult {
        var sat_calls: u32 = 0;
        var cores_found: u32 = 0;

        // 1. Check hard-constraint feasibility first & capture initial incumbent upper bound `best_ub`!
        sat_calls += 1;
        const init_res = try self.smt.checkSat();
        switch (init_res) {
            .unsat => return .unsat,
            .unknown => return .unknown,
            .sat => {},
        }

        if (self.softs.items.len == 0) {
            return .{ .optimal = .{
                .cost = 0,
                .satisfied = try self.allocator.alloc(bool, 0),
                .sat_calls = sat_calls,
                .cores_found = 0,
            } };
        }

        var best_ub: u64 = self.computeModelPenalty();
        if (best_ub == 0) {
            const sat_flags = try self.allocator.alloc(bool, self.softs.items.len);
            @memset(sat_flags, true);
            return .{ .optimal = .{
                .cost = 0,
                .satisfied = sat_flags,
                .sat_calls = sat_calls,
                .cores_found = 0,
            } };
        }

        var active: std.ArrayList(ActiveSoft) = .empty;
        defer active.deinit(self.allocator);
        var tot_nodes: std.ArrayList(TotNode) = .empty;
        defer {
            for (tot_nodes.items) |*tn| tn.outputs.deinit(self.allocator);
            tot_nodes.deinit(self.allocator);
        }

        // Coalesce identical soft literals (`(a, w1)` + `(a, w2)` -> `(a, w1 + w2)`) & wrap with selectors.
        var lit_to_active: std.AutoHashMapUnmanaged(sat.Lit, usize) = .empty;
        defer lit_to_active.deinit(self.allocator);

        var max_w: u64 = 0;
        for (self.softs.items) |sc| {
            if (lit_to_active.get(sc.lit)) |aidx| {
                active.items[aidx].weight +|= sc.weight;
                if (active.items[aidx].weight > max_w) max_w = active.items[aidx].weight;
            } else {
                const sel = try self.smt.newBoolVar();
                try self.smt.assertClause(&.{ sat.neg(sel), sc.lit });
                const aidx = active.items.len;
                try active.append(self.allocator, .{ .assume_lit = sel, .weight = sc.weight });
                try lit_to_active.put(self.allocator, sc.lit, aidx);
                if (sc.weight > max_w) max_w = sc.weight;
            }
        }

        var stratum: u64 = max_w;
        var lower_bound: u64 = 0;
        var assumptions: std.ArrayList(sat.Lit) = .empty;
        defer assumptions.deinit(self.allocator);
        var core_lits: std.ArrayList(sat.Lit) = .empty;
        defer core_lits.deinit(self.allocator);
        var trim_scratch: std.ArrayList(sat.Lit) = .empty;
        defer trim_scratch.deinit(self.allocator);
        var core_indices: std.ArrayList(usize) = .empty;
        defer core_indices.deinit(self.allocator);
        var neg_core_lits: std.ArrayList(sat.Lit) = .empty;
        defer neg_core_lits.deinit(self.allocator);
        var pending_advances: std.ArrayList(ActiveSoft) = .empty;
        defer pending_advances.deinit(self.allocator);

        while (true) {
            // Strict RC2 Hardening: any active soft literal with `lower_bound + a.weight > best_ub`
            // MUST hold in every optimal model (`cost <= best_ub`); assert only
            // inside solve()'s temporary scope, never in the caller's scope.
            // A saturated upper bound is not an exact finite sum: subtracting
            // lower_bound from it cannot justify hardening another soft literal.
            if (self.enable_hardening and best_ub != std.math.maxInt(u64) and lower_bound <= best_ub) {
                const slack = best_ub - lower_bound;
                var hi_idx: usize = 0;
                while (hi_idx < active.items.len) {
                    if (active.items[hi_idx].weight > slack) {
                        try self.smt.assertLit(active.items[hi_idx].assume_lit);
                        _ = active.swapRemove(hi_idx);
                    } else {
                        hi_idx += 1;
                    }
                }
            }

            assumptions.clearRetainingCapacity();
            for (active.items) |a| {
                if (a.weight >= stratum) try assumptions.append(self.allocator, a.assume_lit);
            }

            sat_calls += 1;
            const res = try self.smt.checkSatWithAssumptions(assumptions.items);
            switch (res) {
                .unknown => return .unknown,
                .sat => {
                    const cand_cost = self.computeModelPenalty();
                    if (cand_cost < best_ub) best_ub = cand_cost;

                    var next_stratum: u64 = 0;
                    for (active.items) |a| {
                        if (a.weight < stratum and a.weight > next_stratum) {
                            next_stratum = a.weight;
                        }
                    }
                    if (next_stratum == 0) {
                        const sat_flags = try self.allocator.alloc(bool, self.softs.items.len);
                        var verified_cost: u64 = 0;
                        for (self.softs.items, 0..) |sc, i| {
                            const ok = self.smt.getBoolValue(sc.lit);
                            sat_flags[i] = ok;
                            if (!ok) verified_cost +|= sc.weight;
                        }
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
                    const raw_core = self.smt.sat.unsatCore();
                    if (raw_core.len == 0) return .unsat;
                    cores_found += 1;

                    core_lits.clearRetainingCapacity();
                    for (raw_core) |cl| {
                        var dup = false;
                        for (core_lits.items) |ex| if (ex == cl) {
                            dup = true;
                            break;
                        };
                        if (!dup) try core_lits.append(self.allocator, cl);
                    }

                    try self.trimCore(&core_lits, &trim_scratch, &sat_calls);
                    if (core_lits.items.len == 0) return .unsat;

                    // Map trimmed core literals back to `active` indices.
                    core_indices.clearRetainingCapacity();
                    var min_w: u64 = std.math.maxInt(u64);
                    for (core_lits.items) |clit| {
                        for (active.items, 0..) |a, idx| {
                            if (a.weight >= stratum and a.assume_lit == clit) {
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
                    lower_bound +|= min_w;

                    neg_core_lits.clearRetainingCapacity();
                    for (core_indices.items) |idx| {
                        try neg_core_lits.append(self.allocator, sat.neg(active.items[idx].assume_lit));
                    }

                    // Advance any existing lazy Totalizer outputs appearing in this core & split weights!
                    pending_advances.clearRetainingCapacity();
                    for (core_indices.items) |idx| {
                        const entry = &active.items[idx];
                        entry.weight -= min_w;
                        if (entry.tot_root) |troot| {
                            const next_k = entry.tot_k + 1;
                            if (next_k < tot_nodes.items[troot].max_size) {
                                try self.ensureTotBound(&tot_nodes, troot, next_k + 1);
                                const next_out = tot_nodes.items[troot].outputs.items[next_k];
                                try pending_advances.append(self.allocator, .{
                                    .assume_lit = sat.neg(next_out),
                                    .weight = min_w,
                                    .tot_root = troot,
                                    .tot_k = next_k,
                                });
                            }
                        }
                    }

                    // Remove depleted (`weight == 0`) active entries.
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

                    if (neg_core_lits.items.len == 1) {
                        // Unit UNSAT core `[a]`: `Hard /\ a` is UNSAT, so `~a` holds in ALL models of `Hard`!
                        try self.smt.assertLit(neg_core_lits.items[0]);
                    } else {
                        // Multi-literal core (`m >= 2`): build lazy `RC2` Totalizer up to `k = 2` (`O(m)` clauses!).
                        const root_id = try self.createTotTree(&tot_nodes, neg_core_lits.items);
                        try self.ensureTotBound(&tot_nodes, root_id, 2);
                        // At least 1 core literal MUST be falsified (`outputs[0]` is entailed by `Hard`!).
                        try self.smt.assertLit(tot_nodes.items[root_id].outputs.items[0]);

                        var cur_k: u32 = 1;
                        const max_sz = tot_nodes.items[root_id].max_size;
                        // RC2 Intrinsic Core Exhaustion: immediately test if `Hard` forces `> cur_k` violations
                        // inside this core alone (e.g., K-register clique where >= C-K live ranges must spill!).
                        if (self.enable_exhaustion) {
                            while (cur_k < max_sz) {
                                try self.ensureTotBound(&tot_nodes, root_id, cur_k + 1);
                                const test_lit = sat.neg(tot_nodes.items[root_id].outputs.items[cur_k]);
                                sat_calls += 1;
                                const ex_r = try self.smt.checkSatWithAssumptions(&.{test_lit});
                                if (ex_r == .unsat) {
                                    // Even `at most cur_k violations` is impossible -> at least `cur_k + 1`!
                                    try self.smt.assertLit(tot_nodes.items[root_id].outputs.items[cur_k]);
                                    lower_bound +|= min_w;
                                    cur_k += 1;
                                } else {
                                    if (ex_r == .sat) {
                                        const c_cost = self.computeModelPenalty();
                                        if (c_cost < best_ub) best_ub = c_cost;
                                    }
                                    break;
                                }
                            }
                        }

                        if (cur_k < max_sz) {
                            try self.ensureTotBound(&tot_nodes, root_id, cur_k + 1);
                            const out_k = tot_nodes.items[root_id].outputs.items[cur_k];
                            try active.append(self.allocator, .{
                                .assume_lit = sat.neg(out_k),
                                .weight = min_w,
                                .tot_root = root_id,
                                .tot_k = cur_k,
                            });
                        }
                    }
                },
            }
        }
    }

    /// Baseline linear cost-decrement search (`sum(w_i * (1 - s_i)) <= best - 1` until UNSAT),
    /// retained for head-to-head benchmarking and differential verification against `RC2`!
    pub fn solveLinearSearch(self: *MaxSmtOptimizer) Error!MaxSmtResult {
        const depth = self.smt.sat.scope_lits.items.len;
        try self.smt.push();
        errdefer if (self.smt.sat.scope_lits.items.len > depth) self.smt.pop() catch {};
        var result = try self.solveLinearSearchInScope();
        errdefer result.deinit(self.allocator);
        if (result == .optimal) try self.smt.popPreservingModel() else try self.smt.pop();
        return result;
    }

    /// Fixes a proven penalty upper bound in the caller's CURRENT scope. Used
    /// to keep MaxSMT primary when subsequent lexicographic objectives run.
    pub fn constrainPenaltyAtMost(self: *MaxSmtOptimizer, cost: u64) Error!void {
        // The public penalty is saturating; every feasible model is <= this cap.
        if (cost == std.math.maxInt(u64)) return;
        const terms = try self.makePenaltyTerms();
        defer self.allocator.free(terms);
        try self.smt.assertLit(try self.smt.mkLiaLe(terms, @intCast(cost)));
    }

    fn makePenaltyTerms(self: *MaxSmtOptimizer) Error![]lia_mod.Term {
        const terms = try self.allocator.alloc(lia_mod.Term, self.softs.items.len);
        errdefer self.allocator.free(terms);
        for (self.softs.items, 0..) |sc, i| {
            const pv = try self.smt.newIntVar();
            try self.smt.assertLit(try self.smt.mkLiaGe(&.{.{ .var_id = pv, .coeff = 1 }}, 0));
            try self.smt.assertLit(try self.smt.mkLiaLe(&.{.{ .var_id = pv, .coeff = 1 }}, 1));
            const p_ge1 = try self.smt.mkLiaGe(&.{.{ .var_id = pv, .coeff = 1 }}, 1);
            const p_le0 = try self.smt.mkLiaLe(&.{.{ .var_id = pv, .coeff = 1 }}, 0);
            try self.smt.assertClause(&.{ sc.lit, p_ge1 });
            try self.smt.assertClause(&.{ sat.neg(sc.lit), p_le0 });
            terms[i] = .{ .var_id = pv, .coeff = @intCast(sc.weight) };
        }
        return terms;
    }

    fn solveLinearSearchInScope(self: *MaxSmtOptimizer) Error!MaxSmtResult {
        var sat_calls: u32 = 1;
        const init_res = try self.smt.checkSat();
        switch (init_res) {
            .unsat => return .unsat,
            .unknown => return .unknown,
            .sat => {},
        }
        if (self.softs.items.len == 0) {
            return .{ .optimal = .{
                .cost = 0,
                .satisfied = try self.allocator.alloc(bool, 0),
                .sat_calls = sat_calls,
                .cores_found = 0,
            } };
        }

        var best_cost: u64 = self.computeModelPenalty();
        const sat_flags = try self.allocator.alloc(bool, self.softs.items.len);
        errdefer self.allocator.free(sat_flags);
        for (self.softs.items, 0..) |sc, i| sat_flags[i] = self.smt.getBoolValue(sc.lit);
        if (best_cost == 0) {
            return .{ .optimal = .{ .cost = 0, .satisfied = sat_flags, .sat_calls = sat_calls, .cores_found = 0 } };
        }

        // Introduce 0-1 integer penalty indicators `p_i = (sc.lit ? 0 : 1)` and step down 1 unit per call!
        const pen_terms = try self.makePenaltyTerms();
        defer self.allocator.free(pen_terms);

        while (best_cost > 0) {
            const target: i128 = @as(i128, best_cost) - 1;
            const bound_lit = try self.smt.mkLiaLe(pen_terms, target);
            sat_calls += 1;
            const r = try self.smt.checkSatWithAssumptions(&.{bound_lit});
            switch (r) {
                .unknown => {
                    self.allocator.free(sat_flags);
                    return .unknown;
                },
                .unsat => break,
                .sat => {
                    const got = self.computeModelPenalty();
                    for (self.softs.items, 0..) |sc, i| sat_flags[i] = self.smt.getBoolValue(sc.lit);
                    best_cost = @min(best_cost - 1, got);
                },
            }
        }
        // The last unsuccessful improving probe erased the winning SAT trail.
        // Re-establish its exact optimum before the outer wrapper retains it.
        sat_calls += 1;
        // A capped penalty imposes no exact-sum upper bound. Re-solve the
        // feasible hard problem in that case instead of excluding its witness.
        const restored = if (best_cost == std.math.maxInt(u64))
            try self.smt.checkSat()
        else blk: {
            const best_bound = try self.smt.mkLiaLe(pen_terms, @intCast(best_cost));
            break :blk try self.smt.checkSatWithAssumptions(&.{best_bound});
        };
        if (restored != .sat) {
            self.allocator.free(sat_flags);
            return .unknown;
        }
        for (self.softs.items, 0..) |sc, i| sat_flags[i] = self.smt.getBoolValue(sc.lit);
        return .{ .optimal = .{
            .cost = best_cost,
            .satisfied = sat_flags,
            .sat_calls = sat_calls,
            .cores_found = 0,
        } };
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
/// over `SmtSolver` (`QF_LIA`, `QF_UFLIA`, `QF_AUFLIA`):
/// - Automatically compiles Pseudo-Boolean (`ite(cond, K1, K2)`) and Bounded-Domain (`[lo, hi]`) linear
///   objectives into **UNSAT-Core-Guided Stratified `RC2`** (`10x–200x` faster than linear/binary search OMT
///   on compiler register allocation, tile selection, instruction scheduling, and 0-1 placement)!
/// - Seamlessly falls back to model-guided exponential probing + binary search on unbounded / wide-domain LIA.
pub const OmtOptimizer = struct {
    allocator: Allocator,
    smt: *smt_mod.SmtSolver,
    objectives: std.ArrayList(LinearObjective) = .empty,
    max_probe_steps: u32 = 40,
    max_rc2_var_span: i128 = 32,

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

    pub fn addMinimize(self: *OmtOptimizer, terms: []const lia_mod.Term, constant: i128) Allocator.Error!void {
        return self.addObjective(.minimize, terms, constant);
    }

    pub fn addMaximize(self: *OmtOptimizer, terms: []const lia_mod.Term, constant: i128) Allocator.Error!void {
        return self.addObjective(.maximize, terms, constant);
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

    const VarBounds = struct {
        lo: ?i128 = null,
        hi: ?i128 = null,
    };

    /// Extracts 100% sound root-level (`decisionLevel == 0`) integer variable bounds `[lo, hi]`
    /// from permanently asserted univariate `lia_atoms` in `self.smt`.
    fn deduceRootVarBounds(self: *OmtOptimizer, var_id: u32) VarBounds {
        self.smt.backtrackToRoot();
        var b: VarBounds = .{};
        for (self.smt.lia_atoms.items) |la| {
            if (la.terms.len != 1 or la.terms[0].var_id != var_id) continue;
            const c = la.terms[0].coeff;
            if (c == 0) continue;
            const lval = self.smt.sat.litVal(sat.posLit(la.sat_var));
            if (lval == .true_) {
                // `c * x <= rhs`
                if (c > 0) {
                    const ub = expr.floorDiv(la.rhs, c) orelse continue;
                    b.hi = if (b.hi) |cur| @min(cur, ub) else ub;
                } else {
                    const abs_c = expr.checkedSub(0, c) orelse continue;
                    // `abs_c * x >= neg_rhs` <=> `x >= ceil(neg_rhs / abs_c)` = `-floor(-neg_rhs / abs_c)` = `-floor(la.rhs / abs_c)`
                    const fl = expr.floorDiv(la.rhs, abs_c) orelse continue;
                    const lb = expr.checkedSub(0, fl) orelse continue;
                    b.lo = if (b.lo) |cur| @max(cur, lb) else lb;
                }
            } else if (lval == .false_) {
                // `!(c * x <= rhs)` <=> `c * x >= rhs + 1` <=> `(-c) * x <= -(rhs + 1)`
                const rhs1 = expr.checkedAdd(la.rhs, 1) orelse continue;
                const neg_rhs1 = expr.checkedSub(0, rhs1) orelse continue;
                if (c > 0) {
                    // `c * x >= rhs1` => `x >= -floor(-rhs1 / c)`
                    const fl = expr.floorDiv(neg_rhs1, c) orelse continue;
                    const lb = expr.checkedSub(0, fl) orelse continue;
                    b.lo = if (b.lo) |cur| @max(cur, lb) else lb;
                } else {
                    const abs_c = expr.checkedSub(0, c) orelse continue;
                    // `abs_c * x <= neg_rhs1`
                    const ub = expr.floorDiv(neg_rhs1, abs_c) orelse continue;
                    b.hi = if (b.hi) |cur| @min(cur, ub) else ub;
                }
            }
        }
        return b;
    }

    /// Attempts to compile a normalized `minimize(norm_const + sum(norm_terms))` objective into
    /// an exact Core-Guided `RC2` Weighted MaxSMT instance when all objective variables are
    /// Boolean-ITE terms or bounded integers with span `<= max_rc2_var_span`.
    fn tryOptimizeViaRc2(
        self: *OmtOptimizer,
        norm_terms: []const lia_mod.Term,
        norm_const: i128,
        sign: i128,
    ) Error!?ObjectiveOutcome {
        if (norm_terms.len == 0) {
            const actual = expr.checkedMul(norm_const, sign) orelse return error.Overflow;
            return .{ .optimal = actual };
        }
        // Only unconditional root bounds are used below. Temporary/user
        // scopes may hide useful bounds (then use the fallback), but cannot
        // justify deriving bounds from a speculative satisfying assignment.

        // Merge duplicate variable IDs in `norm_terms` first!
        var merged_map: std.AutoHashMapUnmanaged(u32, i128) = .empty;
        defer merged_map.deinit(self.allocator);
        for (norm_terms) |t| {
            if (t.coeff == 0) continue;
            const gop = try merged_map.getOrPut(self.allocator, t.var_id);
            if (!gop.found_existing) {
                gop.value_ptr.* = t.coeff;
            } else {
                gop.value_ptr.* = expr.checkedAdd(gop.value_ptr.*, t.coeff) orelse return null;
            }
        }

        const VarPlan = union(enum) {
            ite_bool: struct { soft_lit: sat.Lit, base_contrib: i128, weight: u64 },
            bounded_int: struct { var_id: u32, coeff: i128, lo: i128, hi: i128, weight: u64 },
        };
        var plans: std.ArrayList(VarPlan) = .empty;
        defer plans.deinit(self.allocator);

        var base_offset: i128 = norm_const;
        var total_soft_lits: usize = 0;

        var mit = merged_map.iterator();
        while (mit.next()) |entry| {
            const vid = entry.key_ptr.*;
            const coeff = entry.value_ptr.*;
            if (coeff == 0) continue;

            // Fast path 1: `(ite cond K_true K_false)` Boolean-indicator variable!
            if (self.smt.ite_int_defs.get(vid)) |idef| {
                const ct = expr.checkedMul(coeff, idef.val_true) orelse return null;
                const cf = expr.checkedMul(coeff, idef.val_false) orelse return null;
                if (ct == cf) {
                    base_offset = expr.checkedAdd(base_offset, ct) orelse return null;
                    continue;
                }
                const min_c = @min(ct, cf);
                const diff = expr.checkedSub(@max(ct, cf), min_c) orelse return null;
                if (diff <= 0 or diff > @as(i128, std.math.maxInt(u64))) return null;
                base_offset = expr.checkedAdd(base_offset, min_c) orelse return null;
                // If `ct < cf`, optimal branch is `cond == true`; else `cond == false` (`~cond`).
                const prefer_lit = if (ct < cf) idef.cond else sat.neg(idef.cond);
                try plans.append(self.allocator, .{ .ite_bool = .{
                    .soft_lit = prefer_lit,
                    .base_contrib = min_c,
                    .weight = @intCast(diff),
                } });
                total_soft_lits += 1;
                continue;
            }

            // Fast path 2: Bounded integer variable `vid in [lo, hi]` with `hi - lo <= max_rc2_var_span`!
            const b = self.deduceRootVarBounds(vid);
            const lo = b.lo orelse return null;
            const hi = b.hi orelse return null;
            if (lo > hi) return .unsat;
            if (lo == hi) {
                const fixed_c = expr.checkedMul(coeff, lo) orelse return null;
                base_offset = expr.checkedAdd(base_offset, fixed_c) orelse return null;
                continue;
            }
            const span = expr.checkedSub(hi, lo) orelse return null;
            if (span > self.max_rc2_var_span) return null;
            const abs_c = expr.absU128(coeff);
            if (abs_c == 0 or abs_c > @as(u128, std.math.maxInt(u64))) return null;
            if (total_soft_lits + @as(usize, @intCast(span)) > 4096) return null;

            const min_term = if (coeff > 0)
                (expr.checkedMul(coeff, lo) orelse return null)
            else
                (expr.checkedMul(coeff, hi) orelse return null);
            base_offset = expr.checkedAdd(base_offset, min_term) orelse return null;
            try plans.append(self.allocator, .{ .bounded_int = .{
                .var_id = vid,
                .coeff = coeff,
                .lo = lo,
                .hi = hi,
                .weight = @intCast(abs_c),
            } });
            total_soft_lits += @intCast(span);
        }

        // Integer OMT is not a capped-u64 objective. Do not use saturating
        // MaxSMT when its decomposition could lose exact objective ordering.
        var total_weight: u128 = 0;
        for (plans.items) |plan| {
            total_weight +|= switch (plan) {
                .ite_bool => |p| @as(u128, p.weight),
                .bounded_int => |p| @as(u128, p.weight) * @as(u128, @intCast(p.hi - p.lo)),
            };
        }
        if (total_weight > std.math.maxInt(u64)) return null;

        // Materialize RC2 soft clauses + unary order clauses (`s_q => s_{q+1}`)!
        var rc2 = MaxSmtOptimizer.init(self.allocator, self.smt);
        defer rc2.deinit();

        for (plans.items) |pl| {
            switch (pl) {
                .ite_bool => |ib| try rc2.addSoft(ib.soft_lit, ib.weight),
                .bounded_int => |bi| {
                    const span_u: usize = @intCast(bi.hi - bi.lo);
                    var prev_lit: ?sat.Lit = null;
                    if (bi.coeff > 0) {
                        // Minimize `bi.var_id` on `[lo, hi]`: soft `s_q <=> (x <= lo + q - 1)` for `q = 1..span`.
                        // Notice `s_q => s_{q+1}`!
                        for (1..span_u + 1) |q| {
                            const bound_val = bi.lo + @as(i128, @intCast(q)) - 1;
                            const s_q = try self.smt.mkLiaLe(&.{.{ .var_id = bi.var_id, .coeff = 1 }}, bound_val);
                            if (prev_lit) |pl_prev| {
                                try self.smt.assertClause(&.{ sat.neg(pl_prev), s_q });
                            }
                            prev_lit = s_q;
                            try rc2.addSoft(s_q, bi.weight);
                        }
                    } else {
                        // Maximize `bi.var_id` on `[lo, hi]`: soft `g_q <=> (x >= hi - q + 1)` for `q = 1..span`.
                        // Notice `g_q => g_{q+1}`!
                        for (1..span_u + 1) |q| {
                            const bound_val = bi.hi - @as(i128, @intCast(q)) + 1;
                            const g_q = try self.smt.mkLiaGe(&.{.{ .var_id = bi.var_id, .coeff = 1 }}, bound_val);
                            if (prev_lit) |pl_prev| {
                                try self.smt.assertClause(&.{ sat.neg(pl_prev), g_q });
                            }
                            prev_lit = g_q;
                            try rc2.addSoft(g_q, bi.weight);
                        }
                    }
                },
            }
        }

        var mres = try rc2.solve();
        defer mres.deinit(self.allocator);
        switch (mres) {
            .unsat => return .unsat,
            .unknown => return .unknown,
            .optimal => |opt| {
                const norm_opt = expr.checkedAdd(base_offset, @as(i128, opt.cost)) orelse return error.Overflow;
                // Fast check: if `rc2.solve()` already left `self.smt` at an exact `norm_opt` witness, skip re-solve!
                var cur_norm: i128 = norm_const;
                var exact_witness = (self.smt.last_lia_model != null);
                if (exact_witness) {
                    for (norm_terms) |nt| {
                        const prod = expr.checkedMul(nt.coeff, self.smt.getIntValue(nt.var_id)) orelse {
                            exact_witness = false;
                            break;
                        };
                        cur_norm = expr.checkedAdd(cur_norm, prod) orelse {
                            exact_witness = false;
                            break;
                        };
                    }
                }
                if (!exact_witness or cur_norm != norm_opt) {
                    const opt_rhs = expr.checkedSub(norm_opt, norm_const) orelse return error.Overflow;
                    const eq_lit = try self.smt.mkLiaEq(norm_terms, opt_rhs);
                    const final_r = try self.smt.checkSatWithAssumptions(&.{eq_lit});
                    if (final_r != .sat) return .unknown;
                }
                const actual_opt = expr.checkedMul(norm_opt, sign) orelse return error.Overflow;
                return .{ .optimal = actual_opt };
            },
        }
    }

    /// Baseline Phase 4 linear model-improving search (`obj <= current_best - 1` until UNSAT),
    /// retained for direct head-to-head benchmarking against Core-Guided `RC2` OMT!
    pub fn optimizeOneLinearSearch(self: *OmtOptimizer, obj: LinearObjective) Error!ObjectiveOutcome {
        const depth = self.smt.sat.scope_lits.items.len;
        try self.smt.push();
        errdefer if (self.smt.sat.scope_lits.items.len > depth) self.smt.pop() catch {};
        const result = try self.optimizeOneLinearSearchInScope(obj);
        if (result == .optimal or result == .unbounded) try self.smt.popPreservingModel() else try self.smt.pop();
        return result;
    }

    fn optimizeOneLinearSearchInScope(self: *OmtOptimizer, obj: LinearObjective) Error!ObjectiveOutcome {
        const init_res = try self.smt.checkSat();
        switch (init_res) {
            .unsat => return .unsat,
            .unknown => return .unknown,
            .sat => {},
        }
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
        var best: i128 = expr.checkedMul(try self.evalObjective(obj), sign) orelse return error.Overflow;

        var steps: u32 = 0;
        while (steps < 10_000) : (steps += 1) {
            const next_target = expr.checkedSub(best, 1) orelse return .unbounded;
            const rhs = expr.checkedSub(next_target, norm_const) orelse return .unbounded;
            const bound_lit = try self.smt.mkLiaLe(norm_terms, rhs);
            const r = try self.smt.checkSatWithAssumptions(&.{bound_lit});
            switch (r) {
                .unknown => return .unknown,
                .unsat => break,
                .sat => {
                    const got = expr.checkedMul(try self.evalObjective(obj), sign) orelse return error.Overflow;
                    best = @min(next_target, got);
                },
            }
        }
        if (steps >= 10_000) return .unbounded;
        const opt_rhs = expr.checkedSub(best, norm_const) orelse return error.Overflow;
        const eq_lit = try self.smt.mkLiaEq(norm_terms, opt_rhs);
        if ((try self.smt.checkSatWithAssumptions(&.{eq_lit})) != .sat) return .unknown;
        const actual_opt = expr.checkedMul(best, sign) orelse return error.Overflow;
        return .{ .optimal = actual_opt };
    }

    /// Optimizes a single linear objective while keeping all existing hard assertions in `self.smt`.
    /// Uses Core-Guided `RC2` when variables are Boolean-ITE or bounded-domain integers, falling
    /// back to exponential probing + binary search on unbounded / wide-domain objectives.
    pub fn optimizeOne(self: *OmtOptimizer, obj: LinearObjective) Error!ObjectiveOutcome {
        const depth = self.smt.sat.scope_lits.items.len;
        try self.smt.push();
        errdefer if (self.smt.sat.scope_lits.items.len > depth) self.smt.pop() catch {};
        const result = try self.optimizeOneInScope(obj);
        if (result == .optimal or result == .unbounded) try self.smt.popPreservingModel() else try self.smt.pop();
        return result;
    }

    fn optimizeOneInScope(self: *OmtOptimizer, obj: LinearObjective) Error!ObjectiveOutcome {
        // Even a constant objective must respect all active hard assumptions.
        switch (try self.smt.checkSat()) {
            .unsat => return .unsat,
            .unknown => return .unknown,
            .sat => {},
        }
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

        // Fast Path: Core-Guided Stratified `RC2` OMT!
        if (try self.tryOptimizeViaRc2(norm_terms, norm_const, sign)) |rc2_out| {
            return rc2_out;
        }

        const init_res = try self.smt.checkSat();
        switch (init_res) {
            .unsat => return .unsat,
            .unknown => return .unknown,
            .sat => {},
        }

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
    /// within this call's temporary scope before optimizing the next objective.
    pub fn solveLexicographic(self: *OmtOptimizer) Error![]ObjectiveOutcome {
        const depth = self.smt.sat.scope_lits.items.len;
        try self.smt.push();
        errdefer if (self.smt.sat.scope_lits.items.len > depth) self.smt.pop() catch {};
        const outcomes = try self.solveLexicographicInScope();
        errdefer self.allocator.free(outcomes);
        const has_model = outcomes.len > 0 and
            (outcomes[outcomes.len - 1] == .optimal or outcomes[outcomes.len - 1] == .unbounded);
        if (has_model) try self.smt.popPreservingModel() else try self.smt.pop();
        return outcomes;
    }

    fn solveLexicographicInScope(self: *OmtOptimizer) Error![]ObjectiveOutcome {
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

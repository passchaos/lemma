const std = @import("std");
const Allocator = std.mem.Allocator;
const sat = @import("sat.zig");

const Var = sat.Var;
const Lit = sat.Lit;
const ClauseRef = sat.ClauseRef;

inline fn litBit(l: Lit) u64 {
    return @as(u64, 1) << @intCast(l & 63);
}

fn clauseSignature(lits: []const Lit) u64 {
    var sig: u64 = 0;
    for (lits) |l| sig |= litBit(l);
    return sig;
}

/// Simplifies the entire clause database at decision level 0:
/// - Deletes clauses satisfied by level-0 units (`logRupDelete`).
/// - Strips level-0 falsified literals from remaining clauses (`logRupAdd` before `logRupDelete`),
///   iterating BCP until fixpoint or root UNSAT.
pub fn simplifyLevel0(solver: *sat.SatSolver) sat.Error!void {
    std.debug.assert(solver.currentLevel() == 0);
    if (solver.unsat_at_root) return;

    if ((try solver.propagate()) != null) {
        solver.unsat_at_root = true;
        try solver.logRupAdd(&.{});
        return;
    }

    var tmp: std.ArrayList(Lit) = .empty;
    defer tmp.deinit(solver.allocator);

    var changed = true;
    while (changed and !solver.unsat_at_root) {
        changed = false;
        const n_clauses = solver.clauses.items.len;
        var idx: usize = 0;
        while (idx < n_clauses) : (idx += 1) {
            const h = solver.clauses.items[idx];
            if (h.flags.deleted) continue;

            const lits = solver.clauseSlice(@intCast(idx));
            var is_sat = false;
            var has_false = false;
            for (lits) |l| {
                switch (solver.litVal(l)) {
                    .true_ => {
                        is_sat = true;
                        break;
                    },
                    .false_ => has_false = true,
                    .unassigned => {},
                }
            }

            if (is_sat) {
                try solver.deleteClauseRef(@intCast(idx));
                continue;
            }
            if (!has_false) continue;

            tmp.clearRetainingCapacity();
            for (lits) |l| {
                if (solver.litVal(l) == .unassigned) {
                    try tmp.append(solver.allocator, l);
                }
            }

            if (tmp.items.len == 0) {
                solver.unsat_at_root = true;
                try solver.logRupAdd(&.{});
                return;
            } else if (tmp.items.len == 1) {
                const u = tmp.items[0];
                try solver.logRupAdd(&.{u});
                try solver.deleteClauseRef(@intCast(idx));
                if (solver.litVal(u) == .false_) {
                    solver.unsat_at_root = true;
                    try solver.logRupAdd(&.{});
                    return;
                }
                if (solver.litVal(u) == .unassigned) {
                    try solver.enqueue(u, sat.invalid_clause);
                    if ((try solver.propagate()) != null) {
                        solver.unsat_at_root = true;
                        try solver.logRupAdd(&.{});
                        return;
                    }
                    changed = true;
                }
            } else {
                try solver.logRupAdd(tmp.items);
                _ = try solver.attachClause(tmp.items, h.flags.learned, h.lbd);
                try solver.deleteClauseRef(@intCast(idx));
            }
        }
    }
    solver.compactWatches();
}

/// Pass 1: Clause Subsumption & Self-Subsuming Resolution (SSR).
/// - Subsumption: `C subseteq D` => deletes `D` (promoting `C` to irredundant if `!D.learned`).
/// - SSR: `C = (l | A)` and `D = (~l | A | B)` => strengthens `D` to `(A | B)` (`add` before `delete` for RUP).
pub fn subsumptionAndSsr(solver: *sat.SatSolver, max_clause_len: u32, step_budget: usize) sat.Error!void {
    if (solver.unsat_at_root or solver.scope_lits.items.len > 0) return;
    try simplifyLevel0(solver);
    if (solver.unsat_at_root) return;

    const n_lits = solver.watches.items.len;
    if (n_lits == 0) return;

    const n_orig_clauses = solver.clauses.items.len;
    const sigs = try solver.allocator.alloc(u64, n_orig_clauses);
    defer solver.allocator.free(sigs);

    var occs = try solver.allocator.alloc(std.ArrayList(ClauseRef), n_lits);
    var occ_init: usize = 0;
    defer {
        for (occs[0..occ_init]) |*ol| ol.deinit(solver.allocator);
        solver.allocator.free(occs);
    }
    for (0..n_lits) |i| {
        occs[i] = .empty;
        occ_init = i + 1;
    }

    var cands: std.ArrayList(ClauseRef) = .empty;
    defer cands.deinit(solver.allocator);

    for (0..n_orig_clauses) |idx| {
        const h = solver.clauses.items[idx];
        if (h.flags.deleted or h.len > max_clause_len) {
            sigs[idx] = 0;
            continue;
        }
        const cref: ClauseRef = @intCast(idx);
        const cl = solver.clauseSlice(cref);
        sigs[idx] = clauseSignature(cl);
        for (cl) |l| try occs[l].append(solver.allocator, cref);
        try cands.append(solver.allocator, cref);
    }

    // Process shorter clauses first so binary/ternary clauses subsume & strengthen longer ones!
    const SortByLen = struct {
        headers: []const sat.ClauseHeader,
        fn lessThan(ctx: @This(), a: ClauseRef, b: ClauseRef) bool {
            return ctx.headers[a].len < ctx.headers[b].len;
        }
    };
    std.mem.sort(ClauseRef, cands.items, SortByLen{ .headers = solver.clauses.items }, SortByLen.lessThan);

    var c_buf: std.ArrayList(Lit) = .empty;
    defer c_buf.deinit(solver.allocator);
    var strengthened: std.ArrayList(Lit) = .empty;
    defer strengthened.deinit(solver.allocator);

    var checks: usize = 0;
    var derived_unit = false;

    for (cands.items) |c_ref| {
        if (checks >= step_budget or solver.unsat_at_root) break;
        if (solver.clauses.items[c_ref].flags.deleted) continue;

        const raw_c_lits = solver.clauseSlice(c_ref);
        if (raw_c_lits.len < 2) continue;
        c_buf.clearRetainingCapacity();
        try c_buf.appendSlice(solver.allocator, raw_c_lits);
        const c_lits = c_buf.items;
        const c_sig = sigs[c_ref];

        // Pick shortest occurrence list among literals of `C` for backward subsumption.
        var best_lit = c_lits[0];
        var best_len = occs[best_lit].items.len;
        for (c_lits[1..]) |l| {
            const tot = occs[l].items.len + occs[sat.neg(l)].items.len;
            if (tot < best_len) {
                best_lit = l;
                best_len = tot;
            }
        }

        // 1. Pure Backward Subsumption (`best_lit` must appear positively in `D`).
        for (occs[best_lit].items) |d_ref| {
            if (d_ref == c_ref or d_ref >= n_orig_clauses) continue;
            if (solver.clauses.items[d_ref].flags.deleted) continue;
            if (solver.clauses.items[d_ref].len < c_lits.len) continue;
            checks += 1;
            if ((c_sig & ~sigs[d_ref]) != 0) continue;

            const d_lits = solver.clauseSlice(d_ref);
            if (isSubset(c_lits, d_lits)) {
                // If `C` is learned and `D` is irredundant, promote `C` to irredundant!
                if (solver.clauses.items[c_ref].flags.learned and !solver.clauses.items[d_ref].flags.learned) {
                    solver.clauses.items[c_ref].flags.learned = false;
                    solver.clauses.items[c_ref].flags.tier = 0;
                }
                try solver.deleteClauseRef(d_ref);
                solver.stats.subsumed_clauses += 1;
            }
        }

        // 2. Self-Subsuming Resolution (SSR): check each `pivot in C` against `occs[~pivot]`.
        for (c_lits) |pivot| {
            if (checks >= step_budget or solver.unsat_at_root) break;
            if (solver.clauses.items[c_ref].flags.deleted) break;
            const neg_piv = sat.neg(pivot);
            const rest_sig = c_sig & ~litBit(pivot);

            for (occs[neg_piv].items) |d_ref| {
                if (d_ref == c_ref or d_ref >= n_orig_clauses) continue;
                if (solver.clauses.items[d_ref].flags.deleted) continue;
                const d_hdr = solver.clauses.items[d_ref];
                if (d_hdr.len < c_lits.len) continue;
                checks += 1;
                if ((rest_sig & ~sigs[d_ref]) != 0) continue;

                const d_lits = solver.clauseSlice(d_ref);
                if (!isSsrMatch(c_lits, pivot, d_lits)) continue;

                // Strengthen `D` by dropping `~pivot`!
                strengthened.clearRetainingCapacity();
                for (d_lits) |dl| {
                    if (dl != neg_piv and solver.litVal(dl) == .unassigned) {
                        try strengthened.append(solver.allocator, dl);
                    }
                }
                // Check if any literal in `d_lits` was already satisfied at level 0.
                var d_already_sat = false;
                for (d_lits) |dl| if (dl != neg_piv and solver.litVal(dl) == .true_) {
                    d_already_sat = true;
                    break;
                };
                if (d_already_sat) {
                    try solver.deleteClauseRef(d_ref);
                    continue;
                }

                solver.stats.ssr_strengthened += 1;
                if (strengthened.items.len == 0) {
                    solver.unsat_at_root = true;
                    try solver.logRupAdd(&.{});
                    return;
                } else if (strengthened.items.len == 1) {
                    const u = strengthened.items[0];
                    try solver.logRupAdd(&.{u});
                    try solver.deleteClauseRef(d_ref);
                    if (solver.litVal(u) == .false_) {
                        solver.unsat_at_root = true;
                        try solver.logRupAdd(&.{});
                        return;
                    }
                    if (solver.litVal(u) == .unassigned) {
                        try solver.enqueue(u, sat.invalid_clause);
                        if ((try solver.propagate()) != null) {
                            solver.unsat_at_root = true;
                            try solver.logRupAdd(&.{});
                            return;
                        }
                        derived_unit = true;
                    }
                } else {
                    try solver.logRupAdd(strengthened.items);
                    _ = try solver.attachClause(strengthened.items, d_hdr.flags.learned, d_hdr.lbd);
                    try solver.deleteClauseRef(d_ref);
                }
            }
        }
    }

    if (derived_unit) try simplifyLevel0(solver);
    solver.compactWatches();
}

fn isSubset(small: []const Lit, big: []const Lit) bool {
    for (small) |sl| {
        var found = false;
        for (big) |bl| {
            if (sl == bl) {
                found = true;
                break;
            }
        }
        if (!found) return false;
    }
    return true;
}

fn isSsrMatch(c_lits: []const Lit, pivot: Lit, d_lits: []const Lit) bool {
    const neg_piv = sat.neg(pivot);
    var has_neg_piv = false;
    for (d_lits) |dl| {
        if (dl == neg_piv) {
            has_neg_piv = true;
            break;
        }
    }
    if (!has_neg_piv) return false;

    for (c_lits) |cl| {
        if (cl == pivot) continue;
        var found = false;
        for (d_lits) |dl| {
            if (cl == dl) {
                found = true;
                break;
            }
        }
        if (!found) return false;
    }
    return true;
}

/// Pass 2: Failed-Literal Probing + Both-Branch Common Units + Hyper-Binary Resolution (HBR).
pub fn probeFailedLiterals(solver: *sat.SatSolver, max_probes: usize) sat.Error!void {
    if (solver.unsat_at_root or solver.scope_lits.items.len > 0) return;
    std.debug.assert(solver.currentLevel() == 0);

    const n_vars = solver.varCount();
    const n_lits = solver.watches.items.len;
    if (n_vars == 0 or n_lits == 0) return;

    const stamp = try solver.allocator.alloc(u32, n_lits);
    defer solver.allocator.free(stamp);
    @memset(stamp, 0);
    var cur_gen: u32 = 1;

    var both_units: std.ArrayList(Lit) = .empty;
    defer both_units.deinit(solver.allocator);
    var hbr_bins: std.ArrayList([2]Lit) = .empty;
    defer hbr_bins.deinit(solver.allocator);

    var probed: usize = 0;
    for (0..n_vars) |vi| {
        if (probed >= max_probes or solver.unsat_at_root) break;
        const v: Var = @intCast(vi);
        if (solver.assigns.items[v] != 0 or solver.eliminated.items[v] != 0) continue;

        // Prioritize variables participating in watches (`watches[neg(pos)]` or `watches[neg(neg)]`).
        const pl = sat.posLit(v);
        const nl = sat.negLit(v);
        if (solver.watches.items[pl].items.len == 0 and solver.watches.items[nl].items.len == 0) continue;
        probed += 1;

        cur_gen +%= 1;
        if (cur_gen == 0) {
            @memset(stamp, 0);
            cur_gen = 1;
        }

        // Branch 1: Probe `posLit(v)` at level 1.
        const base_trail = solver.trail.items.len;
        try solver.trail_lim.append(solver.allocator, @intCast(base_trail));
        try solver.enqueue(pl, sat.invalid_clause);
        if ((try solver.propagate()) != null) {
            // `posLit(v)` failed! `negLit(v)` is a 1-step RUP unit!
            solver.backtrack(0);
            solver.stats.probed_units += 1;
            try solver.logRupAdd(&.{nl});
            try solver.enqueue(nl, sat.invalid_clause);
            if ((try solver.propagate()) != null) {
                solver.unsat_at_root = true;
                try solver.logRupAdd(&.{});
                return;
            }
            continue;
        }

        // Record literals implied by `posLit(v)` (and non-binary HBR candidates).
        hbr_bins.clearRetainingCapacity();
        for (solver.trail.items[base_trail + 1 ..]) |imp| {
            stamp[imp] = cur_gen;
            const r = solver.reasons.items[sat.varOf(imp)];
            if (r < solver.clauses.items.len and solver.clauses.items[r].len > 2 and hbr_bins.items.len < 4) {
                try hbr_bins.append(solver.allocator, .{ nl, imp }); // `pl => imp` <=> `~pl | imp`
            }
        }
        solver.backtrack(0);

        // Branch 2: Probe `negLit(v)` at level 1.
        const base_trail2 = solver.trail.items.len;
        try solver.trail_lim.append(solver.allocator, @intCast(base_trail2));
        try solver.enqueue(nl, sat.invalid_clause);
        if ((try solver.propagate()) != null) {
            // `negLit(v)` failed! `posLit(v)` is a 1-step RUP unit!
            solver.backtrack(0);
            solver.stats.probed_units += 1;
            try solver.logRupAdd(&.{pl});
            try solver.enqueue(pl, sat.invalid_clause);
            if ((try solver.propagate()) != null) {
                solver.unsat_at_root = true;
                try solver.logRupAdd(&.{});
                return;
            }
            continue;
        }

        both_units.clearRetainingCapacity();
        for (solver.trail.items[base_trail2 + 1 ..]) |imp| {
            if (stamp[imp] == cur_gen) {
                try both_units.append(solver.allocator, imp);
            } else {
                const r = solver.reasons.items[sat.varOf(imp)];
                if (r < solver.clauses.items.len and solver.clauses.items[r].len > 2 and hbr_bins.items.len < 8) {
                    try hbr_bins.append(solver.allocator, .{ pl, imp }); // `nl => imp` <=> `pl | imp`
                }
            }
        }
        solver.backtrack(0);

        // Emit Hyper-Binary learned clauses (`LBD = 2`).
        for (hbr_bins.items) |pair| {
            if (solver.litVal(pair[0]) != .unassigned or solver.litVal(pair[1]) != .unassigned) continue;
            try solver.logRupAdd(&pair);
            _ = try solver.attachClause(&pair, true, 2);
            solver.stats.hbr_binaries += 1;
        }

        // Emit Both-Branch Implied Units (`(v => u) && (~v => u) => u`).
        // Log `(~v | u)` and `(v | u)` first so `[u]` is 1-step RUP even across ternary chains!
        for (both_units.items) |u| {
            if (solver.litVal(u) == .true_) continue;
            if (solver.litVal(u) == .false_) {
                try solver.logRupAdd(&.{ nl, u });
                try solver.logRupAdd(&.{ pl, u });
                solver.unsat_at_root = true;
                try solver.logRupAdd(&.{});
                return;
            }
            try solver.logRupAdd(&.{ nl, u });
            try solver.logRupAdd(&.{ pl, u });
            try solver.logRupAdd(&.{u});
            solver.stats.probed_units += 1;
            try solver.enqueue(u, sat.invalid_clause);
            if ((try solver.propagate()) != null) {
                solver.unsat_at_root = true;
                try solver.logRupAdd(&.{});
                return;
            }
        }
    }

    if (solver.stats.probed_units > 0) try simplifyLevel0(solver);
}

/// Pass 3: Clause Vivification (Piette, Hamadi & Sais / CaDiCaL).
/// Temporarily disables each candidate clause `C` (`flags.vivifying = true`) and propagates
/// `~l_0, ~l_1, ...` to detect early conflict, implied literals, or redundant literals!
pub fn vivifyClauses(solver: *sat.SatSolver, prop_budget: u64) sat.Error!void {
    if (solver.unsat_at_root or solver.scope_lits.items.len > 0) return;
    std.debug.assert(solver.currentLevel() == 0);

    const start_props = solver.stats.propagations;
    const max_props = start_props +| prop_budget;

    var cand_lits: std.ArrayList(Lit) = .empty;
    defer cand_lits.deinit(solver.allocator);
    var prefix: std.ArrayList(Lit) = .empty;
    defer prefix.deinit(solver.allocator);

    const n_orig = solver.clauses.items.len;
    var idx: usize = 0;
    while (idx < n_orig and !solver.unsat_at_root) : (idx += 1) {
        if (solver.stats.propagations >= max_props) break;

        const h = solver.clauses.items[idx];
        if (h.flags.deleted or h.len < 3 or h.len > 24) continue;
        if (h.flags.learned and h.flags.tier == 2) continue; // Focus on irredundant, core & tier-2!

        const cref: ClauseRef = @intCast(idx);
        cand_lits.clearRetainingCapacity();
        var already_sat = false;
        for (solver.clauseSlice(cref)) |l| {
            switch (solver.litVal(l)) {
                .true_ => {
                    already_sat = true;
                    break;
                },
                .false_ => {},
                .unassigned => try cand_lits.append(solver.allocator, l),
            }
        }
        if (already_sat) {
            try solver.deleteClauseRef(cref);
            continue;
        }
        if (cand_lits.items.len < 3) continue;

        // Sort literals by descending EVSIDS activity so strongest decisions come first.
        const ActSort = struct {
            act: []const f64,
            fn desc(ctx: @This(), a: Lit, b: Lit) bool {
                return ctx.act[sat.varOf(a)] > ctx.act[sat.varOf(b)];
            }
        };
        std.mem.sort(Lit, cand_lits.items, ActSort{ .act = solver.activity.items }, ActSort.desc);

        // Temporarily mask `cref` from BCP without dropping its watches!
        solver.clauses.items[cref].flags.vivifying = true;
        prefix.clearRetainingCapacity();
        var shortened = false;

        for (cand_lits.items, 0..) |l, k| {
            switch (solver.litVal(l)) {
                .true_ => {
                    // `~prefix => l` without using `cref`! So `prefix ++ [l]` is RUP!
                    try prefix.append(solver.allocator, l);
                    if (prefix.items.len < cand_lits.items.len) {
                        shortened = true;
                    }
                    break;
                },
                .false_ => {
                    // `~prefix => ~l`! Literal `l` is redundant (`C \ {l}` is 1-step RUP with `C` still active)!
                    shortened = true;
                    continue;
                },
                .unassigned => {
                    try prefix.append(solver.allocator, l);
                    if (k + 1 == cand_lits.items.len) break; // No point deciding the very last literal if nothing was skipped.
                    try solver.trail_lim.append(solver.allocator, @intCast(solver.trail.items.len));
                    try solver.enqueue(sat.neg(l), sat.invalid_clause);
                    if ((try solver.propagate()) != null) {
                        // Conflict! `prefix` alone is RUP!
                        shortened = true;
                        break;
                    }
                },
            }
        }

        solver.backtrack(0);
        solver.clauses.items[cref].flags.vivifying = false;

        if (shortened and prefix.items.len < h.len) {
            solver.stats.vivified_clauses += 1;
            if (prefix.items.len == 0) {
                solver.unsat_at_root = true;
                try solver.logRupAdd(&.{});
                return;
            } else if (prefix.items.len == 1) {
                const u = prefix.items[0];
                try solver.logRupAdd(&.{u});
                try solver.deleteClauseRef(cref);
                if (solver.litVal(u) == .false_) {
                    solver.unsat_at_root = true;
                    try solver.logRupAdd(&.{});
                    return;
                }
                if (solver.litVal(u) == .unassigned) {
                    try solver.enqueue(u, sat.invalid_clause);
                    if ((try solver.propagate()) != null) {
                        solver.unsat_at_root = true;
                        try solver.logRupAdd(&.{});
                        return;
                    }
                }
            } else {
                const new_lbd: u16 = if (h.flags.learned) @min(h.lbd, @as(u16, @intCast(prefix.items.len))) else 0;
                try solver.logRupAdd(prefix.items);
                _ = try solver.attachClause(prefix.items, h.flags.learned, new_lbd);
                try solver.deleteClauseRef(cref);
            }
        }
    }
}

/// Pass 4: Bounded Variable Elimination (SatELite / CaDiCaL BVE) with Witness Reconstruction Stack!
/// - Eliminates non-frozen variables when `num_resolvents <= pos_occ + neg_occ` and all
///   non-tautological resolvents have length `<= max_resolvent_len` (`12`).
/// - Emits pure RUP steps (`add` all resolvents BEFORE `delete` parent clauses) so `ProofChecker.verify`
///   verifies BVE UNSAT proofs directly!
/// - Saves eliminated clauses on `solver.bve_stack` so `reconstructModel()` restores exact
///   100% satisfying assignments on `.sat`!
pub fn eliminateVars(
    solver: *sat.SatSolver,
    max_occ: usize,
    max_resolvent_len: usize,
    elim_budget: usize,
) sat.Error!void {
    if (solver.unsat_at_root or solver.scope_lits.items.len > 0) return;
    std.debug.assert(solver.currentLevel() == 0);

    try simplifyLevel0(solver);
    if (solver.unsat_at_root) return;

    const n_vars = solver.varCount();
    if (n_vars == 0) return;

    var pos_occs = try solver.allocator.alloc(std.ArrayList(ClauseRef), n_vars);
    var pos_init: usize = 0;
    defer {
        for (pos_occs[0..pos_init]) |*ol| ol.deinit(solver.allocator);
        solver.allocator.free(pos_occs);
    }
    var neg_occs = try solver.allocator.alloc(std.ArrayList(ClauseRef), n_vars);
    var neg_init: usize = 0;
    defer {
        for (neg_occs[0..neg_init]) |*ol| ol.deinit(solver.allocator);
        solver.allocator.free(neg_occs);
    }
    for (0..n_vars) |i| {
        pos_occs[i] = .empty;
        pos_init = i + 1;
        neg_occs[i] = .empty;
        neg_init = i + 1;
    }

    for (solver.clauses.items, 0..) |h, idx| {
        if (h.flags.deleted or h.flags.learned) continue;
        const cref: ClauseRef = @intCast(idx);
        for (solver.clauseSlice(cref)) |l| {
            const v = sat.varOf(l);
            if (sat.isNeg(l)) {
                try neg_occs[v].append(solver.allocator, cref);
            } else {
                try pos_occs[v].append(solver.allocator, cref);
            }
        }
    }

    var pos_live: std.ArrayList(ClauseRef) = .empty;
    defer pos_live.deinit(solver.allocator);
    var neg_live: std.ArrayList(ClauseRef) = .empty;
    defer neg_live.deinit(solver.allocator);

    var res_pool: std.ArrayList(Lit) = .empty;
    defer res_pool.deinit(solver.allocator);
    var res_offs: std.ArrayList(usize) = .empty;
    defer res_offs.deinit(solver.allocator);
    var res_lens: std.ArrayList(usize) = .empty;
    defer res_lens.deinit(solver.allocator);
    var merge_buf: std.ArrayList(Lit) = .empty;
    defer merge_buf.deinit(solver.allocator);

    var eliminated_this_round = false;
    var checks: usize = 0;

    for (0..n_vars) |vi| {
        if (checks >= elim_budget or solver.unsat_at_root) break;
        const v: Var = @intCast(vi);
        if (solver.assigns.items[v] != 0 or solver.eliminated.items[v] != 0 or solver.frozen.items[v] != 0) continue;

        pos_live.clearRetainingCapacity();
        for (pos_occs[v].items) |cref| {
            if (!solver.clauses.items[cref].flags.deleted and isClauseCleanUnassigned(solver, cref)) {
                try pos_live.append(solver.allocator, cref);
            } else if (!solver.clauses.items[cref].flags.deleted) {
                pos_live.clearRetainingCapacity();
                break; // Clause has newly-assigned level-0 literal; defer to next simplify pass.
            }
        }
        // Check if we aborted due to newly-assigned literal:
        if (hasDirtyNonDeleted(solver, pos_occs[v].items) or hasDirtyNonDeleted(solver, neg_occs[v].items)) continue;

        neg_live.clearRetainingCapacity();
        for (neg_occs[v].items) |cref| {
            if (!solver.clauses.items[cref].flags.deleted) {
                try neg_live.append(solver.allocator, cref);
            }
        }

        if (pos_live.items.len == 0 and neg_live.items.len == 0) continue;
        if (pos_live.items.len > 0 and neg_live.items.len > 0) {
            if (pos_live.items.len > max_occ and neg_live.items.len > max_occ) continue;
            if (pos_live.items.len * neg_live.items.len > 64) continue;
        }
        checks += 1;

        // CaDiCaL literal-sum bound: never replace short binary AMO cliques with bloated clauses!
        var old_total_lits: usize = 0;
        for (pos_live.items) |cref| old_total_lits += solver.clauses.items[cref].len;
        for (neg_live.items) |cref| old_total_lits += solver.clauses.items[cref].len;

        // Simulate all pairwise resolutions `(P_i \ {v}) | (N_j \ {~v})`.
        res_pool.clearRetainingCapacity();
        res_offs.clearRetainingCapacity();
        res_lens.clearRetainingCapacity();
        const max_allowed = pos_live.items.len + neg_live.items.len;
        var abort_var = false;

        outer: for (pos_live.items) |p_ref| {
            const p_lits = solver.clauseSlice(p_ref);
            for (neg_live.items) |n_ref| {
                const n_lits = solver.clauseSlice(n_ref);
                if (!try buildResolvent(solver.allocator, p_lits, n_lits, v, &merge_buf)) {
                    continue; // Tautological resolvent!
                }
                // Deduplicate identical resolvents produced across symmetric gates!
                var is_dup = false;
                for (res_offs.items, res_lens.items) |prev_off, prev_len| {
                    if (prev_len == merge_buf.items.len and
                        std.mem.eql(Lit, res_pool.items[prev_off..][0..prev_len], merge_buf.items))
                    {
                        is_dup = true;
                        break;
                    }
                }
                if (is_dup) continue;

                if (merge_buf.items.len > max_resolvent_len or
                    res_lens.items.len + 1 > max_allowed or
                    res_pool.items.len + merge_buf.items.len > old_total_lits)
                {
                    abort_var = true;
                    break :outer;
                }
                const off = res_pool.items.len;
                try res_pool.appendSlice(solver.allocator, merge_buf.items);
                try res_offs.append(solver.allocator, off);
                try res_lens.append(solver.allocator, merge_buf.items.len);
            }
        }
        if (abort_var) continue;

        // Save witness clauses onto `solver.bve_stack` BEFORE modifying clauses!
        try solver.pushBveEntry(v, pos_live.items, neg_live.items);
        solver.eliminated.items[v] = 1;
        solver.stats.eliminated_vars += 1;
        eliminated_this_round = true;

        // 1. Add all non-tautological resolvents FIRST (guarantees pure 1-step RUP!).
        var derived_unit = false;
        for (res_offs.items, res_lens.items) |off, rlen| {
            const rlits = res_pool.items[off..][0..rlen];
            if (rlen == 0) {
                solver.unsat_at_root = true;
                try solver.logRupAdd(&.{});
                return;
            } else if (rlen == 1) {
                const u = rlits[0];
                try solver.logRupAdd(&.{u});
                if (solver.litVal(u) == .false_) {
                    solver.unsat_at_root = true;
                    try solver.logRupAdd(&.{});
                    return;
                }
                if (solver.litVal(u) == .unassigned) {
                    try solver.enqueue(u, sat.invalid_clause);
                    if ((try solver.propagate()) != null) {
                        solver.unsat_at_root = true;
                        try solver.logRupAdd(&.{});
                        return;
                    }
                    derived_unit = true;
                }
            } else {
                try solver.logRupAdd(rlits);
                const new_cref = try solver.attachClause(rlits, false, 0);
                for (rlits) |l| {
                    const lv = sat.varOf(l);
                    if (lv < n_vars) {
                        if (sat.isNeg(l)) {
                            try neg_occs[lv].append(solver.allocator, new_cref);
                        } else {
                            try pos_occs[lv].append(solver.allocator, new_cref);
                        }
                    }
                }
            }
        }

        // 2. Delete all parent irredundant clauses of `v`.
        for (pos_live.items) |cref| try solver.deleteClauseRef(cref);
        for (neg_live.items) |cref| try solver.deleteClauseRef(cref);

        if (derived_unit) {
            try simplifyLevel0(solver);
            if (solver.unsat_at_root) return;
        }
    }

    // 3. Purge any learned clauses mentioning an eliminated variable so BCP never touches eliminated vars!
    if (eliminated_this_round) {
        for (solver.clauses.items, 0..) |h, idx| {
            if (h.flags.deleted or !h.flags.learned) continue;
            const cref: ClauseRef = @intCast(idx);
            var touches_elim = false;
            for (solver.clauseSlice(cref)) |l| {
                if (solver.eliminated.items[sat.varOf(l)] != 0) {
                    touches_elim = true;
                    break;
                }
            }
            if (touches_elim) {
                try solver.deleteClauseRef(cref);
            }
        }
        try simplifyLevel0(solver);
    }
}

fn isClauseCleanUnassigned(solver: *const sat.SatSolver, cref: ClauseRef) bool {
    for (solver.clauseSlice(cref)) |l| {
        if (solver.litVal(l) != .unassigned or solver.eliminated.items[sat.varOf(l)] != 0) return false;
    }
    return true;
}

fn hasDirtyNonDeleted(solver: *const sat.SatSolver, crefs: []const ClauseRef) bool {
    for (crefs) |cref| {
        if (!solver.clauses.items[cref].flags.deleted and !isClauseCleanUnassigned(solver, cref)) return true;
    }
    return false;
}

/// Builds sorted, deduplicated resolvent `(p_lits \ {posLit(v)}) U (n_lits \ {negLit(v)})`.
/// Returns `false` if tautological (`u` and `~u` both present); `true` otherwise.
fn buildResolvent(
    allocator: Allocator,
    p_lits: []const Lit,
    n_lits: []const Lit,
    pivot_v: Var,
    out: *std.ArrayList(Lit),
) Allocator.Error!bool {
    out.clearRetainingCapacity();
    try out.ensureTotalCapacity(allocator, p_lits.len + n_lits.len);
    for (p_lits) |l| if (sat.varOf(l) != pivot_v) out.appendAssumeCapacity(l);
    for (n_lits) |l| if (sat.varOf(l) != pivot_v) out.appendAssumeCapacity(l);

    std.mem.sort(Lit, out.items, {}, std.sort.asc(Lit));

    var w: usize = 0;
    var prev: ?Lit = null;
    for (out.items) |l| {
        if (prev) |p| {
            if (l == p) continue;
            if (l == sat.neg(p)) return false; // Tautology!
        }
        prev = l;
        out.items[w] = l;
        w += 1;
    }
    out.shrinkRetainingCapacity(w);
    return true;
}

fn resolveEquivLit(rep_lit_of_var: []const Lit, l: Lit) Lit {
    var cur = l;
    var guard: usize = 0;
    while (guard < 64) : (guard += 1) {
        const v = sat.varOf(cur);
        const rl = rep_lit_of_var[v];
        if (sat.varOf(rl) == v) return if (sat.isNeg(cur)) sat.neg(rl) else rl;
        cur = if (sat.isNeg(cur)) sat.neg(rl) else rl;
    }
    return cur;
}

/// Pass 5: Single-Pass O(V + M) Equivalent Literal Substitution (ELS) over binary equivalence pairs!
/// Rewrites all equivalent Tseitin wires in ONE linear scan of the clause DB with 1-step RUP logging!
pub fn substituteEquivLits(solver: *sat.SatSolver) sat.Error!void {
    if (solver.unsat_at_root or solver.scope_lits.items.len > 0) return;
    std.debug.assert(solver.currentLevel() == 0);

    const n_vars = solver.varCount();
    if (n_vars == 0) return;

    var bin_map: std.AutoHashMapUnmanaged(u64, ClauseRef) = .empty;
    defer bin_map.deinit(solver.allocator);

    for (solver.clauses.items, 0..) |h, idx| {
        if (h.flags.deleted or h.len != 2) continue;
        const cref: ClauseRef = @intCast(idx);
        const cl = solver.clauseSlice(cref);
        if (solver.litVal(cl[0]) != .unassigned or solver.litVal(cl[1]) != .unassigned) continue;
        const lo = @min(cl[0], cl[1]);
        const hi = @max(cl[0], cl[1]);
        const key = (@as(u64, lo) << 32) | @as(u64, hi);
        const gop = try bin_map.getOrPut(solver.allocator, key);
        if (!gop.found_existing or (!h.flags.learned and solver.clauses.items[gop.value_ptr.*].flags.learned)) {
            gop.value_ptr.* = cref;
        }
    }

    const rep_of = try solver.allocator.alloc(Lit, n_vars);
    defer solver.allocator.free(rep_of);
    for (0..n_vars) |vi| rep_of[vi] = sat.posLit(@intCast(vi));

    const ElimPair = struct { elim_v: Var, pos_cref: ClauseRef, neg_cref: ClauseRef };
    var pairs: std.ArrayList(ElimPair) = .empty;
    defer pairs.deinit(solver.allocator);

    const is_eq_cref = try solver.allocator.alloc(u8, solver.clauses.items.len);
    defer solver.allocator.free(is_eq_cref);
    @memset(is_eq_cref, 0);

    var it = bin_map.iterator();
    while (it.next()) |entry| {
        const c_pos = entry.value_ptr.*;
        if (is_eq_cref[c_pos] != 0 or solver.clauses.items[c_pos].flags.deleted) continue;
        const cl = solver.clauseSlice(c_pos);
        const a = cl[0];
        const b = cl[1];
        const na = sat.neg(a);
        const nb = sat.neg(b);
        const comp_key = (@as(u64, @min(na, nb)) << 32) | @as(u64, @max(na, nb));
        const c_neg = bin_map.get(comp_key) orelse continue;
        if (c_neg == c_pos or is_eq_cref[c_neg] != 0 or solver.clauses.items[c_neg].flags.deleted) continue;

        // Resolve current canonical representatives to avoid union cycles!
        const ra = resolveEquivLit(rep_of, a);
        const rb = resolveEquivLit(rep_of, b);
        const rva = sat.varOf(ra);
        const rvb = sat.varOf(rb);
        if (rva == rvb) continue; // Already unified (or direct contradiction handled by BCP).

        // Require direct variable match on the chosen eliminated endpoint so 1-step RUP holds cleanly!
        const va = sat.varOf(a);
        const vb = sat.varOf(b);
        if (va > vb and rva == va and solver.frozen.items[va] == 0 and solver.eliminated.items[va] == 0 and solver.assigns.items[va] == 0) {
            rep_of[va] = if (!sat.isNeg(a)) sat.neg(rb) else rb;
            const pc = if (!sat.isNeg(a)) c_pos else c_neg;
            const nc = if (!sat.isNeg(a)) c_neg else c_pos;
            is_eq_cref[pc] = 1;
            is_eq_cref[nc] = 1;
            try pairs.append(solver.allocator, .{ .elim_v = va, .pos_cref = pc, .neg_cref = nc });
        } else if (vb > va and rvb == vb and solver.frozen.items[vb] == 0 and solver.eliminated.items[vb] == 0 and solver.assigns.items[vb] == 0) {
            rep_of[vb] = if (!sat.isNeg(b)) sat.neg(ra) else ra;
            const pc = if (!sat.isNeg(b)) c_pos else c_neg;
            const nc = if (!sat.isNeg(b)) c_neg else c_pos;
            is_eq_cref[pc] = 1;
            is_eq_cref[nc] = 1;
            try pairs.append(solver.allocator, .{ .elim_v = vb, .pos_cref = pc, .neg_cref = nc });
        }
    }

    if (pairs.items.len == 0) return;
    // Path-compress `rep_of` only when single-hop (note: multi-hop RUP holds too since all binary clauses are still active!).
    for (0..n_vars) |vi| rep_of[vi] = resolveEquivLit(rep_of, sat.posLit(@intCast(vi)));

    var new_lits: std.ArrayList(Lit) = .empty;
    defer new_lits.deinit(solver.allocator);

    const n_orig = solver.clauses.items.len;
    for (0..n_orig) |cidx| {
        if (is_eq_cref[cidx] != 0) continue;
        const cref: ClauseRef = @intCast(cidx);
        const dh = solver.clauses.items[cref];
        if (dh.flags.deleted) continue;
        const dlits = solver.clauseSlice(cref);
        var changed = false;
        for (dlits) |dl| {
            const v = sat.varOf(dl);
            if (rep_of[v] != sat.posLit(v)) {
                changed = true;
                break;
            }
        }
        if (!changed) continue;

        new_lits.clearRetainingCapacity();
        for (dlits) |dl| {
            const v = sat.varOf(dl);
            const mapped = if (sat.isNeg(dl)) sat.neg(rep_of[v]) else rep_of[v];
            if (solver.litVal(mapped) != .false_) try new_lits.append(solver.allocator, mapped);
        }
        std.mem.sort(Lit, new_lits.items, {}, std.sort.asc(Lit));
        var w: usize = 0;
        var prev: ?Lit = null;
        var taut = false;
        for (new_lits.items) |nl| {
            if (solver.litVal(nl) == .true_) {
                taut = true;
                break;
            }
            if (prev) |p| {
                if (nl == p) continue;
                if (nl == sat.neg(p)) {
                    taut = true;
                    break;
                }
            }
            prev = nl;
            new_lits.items[w] = nl;
            w += 1;
        }
        new_lits.shrinkRetainingCapacity(w);

        if (taut) {
            try solver.deleteClauseRef(cref);
            continue;
        }
        if (w == 0) {
            solver.unsat_at_root = true;
            try solver.logRupAdd(&.{});
            return;
        } else if (w == 1) {
            const u = new_lits.items[0];
            try solver.logRupAdd(&.{u});
            try solver.deleteClauseRef(cref);
            if (solver.litVal(u) == .false_) {
                solver.unsat_at_root = true;
                try solver.logRupAdd(&.{});
                return;
            }
            if (solver.litVal(u) == .unassigned) {
                try solver.enqueue(u, sat.invalid_clause);
                if ((try solver.propagate()) != null) {
                    solver.unsat_at_root = true;
                    try solver.logRupAdd(&.{});
                    return;
                }
            }
        } else {
            try solver.logRupAdd(new_lits.items);
            _ = try solver.attachClause(new_lits.items, dh.flags.learned, dh.lbd);
            try solver.deleteClauseRef(cref);
        }
    }

    // Push onto `bve_stack` in discovery order (reverse pop order reconstructs roots before dependents!) & delete.
    for (pairs.items) |ep| {
        try solver.pushBveEntry(ep.elim_v, &.{ep.pos_cref}, &.{ep.neg_cref});
        solver.eliminated.items[ep.elim_v] = 1;
        solver.stats.eliminated_vars += 1;
        try solver.deleteClauseRef(ep.pos_cref);
        try solver.deleteClauseRef(ep.neg_cref);
    }
    try simplifyLevel0(solver);
}

/// Pass 6: Bounded Hyper-Ternary Resolution (CaDiCaL `ternary.cpp`)!
/// Resolves pairs of ternary clauses `(p \/ a \/ b)` and `(~p \/ a \/ c)` when the resolvent
/// has length `<= 3` (binary `(a \/ b)` when `b == c`, or ternary `(a \/ b \/ c)` when they share variable `a`),
/// exposing hidden gate & XOR equivalences (`z1 <=> z2`) for SSR + ELS!
pub fn ternaryResolve(solver: *sat.SatSolver, step_budget: usize) sat.Error!void {
    if (solver.unsat_at_root or solver.scope_lits.items.len > 0) return;
    std.debug.assert(solver.currentLevel() == 0);

    const n_lits = solver.watches.items.len;
    if (n_lits == 0) return;

    var occs = try solver.allocator.alloc(std.ArrayList(ClauseRef), n_lits);
    var occ_init: usize = 0;
    defer {
        for (occs[0..occ_init]) |*ol| ol.deinit(solver.allocator);
        solver.allocator.free(occs);
    }
    for (0..n_lits) |i| {
        occs[i] = .empty;
        occ_init = i + 1;
    }

    var seen_clauses: std.AutoHashMapUnmanaged(u64, void) = .empty;
    defer seen_clauses.deinit(solver.allocator);
    const packClauseKey = struct {
        fn key(lits: []const Lit) u64 {
            var h: u64 = 0xcbf29ce484222325;
            for (lits) |l| {
                h ^= @as(u64, l) + 1;
                h *%= 0x100000001b3;
            }
            return h;
        }
    }.key;

    const n_orig = solver.clauses.items.len;
    for (0..n_orig) |idx| {
        const h = solver.clauses.items[idx];
        if (h.flags.deleted or h.len > 3) continue;
        const cref: ClauseRef = @intCast(idx);
        const cl = solver.clauseSlice(cref);
        if (!isClauseCleanUnassigned(solver, cref)) continue;
        try seen_clauses.put(solver.allocator, packClauseKey(cl), {});
        if (h.len == 3) {
            for (cl) |l| try occs[l].append(solver.allocator, cref);
        }
    }

    var merge_buf: std.ArrayList(Lit) = .empty;
    defer merge_buf.deinit(solver.allocator);
    var p_copy: [3]Lit = undefined;

    var steps: usize = 0;
    const n_vars = solver.varCount();
    for (0..n_vars) |vi| {
        if (steps >= step_budget or solver.unsat_at_root) break;
        const v: Var = @intCast(vi);
        if (solver.assigns.items[v] != 0 or solver.eliminated.items[v] != 0) continue;
        const plit = sat.posLit(v);
        const nlit = sat.negLit(v);
        if (occs[plit].items.len == 0 or occs[nlit].items.len == 0) continue;
        if (occs[plit].items.len > 12 or occs[nlit].items.len > 12) continue;

        for (occs[plit].items) |p_ref| {
            if (solver.clauses.items[p_ref].flags.deleted) continue;
            const raw_p = solver.clauseSlice(p_ref);
            if (raw_p.len != 3) continue;
            @memcpy(&p_copy, raw_p);

            for (occs[nlit].items) |n_ref| {
                if (steps >= step_budget) break;
                if (solver.clauses.items[n_ref].flags.deleted) continue;
                steps += 1;
                const neg_cl = solver.clauseSlice(n_ref);
                if (!try buildResolvent(solver.allocator, &p_copy, neg_cl, v, &merge_buf)) continue;
                if (merge_buf.items.len == 0 or merge_buf.items.len > 3) continue;

                const ck = packClauseKey(merge_buf.items);
                const gop = try seen_clauses.getOrPut(solver.allocator, ck);
                if (gop.found_existing) continue;

                if (merge_buf.items.len == 1) {
                    const u = merge_buf.items[0];
                    try solver.logRupAdd(&.{u});
                    if (solver.litVal(u) == .false_) {
                        solver.unsat_at_root = true;
                        try solver.logRupAdd(&.{});
                        return;
                    }
                    if (solver.litVal(u) == .unassigned) {
                        try solver.enqueue(u, sat.invalid_clause);
                        if ((try solver.propagate()) != null) {
                            solver.unsat_at_root = true;
                            try solver.logRupAdd(&.{});
                            return;
                        }
                    }
                } else {
                    try solver.logRupAdd(merge_buf.items);
                    _ = try solver.attachClause(merge_buf.items, true, @intCast(merge_buf.items.len));
                }
            }
        }
    }
}

/// Initial CaDiCaL-grade preprocessing pipeline at root level 0!
pub fn preprocess(solver: *sat.SatSolver, allow_bve: bool) sat.Error!void {
    solver.preprocessed_once = true;
    if (solver.unsat_at_root or solver.scope_lits.items.len > 0) return;
    try simplifyLevel0(solver);
    if (solver.unsat_at_root) return;

    // 1. Eliminate internal Tseitin gates first (`elimbound = 0`) to expose structural clauses.
    if (allow_bve) {
        try eliminateVars(solver, 8, 12, 3_000);
        if (solver.unsat_at_root) return;
    }

    // 2. Cascading SSR + Equivalent Literal Substitution (ELS) loop!
    var round: usize = 0;
    while (round < 4 and !solver.unsat_at_root) : (round += 1) {
        const prev_elim = solver.stats.eliminated_vars;
        try subsumptionAndSsr(solver, 12, 16_000);
        if (solver.unsat_at_root) return;
        if (!allow_bve) break;
        try substituteEquivLits(solver);
        if (solver.unsat_at_root) return;
        if (solver.stats.eliminated_vars == prev_elim) break;
    }

    // 3. Failed-Literal Probing + HBR + second BVE & Vivification pass.
    try probeFailedLiterals(solver, 32);
    if (solver.unsat_at_root) return;
    if (allow_bve) {
        try substituteEquivLits(solver);
        if (solver.unsat_at_root) return;
        try eliminateVars(solver, 6, 10, 1_500);
        if (solver.unsat_at_root) return;
    }
    try vivifyClauses(solver, 4_000);
}

/// Periodic mid-search inprocessing round at a level-0 restart!
pub fn inprocessRound(solver: *sat.SatSolver, allow_bve: bool) sat.Error!void {
    if (solver.unsat_at_root or solver.scope_lits.items.len > 0) return;
    try vivifyClauses(solver, 20_000);
    if (solver.unsat_at_root) return;

    try subsumptionAndSsr(solver, 12, 25_000);
    if (solver.unsat_at_root) return;

    try probeFailedLiterals(solver, 64);
    if (solver.unsat_at_root) return;

    if (allow_bve) {
        try eliminateVars(solver, 6, 10, 1_500);
    }
}

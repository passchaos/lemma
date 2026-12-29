const std = @import("std");
const Allocator = std.mem.Allocator;
const expr = @import("expr.zig");
const lia = @import("lia.zig");
const sat = @import("sat.zig");
const proof = @import("proof.zig");

pub const ExprArena = expr.ExprArena;
pub const ExprId = expr.ExprId;

pub const InterpMode = enum {
    /// McMillan's asymmetric interpolant (strongest: `I(C in A) = C |_ Shared`, `I(C in B) = true`).
    mcmillan,
    /// Pudlák's symmetric interpolant (`I(C in A) = false`, `I(C in B) = true`, multiplexer on shared pivots).
    pudlak,
};

pub const PropInterpResult = union(enum) {
    /// `A /\ B` is UNSAT; `interpolant` is an `ExprId` in `arena` over shared Boolean variables only,
    /// satisfying `A => I` and `I /\ B == UNSAT`.
    unsat: ExprId,
    /// `A /\ B` is satisfiable (no Craig interpolant exists).
    sat,
};

/// Single halfspace `sum(terms) <= rhs` over shared integer variables.
pub const LinearHalfspace = struct {
    terms: []lia.Term,
    rhs: i128,

    pub fn deinit(self: *const LinearHalfspace, allocator: Allocator) void {
        if (self.terms.len > 0) allocator.free(self.terms);
    }

    pub fn clone(self: *const LinearHalfspace, allocator: Allocator) Allocator.Error!LinearHalfspace {
        return .{
            .terms = if (self.terms.len > 0) try allocator.dupe(lia.Term, self.terms) else &.{},
            .rhs = self.rhs,
        };
    }

    /// Evaluates `sum(coeff_i * model[var_i]) <= rhs`.
    pub fn evalModel(self: *const LinearHalfspace, vals: []const i128) bool {
        var acc: i128 = 0;
        for (self.terms) |t| {
            const v = if (t.var_id < vals.len) vals[t.var_id] else 0;
            acc +%= t.coeff *% v;
        }
        return acc <= self.rhs;
    }

    /// Converts this halfspace to an `ExprId` (`<=`) in `arena` using `var_expr_map[lia_var] -> ExprId`.
    pub fn toExpr(self: *const LinearHalfspace, arena: *ExprArena, var_expr_map: []const ExprId) expr.Error!ExprId {
        if (self.terms.len == 0) {
            return arena.boolConst(0 <= self.rhs);
        }
        var sum_e = try arena.intConst(0);
        for (self.terms) |t| {
            if (t.coeff == 0) continue;
            const ve = var_expr_map[t.var_id];
            const term_e = if (t.coeff == 1)
                ve
            else
                try arena.mul(try arena.intConst(t.coeff), ve);
            sum_e = try arena.add(sum_e, term_e);
        }
        return arena.le(sum_e, try arena.intConst(self.rhs));
    }
};

pub const LiaInterpResult = union(enum) {
    /// `A /\ B` is UNSAT; `halfspace` (`sum(terms) <= rhs`) satisfies:
    /// 1. `A => halfspace`
    /// 2. `halfspace /\ B == UNSAT`
    /// 3. `vars(halfspace) subseteq vars(A) inter vars(B)`
    unsat: LinearHalfspace,
    /// `A /\ B` is satisfiable.
    sat,
};

const VarRole = enum(u8) {
    unused = 0,
    a_only = 1,
    b_only = 2,
    shared = 3,
};

// ===========================================================================
// 1. Propositional McMillan & Pudlák Craig Interpolation from RUP Proofs
// ===========================================================================

/// Computes a propositional Craig interpolant in `arena` for `A /\ B == UNSAT` from CDCL RUP proof steps!
/// `sat_var_to_expr[v]` maps each Boolean `sat.Var` to its Boolean `ExprId` in `arena`.
pub fn computePropInterpolant(
    allocator: Allocator,
    arena: *ExprArena,
    a_clauses: []const []const sat.Lit,
    b_clauses: []const []const sat.Lit,
    sat_var_to_expr: []const ExprId,
    mode: InterpMode,
) (Allocator.Error || sat.Error || expr.Error)!PropInterpResult {
    // 1. Classify variables into `a_only`, `b_only`, or `shared`.
    var max_var: u32 = 0;
    var has_any_var = false;
    for (a_clauses) |cl| for (cl) |l| {
        max_var = @max(max_var, sat.varOf(l));
        has_any_var = true;
    };
    for (b_clauses) |cl| for (cl) |l| {
        max_var = @max(max_var, sat.varOf(l));
        has_any_var = true;
    };

    const n_vars: usize = if (has_any_var) @as(usize, max_var) + 1 else 0;
    const roles = try allocator.alloc(VarRole, n_vars);
    defer allocator.free(roles);
    @memset(roles, .unused);

    for (a_clauses) |cl| for (cl) |l| {
        roles[sat.varOf(l)] = .a_only;
    };
    for (b_clauses) |cl| for (cl) |l| {
        const v = sat.varOf(l);
        roles[v] = if (roles[v] == .a_only or roles[v] == .shared) .shared else .b_only;
    };

    // Quick empty-clause check in A or B
    for (a_clauses) |cl| if (cl.len == 0) return .{ .unsat = try arena.boolConst(false) };
    for (b_clauses) |cl| if (cl.len == 0) return .{ .unsat = try arena.boolConst(true) };

    // 2. Solve `A /\ B` with pure CDCL + RUP proof logging (disable BVE so RUP steps stay over original vars).
    var solver = sat.SatSolver.initWithConfig(allocator, .{
        .enable_inprocessing = false,
        .enable_rephasing = false,
    });
    solver.enable_proof_log = true;
    defer solver.deinit();

    for (0..n_vars) |_| _ = try solver.newVar();
    for (a_clauses) |cl| try solver.addClause(cl);
    for (b_clauses) |cl| try solver.addClause(cl);

    const res = try solver.solve();
    if (res != .unsat) return .sat;

    // 3. Replay RUP trace maintaining `[clauses, interps]` and reconstructing exact resolution chains!
    const ActiveClause = struct {
        lits: []sat.Lit,
        interp: ExprId,
        alive: bool = true,
    };

    var db: std.ArrayList(ActiveClause) = .empty;
    defer {
        for (db.items) |c| allocator.free(c.lits);
        db.deinit(allocator);
    }

    const e_false = try arena.boolConst(false);
    const e_true = try arena.boolConst(true);

    // Seed `A`-clauses
    for (a_clauses) |cl| {
        const clean = try cleanClauseLits(allocator, cl) orelse continue; // skip tautologies
        errdefer allocator.free(clean);
        var base_i = e_false;
        if (mode == .mcmillan) {
            for (clean) |l| {
                const v = sat.varOf(l);
                if (roles[v] == .shared) {
                    const ve = sat_var_to_expr[v];
                    const le = if (sat.isNeg(l)) try arena.boolNot(ve) else ve;
                    base_i = try arena.boolOr(base_i, le);
                }
            }
        }
        try db.append(allocator, .{ .lits = clean, .interp = base_i });
    }

    // Seed `B`-clauses (`interp = true` in both McMillan & Pudlák!)
    for (b_clauses) |cl| {
        const clean = try cleanClauseLits(allocator, cl) orelse continue;
        errdefer allocator.free(clean);
        try db.append(allocator, .{ .lits = clean, .interp = e_true });
    }

    // Scratch arrays for backward unit-propagation resolution replay
    const val = try allocator.alloc(u8, n_vars); // 0=unassigned, 1=true, 2=false
    defer allocator.free(val);
    const reason = try allocator.alloc(u32, n_vars); // `maxInt(u32)` = assumption `~target`
    defer allocator.free(reason);
    const trail_pos = try allocator.alloc(u32, n_vars);
    defer allocator.free(trail_pos);
    var trail: std.ArrayList(sat.Lit) = .empty;
    defer trail.deinit(allocator);
    var in_conf: std.ArrayList(u8) = .empty;
    defer in_conf.deinit(allocator);
    try in_conf.resize(allocator, n_vars * 2);

    var rup_cert = try solver.buildRupProof(allocator);
    defer rup_cert.deinit(allocator);

    for (rup_cert.rup.steps) |step| {
        switch (step) {
            .delete => |dlits| {
                const clean_d = (try cleanClauseLits(allocator, dlits)) orelse continue;
                defer allocator.free(clean_d);
                var idx = db.items.len;
                while (idx > 0) {
                    idx -= 1;
                    if (db.items[idx].alive and std.mem.eql(sat.Lit, db.items[idx].lits, clean_d)) {
                        db.items[idx].alive = false;
                        break;
                    }
                }
            },
            .add => |alits| {
                const clean_c = (try cleanClauseLits(allocator, alits)) orelse continue;
                errdefer allocator.free(clean_c);

                // Simulate RUP under `~clean_c` to find a falsified clause `conf_idx` and unit-prop reasons!
                @memset(val, 0);
                @memset(reason, std.math.maxInt(u32));
                @memset(trail_pos, 0);
                trail.clearRetainingCapacity();

                var conflict_cid: ?usize = null;
                for (clean_c) |l| {
                    const nl = sat.neg(l);
                    const v = sat.varOf(nl);
                    const want: u8 = if (sat.isNeg(nl)) 2 else 1;
                    val[v] = want;
                    reason[v] = std.math.maxInt(u32);
                    trail_pos[v] = @intCast(trail.items.len);
                    try trail.append(allocator, nl);
                }

                var changed = true;
                prop_loop: while (changed and conflict_cid == null) {
                    changed = false;
                    for (db.items, 0..) |cl, cid| {
                        if (!cl.alive) continue;
                        var sat_flag = false;
                        var unassigned_cnt: usize = 0;
                        var unit_lit: sat.Lit = 0;
                        for (cl.lits) |l| {
                            const v = sat.varOf(l);
                            const av = val[v];
                            if (av == 0) {
                                unassigned_cnt += 1;
                                unit_lit = l;
                            } else {
                                const is_true = (av == 1) != sat.isNeg(l);
                                if (is_true) {
                                    sat_flag = true;
                                    break;
                                }
                            }
                        }
                        if (sat_flag) continue;
                        if (unassigned_cnt == 0) {
                            conflict_cid = cid;
                            break :prop_loop;
                        }
                        if (unassigned_cnt == 1) {
                            const uv = sat.varOf(unit_lit);
                            val[uv] = if (sat.isNeg(unit_lit)) 2 else 1;
                            reason[uv] = @intCast(cid);
                            trail_pos[uv] = @intCast(trail.items.len);
                            try trail.append(allocator, unit_lit);
                            changed = true;
                        }
                    }
                }

                const conf_id = conflict_cid orelse unreachable; // Guaranteed by valid RUP trace!

                // Backward resolution along `trail` from `db[conf_id]`!
                @memset(in_conf.items, 0);
                for (db.items[conf_id].lits) |l| in_conf.items[l] = 1;
                var cur_interp = db.items[conf_id].interp;

                var tidx = trail.items.len;
                while (tidx > 0) {
                    tidx -= 1;
                    const t_lit = trail.items[tidx]; // `t_lit` is TRUE on trail; conflict clause contains `neg(t_lit)`!
                    const neg_t = sat.neg(t_lit);
                    if (in_conf.items[neg_t] == 0) continue;
                    const piv_v = sat.varOf(t_lit);
                    const r_cid = reason[piv_v];
                    if (r_cid == std.math.maxInt(u32)) continue; // Decision literal from `~clean_c`!

                    // Resolve current conflict clause (has `neg_t`) with `db[r_cid]` (has `t_lit`) on `piv_v`!
                    in_conf.items[neg_t] = 0;
                    const r_clause = db.items[r_cid];
                    for (r_clause.lits) |rl| {
                        if (sat.varOf(rl) != piv_v) in_conf.items[rl] = 1;
                    }

                    // Determine `i_pos` (clause containing `+piv_v`) and `i_neg` (clause containing `-piv_v`).
                    const r_has_pos = !sat.isNeg(t_lit);
                    const i_pos = if (r_has_pos) r_clause.interp else cur_interp;
                    const i_neg = if (r_has_pos) cur_interp else r_clause.interp;

                    cur_interp = switch (roles[piv_v]) {
                        .a_only, .unused => try arena.boolOr(i_pos, i_neg),
                        .b_only => try arena.boolAnd(i_pos, i_neg),
                        .shared => switch (mode) {
                            .mcmillan => try arena.boolAnd(i_pos, i_neg),
                            .pudlak => blk: {
                                const pv = sat_var_to_expr[piv_v];
                                const left = try arena.boolOr(pv, i_pos);
                                const right = try arena.boolOr(try arena.boolNot(pv), i_neg);
                                break :blk try arena.boolAnd(left, right);
                            },
                        },
                    };
                }

                const simplified = try arena.simplify(cur_interp);
                if (clean_c.len == 0) {
                    allocator.free(clean_c);
                    return .{ .unsat = simplified };
                }
                try db.append(allocator, .{ .lits = clean_c, .interp = simplified });
            },
        }
    }

    return .{ .unsat = e_false };
}

fn cleanClauseLits(allocator: Allocator, raw: []const sat.Lit) Allocator.Error!?[]sat.Lit {
    const copy = try allocator.dupe(sat.Lit, raw);
    std.mem.sort(sat.Lit, copy, {}, std.sort.asc(sat.Lit));
    var w: usize = 0;
    var prev: ?sat.Lit = null;
    for (copy) |l| {
        if (prev) |p| {
            if (l == p) continue;
            if (l == sat.neg(p)) {
                allocator.free(copy);
                return null; // Tautology!
            }
        }
        prev = l;
        copy[w] = l;
        w += 1;
    }
    if (w == copy.len) return copy;
    const shrunk = try allocator.dupe(sat.Lit, copy[0..w]);
    allocator.free(copy);
    return shrunk;
}

// ===========================================================================
// 2. Farkas + Chvátal–Gomory Linear Integer Arithmetic Craig Interpolation
// ===========================================================================

/// Computes an exact linear halfspace Craig interpolant `sum(terms) <= rhs` for `A /\ B == UNSAT`
/// using `LiaSolver` Farkas certificates + GCD Chvátal–Gomory integer rounding!
pub fn computeLiaInterpolant(
    allocator: Allocator,
    a_constraints: []const proof.LinearConstraint,
    b_constraints: []const proof.LinearConstraint,
) lia.Error!LiaInterpResult {
    // 1. Solve `A` alone first: if `A` itself is UNSAT, `false` (`0 <= -1`) is an exact interpolant!
    {
        var sa = lia.LiaSolver.init(allocator);
        defer sa.deinit();
        for (a_constraints) |c| try sa.addLe(c.terms, c.rhs);
        var ra = try sa.solve();
        defer ra.deinit(allocator);
        if (ra == .unsat) {
            return .{ .unsat = .{ .terms = &.{}, .rhs = -1 } };
        }
    }
    // 2. Solve `B` alone: if `B` itself is UNSAT, `true` (`0 <= 0`) is an exact interpolant!
    {
        var sb = lia.LiaSolver.init(allocator);
        defer sb.deinit();
        for (b_constraints) |c| try sb.addLe(c.terms, c.rhs);
        var rb = try sb.solve();
        defer rb.deinit(allocator);
        if (rb == .unsat) {
            return .{ .unsat = .{ .terms = &.{}, .rhs = 0 } };
        }
    }

    // 3. Solve `A /\ B` together to obtain an UNSAT certificate.
    var sab = lia.LiaSolver.init(allocator);
    defer sab.deinit();
    const n_a: u32 = @intCast(a_constraints.len);
    for (a_constraints) |c| try sab.addLe(c.terms, c.rhs);
    for (b_constraints) |c| try sab.addLe(c.terms, c.rhs);

    var res = try sab.solve();
    defer res.deinit(allocator);
    switch (res) {
        .sat => return .sat,
        .unsat => |*cert| {
            if (try extractFarkasHalfspaceFromCert(allocator, a_constraints, n_a, cert)) |hs| {
                return .{ .unsat = hs };
            }
            // Pure integer parity/cutting-plane `Presburger` certificates where rational LP is feasible:
            // Replay cutting-plane steps tracking the `A`-projection of each derived row!
            if (cert.* == .presburger) {
                if (try extractPresburgerHalfspace(allocator, a_constraints, b_constraints, &cert.presburger)) |hs| {
                    return .{ .unsat = hs };
                }
            }
            // Fallback without mixed cutting planes so pure Farkas or partition-pure CG cuts succeed.
            sab.enable_cutting_planes = false;
            var res_pure = try sab.solve();
            defer res_pure.deinit(allocator);
            if (res_pure == .unsat) {
                if (try extractFarkasHalfspaceFromCert(allocator, a_constraints, n_a, &res_pure.unsat)) |hs| {
                    return .{ .unsat = hs };
                }
                if (res_pure.unsat == .presburger) {
                    if (try extractPresburgerHalfspace(allocator, a_constraints, b_constraints, &res_pure.unsat.presburger)) |hs| {
                        return .{ .unsat = hs };
                    }
                }
            }
            return error.Overflow;
        },
    }
}

fn extractFarkasHalfspaceFromCert(
    allocator: Allocator,
    a_constraints: []const proof.LinearConstraint,
    n_a: u32,
    cert: *const proof.ProofCertificate,
) lia.Error!?LinearHalfspace {
    const weights: []const proof.FarkasWeight = switch (cert.*) {
        .farkas => |f| f.multipliers,
        .presburger => |*p| switch (p.*) {
            .farkas => |w| w,
            else => return null,
        },
        else => return null,
    };
    return try buildASideFarkasHalfspace(allocator, a_constraints, n_a, weights);
}

fn buildASideFarkasHalfspace(
    allocator: Allocator,
    a_constraints: []const proof.LinearConstraint,
    n_a: u32,
    weights: []const proof.FarkasWeight,
) lia.Error!LinearHalfspace {
    var acc: std.AutoHashMapUnmanaged(u32, i128) = .empty;
    defer acc.deinit(allocator);
    var rhs_sum: i128 = 0;

    for (weights) |fw| {
        if (fw.weight <= 0 or fw.constraint_idx >= n_a) continue;
        const c = a_constraints[fw.constraint_idx];
        const w_rhs = expr.checkedMul(fw.weight, c.rhs) orelse return error.Overflow;
        rhs_sum = expr.checkedAdd(rhs_sum, w_rhs) orelse return error.Overflow;
        for (c.terms) |t| {
            const wc = expr.checkedMul(fw.weight, t.coeff) orelse return error.Overflow;
            if (wc == 0) continue;
            const gop = try acc.getOrPut(allocator, t.var_id);
            gop.value_ptr.* = if (gop.found_existing)
                (expr.checkedAdd(gop.value_ptr.*, wc) orelse return error.Overflow)
            else
                wc;
        }
    }

    return finalizeGcdHalfspace(allocator, &acc, rhs_sum);
}

fn extractPresburgerHalfspace(
    allocator: Allocator,
    a_constraints: []const proof.LinearConstraint,
    b_constraints: []const proof.LinearConstraint,
    node: *const proof.PresburgerNode,
) lia.Error!?LinearHalfspace {
    // Track `A`-component `(terms, rhs, pure_a, pure_b, valid)` for every row!
    const TrackedRow = struct {
        terms: []lia.Term,
        rhs: i128,
        pure_a: bool,
        pure_b: bool,
        valid: bool = true,
    };
    var rows: std.ArrayList(TrackedRow) = .empty;
    defer {
        for (rows.items) |r| if (r.terms.len > 0) allocator.free(r.terms);
        rows.deinit(allocator);
    }

    for (a_constraints) |c| {
        const tcopy = try allocator.alloc(lia.Term, c.terms.len);
        for (c.terms, 0..) |t, i| tcopy[i] = .{ .var_id = t.var_id, .coeff = t.coeff };
        errdefer if (tcopy.len > 0) allocator.free(tcopy);
        try rows.append(allocator, .{ .terms = tcopy, .rhs = c.rhs, .pure_a = true, .pure_b = false });
    }
    for (b_constraints) |_| {
        try rows.append(allocator, .{ .terms = &.{}, .rhs = 0, .pure_a = false, .pure_b = true });
    }

    var cur = node;
    while (true) {
        switch (cur.*) {
            .farkas => |weights| {
                var acc: std.AutoHashMapUnmanaged(u32, i128) = .empty;
                defer acc.deinit(allocator);
                var rhs_sum: i128 = 0;
                for (weights) |fw| {
                    if (fw.weight <= 0 or fw.constraint_idx >= rows.items.len) continue;
                    const r = rows.items[fw.constraint_idx];
                    if (!r.valid) return null;
                    const wr = expr.checkedMul(fw.weight, r.rhs) orelse return error.Overflow;
                    rhs_sum = expr.checkedAdd(rhs_sum, wr) orelse return error.Overflow;
                    for (r.terms) |t| {
                        const wc = expr.checkedMul(fw.weight, t.coeff) orelse return error.Overflow;
                        if (wc == 0) continue;
                        const gop = try acc.getOrPut(allocator, t.var_id);
                        gop.value_ptr.* = if (gop.found_existing)
                            (expr.checkedAdd(gop.value_ptr.*, wc) orelse return error.Overflow)
                        else
                            wc;
                    }
                }
                return try finalizeGcdHalfspace(allocator, &acc, rhs_sum);
            },
            .steps => |s| {
                if (!(try applyPresburgerProjectedSteps(allocator, &rows, s.derived))) return null;
                if (s.final_idx >= rows.items.len) return null;
                const fin = rows.items[s.final_idx];
                if (!fin.valid) return null;
                return try fin_to_hs: {
                    var acc: std.AutoHashMapUnmanaged(u32, i128) = .empty;
                    defer acc.deinit(allocator);
                    for (fin.terms) |t| try acc.put(allocator, t.var_id, t.coeff);
                    break :fin_to_hs finalizeGcdHalfspace(allocator, &acc, fin.rhs);
                };
            },
            .with_cuts => |wc| {
                if (!(try applyPresburgerProjectedSteps(allocator, &rows, wc.derived))) return null;
                cur = wc.child;
            },
            .div_direct, .branch_split => return null,
        }
    }
}

fn applyPresburgerProjectedSteps(
    allocator: Allocator,
    rows: anytype,
    derived: []const proof.CuttingPlaneStep,
) lia.Error!bool {
    for (derived) |st| {
        switch (st) {
            .farkas_combine => |weights| {
                var acc: std.AutoHashMapUnmanaged(u32, i128) = .empty;
                defer acc.deinit(allocator);
                var rhs_sum: i128 = 0;
                var all_pure_a = true;
                var all_pure_b = true;
                var all_valid = true;
                for (weights) |fw| {
                    if (fw.weight <= 0 or fw.constraint_idx >= rows.items.len) continue;
                    const r = rows.items[fw.constraint_idx];
                    if (!r.valid) {
                        all_valid = false;
                        break;
                    }
                    if (!r.pure_a) all_pure_a = false;
                    if (!r.pure_b) all_pure_b = false;
                    const wr = expr.checkedMul(fw.weight, r.rhs) orelse return error.Overflow;
                    rhs_sum = expr.checkedAdd(rhs_sum, wr) orelse return error.Overflow;
                    for (r.terms) |t| {
                        const wc = expr.checkedMul(fw.weight, t.coeff) orelse return error.Overflow;
                        if (wc == 0) continue;
                        const gop = try acc.getOrPut(allocator, t.var_id);
                        gop.value_ptr.* = if (gop.found_existing)
                            (expr.checkedAdd(gop.value_ptr.*, wc) orelse return error.Overflow)
                        else
                            wc;
                    }
                }
                if (!all_valid) {
                    try rows.append(allocator, .{ .terms = &.{}, .rhs = 0, .pure_a = false, .pure_b = false, .valid = false });
                    continue;
                }
                const hs = try mapRawHalfspace(allocator, &acc, rhs_sum);
                errdefer hs.deinit(allocator);
                try rows.append(allocator, .{
                    .terms = hs.terms,
                    .rhs = hs.rhs,
                    .pure_a = all_pure_a,
                    .pure_b = all_pure_b,
                    .valid = true,
                });
            },
            .cg_round => |cg| {
                if (cg.source_idx >= rows.items.len or cg.divisor <= 0) return false;
                const src = rows.items[cg.source_idx];
                if (!src.valid) {
                    try rows.append(allocator, .{ .terms = &.{}, .rhs = 0, .pure_a = false, .pure_b = false, .valid = false });
                    continue;
                }
                if (src.pure_b) {
                    // Pure `B` CG cut has `0 <= 0` projection onto `A`!
                    try rows.append(allocator, .{ .terms = &.{}, .rhs = 0, .pure_a = false, .pure_b = true, .valid = true });
                    continue;
                }
                if (!src.pure_a) {
                    // Mixed `A + B` CG cut: mark invalid unless unused by final Farkas combination.
                    try rows.append(allocator, .{ .terms = &.{}, .rhs = 0, .pure_a = false, .pure_b = false, .valid = false });
                    continue;
                }
                const new_terms = try allocator.alloc(lia.Term, src.terms.len);
                for (src.terms, 0..) |t, i| {
                    if (@rem(t.coeff, cg.divisor) != 0) {
                        allocator.free(new_terms);
                        return false;
                    }
                    new_terms[i] = .{ .var_id = t.var_id, .coeff = @divExact(t.coeff, cg.divisor) };
                }
                const new_rhs = expr.floorDiv(src.rhs, cg.divisor) orelse {
                    allocator.free(new_terms);
                    return false;
                };
                errdefer if (new_terms.len > 0) allocator.free(new_terms);
                try rows.append(allocator, .{ .terms = new_terms, .rhs = new_rhs, .pure_a = true, .pure_b = false, .valid = true });
            },
        }
    }
    return true;
}

fn mapRawHalfspace(
    allocator: Allocator,
    acc: *const std.AutoHashMapUnmanaged(u32, i128),
    rhs_sum: i128,
) Allocator.Error!LinearHalfspace {
    var list: std.ArrayList(lia.Term) = .empty;
    errdefer list.deinit(allocator);
    var it = acc.iterator();
    while (it.next()) |e| {
        if (e.value_ptr.* != 0) try list.append(allocator, .{ .var_id = e.key_ptr.*, .coeff = e.value_ptr.* });
    }
    const SortByVar = struct {
        fn less(_: void, a: lia.Term, b: lia.Term) bool {
            return a.var_id < b.var_id;
        }
    };
    std.mem.sort(lia.Term, list.items, {}, SortByVar.less);
    return .{ .terms = try list.toOwnedSlice(allocator), .rhs = rhs_sum };
}

fn finalizeGcdHalfspace(
    allocator: Allocator,
    acc: *const std.AutoHashMapUnmanaged(u32, i128),
    rhs_sum: i128,
) Allocator.Error!LinearHalfspace {
    var list: std.ArrayList(lia.Term) = .empty;
    errdefer list.deinit(allocator);

    var g: u128 = 0;
    var it = acc.iterator();
    while (it.next()) |e| {
        const c = e.value_ptr.*;
        if (c == 0) continue;
        g = expr.gcdU128(g, expr.absU128(c));
        try list.append(allocator, .{ .var_id = e.key_ptr.*, .coeff = c });
    }

    if (list.items.len == 0) {
        list.deinit(allocator);
        return .{ .terms = &.{}, .rhs = if (rhs_sum < 0) -1 else 0 };
    }

    const SortByVar = struct {
        fn less(_: void, a: lia.Term, b: lia.Term) bool {
            return a.var_id < b.var_id;
        }
    };
    std.mem.sort(lia.Term, list.items, {}, SortByVar.less);

    var final_rhs = rhs_sum;
    if (g > 1 and g <= @as(u128, std.math.maxInt(i128))) {
        const gi: i128 = @intCast(g);
        for (list.items) |*t| t.coeff = @divExact(t.coeff, gi);
        final_rhs = expr.floorDiv(rhs_sum, gi) orelse rhs_sum;
    }

    return .{ .terms = try list.toOwnedSlice(allocator), .rhs = final_rhs };
}

/// Independently verifies all three Craig Interpolation conditions for `hs` over `(A, B)`:
/// 1. `vars(hs) subseteq vars(A) inter vars(B)`
/// 2. `A /\ ~hs == UNSAT` (`A => hs`)
/// 3. `hs /\ B == UNSAT`
pub fn verifyLiaInterpolant(
    allocator: Allocator,
    a_constraints: []const proof.LinearConstraint,
    b_constraints: []const proof.LinearConstraint,
    hs: LinearHalfspace,
) lia.Error!bool {
    var a_vars: std.AutoHashMapUnmanaged(u32, void) = .empty;
    defer a_vars.deinit(allocator);
    var b_vars: std.AutoHashMapUnmanaged(u32, void) = .empty;
    defer b_vars.deinit(allocator);

    for (a_constraints) |c| for (c.terms) |t| if (t.coeff != 0) try a_vars.put(allocator, t.var_id, {});
    for (b_constraints) |c| for (c.terms) |t| if (t.coeff != 0) try b_vars.put(allocator, t.var_id, {});

    // Condition 1: Shared-vocabulary restriction
    for (hs.terms) |t| {
        if (t.coeff == 0) continue;
        if (!a_vars.contains(t.var_id) or !b_vars.contains(t.var_id)) return false;
    }

    // Condition 2: `A /\ (sum(hs.terms) >= hs.rhs + 1) == UNSAT`
    {
        var s1 = lia.LiaSolver.init(allocator);
        defer s1.deinit();
        for (a_constraints) |c| try s1.addLe(c.terms, c.rhs);
        const plus1 = expr.checkedAdd(hs.rhs, 1) orelse return error.Overflow;
        var neg_terms = try allocator.alloc(lia.Term, hs.terms.len);
        defer allocator.free(neg_terms);
        for (hs.terms, 0..) |t, i| neg_terms[i] = .{ .var_id = t.var_id, .coeff = -t.coeff };
        try s1.addLe(neg_terms, -plus1);
        var r1 = try s1.solve();
        defer r1.deinit(allocator);
        if (r1 != .unsat) return false;
        // Also verify `LiaSolver` proof via `<700L` `ProofChecker`!
        var snap1 = try s1.snapshotProblem();
        defer snap1.deinit();
        if (!(try proof.ProofChecker.verifyChecked(allocator, snap1.asProblem(), r1.unsat))) return false;
    }

    // Condition 3: `hs /\ B == UNSAT`
    {
        var s2 = lia.LiaSolver.init(allocator);
        defer s2.deinit();
        var hs_pt = try allocator.alloc(proof.Term, hs.terms.len);
        defer allocator.free(hs_pt);
        for (hs.terms, 0..) |t, i| hs_pt[i] = .{ .var_id = t.var_id, .coeff = t.coeff };
        try s2.addLe(hs_pt, hs.rhs);
        for (b_constraints) |c| try s2.addLe(c.terms, c.rhs);
        var r2 = try s2.solve();
        defer r2.deinit(allocator);
        if (r2 != .unsat) return false;
        var snap2 = try s2.snapshotProblem();
        defer snap2.deinit();
        if (!(try proof.ProofChecker.verifyChecked(allocator, snap2.asProblem(), r2.unsat))) return false;
    }

    return true;
}

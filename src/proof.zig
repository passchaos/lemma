const std = @import("std");
const Allocator = std.mem.Allocator;

/// Independent trusted proof-checking kernel for `lemma` (< 500 lines, stdlib-only).
/// Soundness of UNSAT verification depends solely on this file.
pub const Term = struct { var_id: u32, coeff: i128 };
pub const LinearConstraint = struct { terms: []const Term, rhs: i128 };
pub const DivConstraint = struct { terms: []const Term, constant: i128, divisor: i128 };
pub const EqPair = struct { lhs: u32, rhs: u32 };
pub const AppNode = struct { func_id: u32, args: []const u32 };
pub const FarkasWeight = struct { constraint_idx: u32, weight: i128 };
pub const FarkasCert = struct { multipliers: []const FarkasWeight };

pub const Problem = struct {
    inequalities: []const LinearConstraint = &.{},
    divisibilities: []const DivConstraint = &.{},
    aux_var_base: u32 = 0,
    equalities: []const EqPair = &.{},
    disequality: ?EqPair = null,
    app_nodes: []const AppNode = &.{},
    /// Original CNF clauses for DRAT/RUP verification (literals encoded as `(var << 1) | sign`).
    clauses: []const []const u32 = &.{},
};

pub const RupStep = union(enum) {
    add: []const u32,
    delete: []const u32,
};

pub const RupCert = struct { steps: []const RupStep };

pub const CuttingPlaneStep = union(enum) {
    farkas_combine: []const FarkasWeight,
    cg_round: struct { source_idx: u32, divisor: i128 },
};

pub const PresburgerNode = union(enum) {
    farkas: []const FarkasWeight,
    div_direct: u32,
    steps: struct { derived: []const CuttingPlaneStep, final_idx: u32 },
    with_cuts: struct { derived: []const CuttingPlaneStep, child: *const PresburgerNode },
    branch_split: struct { var_id: u32, split_val: i128, left: *const PresburgerNode, right: *const PresburgerNode },

    pub fn deinit(self: *const PresburgerNode, allocator: Allocator) void {
        switch (self.*) {
            .farkas => |m| allocator.free(m),
            .div_direct => {},
            .steps => |s| freeSteps(allocator, s.derived),
            .with_cuts => |wc| {
                freeSteps(allocator, wc.derived);
                wc.child.deinit(allocator);
                allocator.destroy(wc.child);
            },
            .branch_split => |b| {
                b.left.deinit(allocator);
                allocator.destroy(b.left);
                b.right.deinit(allocator);
                allocator.destroy(b.right);
            },
        }
    }
};

pub const IntervalCert = union(enum) {
    empty_bounds: struct { var_id: u32, lo_constraint_idx: u32, hi_constraint_idx: u32 },
    bounds_mod_conflict: struct { var_id: u32, lo_constraint_idx: u32, hi_constraint_idx: u32, div_idx: u32 },
    mod_mod_conflict: struct { var_id: u32, div_a_idx: u32, div_b_idx: u32 },
};

pub const CongruenceStep = union(enum) {
    assume_eq: u32,
    refl: u32,
    symm: u32,
    trans: struct { left_step: u32, right_step: u32 },
    cong: struct { lhs_node: u32, rhs_node: u32, arg_steps: []const u32 },
};

pub const CongruenceCert = struct { steps: []const CongruenceStep };

pub const ProofCertificate = union(enum) {
    farkas: FarkasCert,
    presburger: PresburgerNode,
    interval: IntervalCert,
    congruence: CongruenceCert,
    rup: RupCert,

    pub fn deinit(self: *ProofCertificate, allocator: Allocator) void {
        switch (self.*) {
            .farkas => |f| allocator.free(f.multipliers),
            .presburger => |*p| p.deinit(allocator),
            .interval => {},
            .congruence => |c| {
                for (c.steps) |st| if (st == .cong) allocator.free(st.cong.arg_steps);
                allocator.free(c.steps);
            },
            .rup => |r| {
                for (r.steps) |st| switch (st) {
                    .add => |l| allocator.free(l),
                    .delete => |l| allocator.free(l),
                };
                allocator.free(r.steps);
            },
        }
    }
};

const OwnedConstraint = struct { terms: []Term, rhs: i128 };

pub const ProofChecker = struct {
    /// Fail-closed verification: returns `true` iff `cert` is a sound UNSAT proof of `problem`.
    pub fn verify(allocator: Allocator, problem: Problem, cert: ProofCertificate) bool {
        return verifyChecked(allocator, problem, cert) catch false;
    }

    /// Like `verify`, but propagates `error.OutOfMemory` instead of collapsing it to `false`.
    pub fn verifyChecked(allocator: Allocator, problem: Problem, cert: ProofCertificate) Allocator.Error!bool {
        return switch (cert) {
            .farkas => |f| verifyPresburgerRoot(allocator, problem, &.{ .farkas = f.multipliers }),
            .presburger => |p| verifyPresburgerRoot(allocator, problem, &p),
            .interval => |iv| verifyInterval(problem, iv),
            .congruence => |cg| verifyCongruence(allocator, problem, cg),
            .rup => |r| verifyRup(allocator, problem.clauses, r),
        };
    }

    fn verifyPresburgerRoot(allocator: Allocator, problem: Problem, root: *const PresburgerNode) Allocator.Error!bool {
        var base: std.ArrayList(OwnedConstraint) = .empty;
        defer {
            truncateConstraints(allocator, &base, 0);
            base.deinit(allocator);
        }
        if (!(try buildBaseConstraints(allocator, problem, &base))) return false;
        return verifyPresburgerNode(allocator, problem, &base, root, 0);
    }

    fn verifyPresburgerNode(
        allocator: Allocator,
        problem: Problem,
        constraints: *std.ArrayList(OwnedConstraint),
        node: *const PresburgerNode,
        depth: u32,
    ) Allocator.Error!bool {
        if (depth > 256) return false;
        switch (node.*) {
            .farkas => |weights| {
                const comb = (try combineConstraints(allocator, constraints.items, weights)) orelse return false;
                defer allocator.free(comb.terms);
                return comb.terms.len == 0 and comb.rhs < 0;
            },
            .div_direct => |div_idx| {
                if (div_idx >= problem.divisibilities.len) return false;
                const d = problem.divisibilities[div_idx];
                if (d.divisor <= 0) return false;
                var g: u128 = @intCast(d.divisor);
                for (d.terms) |t| g = gcdU128(g, absU128(t.coeff));
                return g > 0 and (absU128(d.constant) % g != 0);
            },
            .steps => |s| {
                const mark = constraints.items.len;
                defer truncateConstraints(allocator, constraints, mark);
                if (!(try applySteps(allocator, constraints, s.derived))) return false;
                return s.final_idx < constraints.items.len and
                    constraints.items[s.final_idx].terms.len == 0 and
                    constraints.items[s.final_idx].rhs < 0;
            },
            .with_cuts => |wc| {
                const mark = constraints.items.len;
                defer truncateConstraints(allocator, constraints, mark);
                if (!(try applySteps(allocator, constraints, wc.derived))) return false;
                return verifyPresburgerNode(allocator, problem, constraints, wc.child, depth + 1);
            },
            .branch_split => |b| {
                if (b.split_val == std.math.maxInt(i128)) return false;
                const neg_rhs = checked(.sub, 0, checked(.add, b.split_val, 1) orelse return false) orelse return false;
                const sides = .{ .{ @as(i128, 1), b.split_val, b.left }, .{ @as(i128, -1), neg_rhs, b.right } };
                inline for (sides) |side| {
                    const mark = constraints.items.len;
                    defer truncateConstraints(allocator, constraints, mark);
                    const terms = try allocator.dupe(Term, &.{.{ .var_id = b.var_id, .coeff = side[0] }});
                    errdefer allocator.free(terms);
                    try constraints.append(allocator, .{ .terms = terms, .rhs = side[1] });
                    if (!(try verifyPresburgerNode(allocator, problem, constraints, side[2], depth + 1))) return false;
                }
                return true;
            },
        }
    }

    fn verifyInterval(problem: Problem, cert: IntervalCert) bool {
        return switch (cert) {
            .empty_bounds => |eb| {
                const lo = extractUniBound(problem.inequalities, eb.lo_constraint_idx, eb.var_id, true) orelse return false;
                const hi = extractUniBound(problem.inequalities, eb.hi_constraint_idx, eb.var_id, false) orelse return false;
                return lo > hi;
            },
            .bounds_mod_conflict => |bm| {
                const lo = extractUniBound(problem.inequalities, bm.lo_constraint_idx, bm.var_id, true) orelse return false;
                const hi = extractUniBound(problem.inequalities, bm.hi_constraint_idx, bm.var_id, false) orelse return false;
                if (lo > hi) return true;
                const cong = extractUniMod(problem.divisibilities, bm.div_idx, bm.var_id) orelse return false;
                const rem_lo = floorMod(checked(.sub, lo, cong.rem) orelse return false, cong.mod) orelse return false;
                const delta = if (rem_lo == 0) 0 else checked(.sub, cong.mod, rem_lo) orelse return false;
                return (checked(.add, lo, delta) orelse return false) > hi;
            },
            .mod_mod_conflict => |mm| {
                const ca = extractUniMod(problem.divisibilities, mm.div_a_idx, mm.var_id) orelse return false;
                const cb = extractUniMod(problem.divisibilities, mm.div_b_idx, mm.var_id) orelse return false;
                const g = gcdU128(@intCast(ca.mod), @intCast(cb.mod));
                return g > 0 and (absU128(checked(.sub, ca.rem, cb.rem) orelse return false) % g != 0);
            },
        };
    }

    fn verifyCongruence(allocator: Allocator, problem: Problem, cert: CongruenceCert) Allocator.Error!bool {
        const diseq = problem.disequality orelse return false;
        if (cert.steps.len == 0) return false;
        var derived: std.ArrayList(EqPair) = .empty;
        defer derived.deinit(allocator);
        try derived.ensureTotalCapacity(allocator, cert.steps.len);

        for (cert.steps) |st| {
            const pair: EqPair = switch (st) {
                .assume_eq => |idx| if (idx < problem.equalities.len) problem.equalities[idx] else return false,
                .refl => |n| .{ .lhs = n, .rhs = n },
                .symm => |s| if (s < derived.items.len) .{ .lhs = derived.items[s].rhs, .rhs = derived.items[s].lhs } else return false,
                .trans => |t| blk: {
                    if (t.left_step >= derived.items.len or t.right_step >= derived.items.len) return false;
                    const p1 = derived.items[t.left_step];
                    const p2 = derived.items[t.right_step];
                    if (p1.rhs != p2.lhs) return false;
                    break :blk .{ .lhs = p1.lhs, .rhs = p2.rhs };
                },
                .cong => |cg| blk: {
                    if (cg.lhs_node >= problem.app_nodes.len or cg.rhs_node >= problem.app_nodes.len) return false;
                    const a = problem.app_nodes[cg.lhs_node];
                    const b = problem.app_nodes[cg.rhs_node];
                    if (a.func_id != b.func_id or a.args.len != b.args.len or a.args.len != cg.arg_steps.len) return false;
                    for (a.args, b.args, cg.arg_steps) |aa, ba, sidx| {
                        if (sidx >= derived.items.len or derived.items[sidx].lhs != aa or derived.items[sidx].rhs != ba) return false;
                    }
                    break :blk .{ .lhs = cg.lhs_node, .rhs = cg.rhs_node };
                },
            };
            derived.appendAssumeCapacity(pair);
        }
        const last = derived.items[derived.items.len - 1];
        return (last.lhs == diseq.lhs and last.rhs == diseq.rhs) or (last.lhs == diseq.rhs and last.rhs == diseq.lhs);
    }

    fn verifyRup(allocator: Allocator, orig_clauses: []const []const u32, cert: RupCert) Allocator.Error!bool {
        var active: std.ArrayList([]const u32) = .empty;
        defer active.deinit(allocator);
        try active.appendSlice(allocator, orig_clauses);

        var max_var: u32 = 0;
        for (orig_clauses) |c| for (c) |l| if ((l >> 1) > max_var) {
            max_var = l >> 1;
        };
        for (cert.steps) |st| {
            const lits = switch (st) {
                .add => |l| l,
                .delete => |l| l,
            };
            for (lits) |l| if ((l >> 1) > max_var) {
                max_var = l >> 1;
            };
        }
        const assigns = try allocator.alloc(u8, @as(usize, max_var) + 1);
        defer allocator.free(assigns);

        for (cert.steps) |st| switch (st) {
            .delete => |del_lits| {
                for (active.items, 0..) |c, idx| {
                    if (std.mem.eql(u32, c, del_lits)) {
                        _ = active.swapRemove(idx);
                        break;
                    }
                }
            },
            .add => |clause| {
                @memset(assigns, 0);
                var conflict = false;
                for (clause) |lit| {
                    const v = lit >> 1;
                    const want: u8 = if ((lit & 1) == 0) 2 else 1; // assign `lit` FALSE
                    if (assigns[v] != 0 and assigns[v] != want) {
                        conflict = true;
                        break;
                    }
                    assigns[v] = want;
                }
                var changed = !conflict;
                while (changed) {
                    changed = false;
                    for (active.items) |c| {
                        var sat = false;
                        var unass: usize = 0;
                        var unit_lit: u32 = 0;
                        for (c) |l| {
                            const av = assigns[l >> 1];
                            if (av == 0) {
                                if (unass == 0 or unit_lit != l) {
                                    unass += 1;
                                    unit_lit = l;
                                }
                            } else if ((av == 1) == ((l & 1) == 0)) {
                                sat = true;
                                break;
                            }
                        }
                        if (sat) continue;
                        if (unass == 0) {
                            conflict = true;
                            changed = false;
                            break;
                        }
                        if (unass == 1) {
                            assigns[unit_lit >> 1] = if ((unit_lit & 1) == 0) 1 else 2;
                            changed = true;
                        }
                    }
                }
                if (!conflict) return false;
                if (clause.len == 0) return true;
                try active.append(allocator, clause);
            },
        };
        return false;
    }
};

fn buildBaseConstraints(allocator: Allocator, problem: Problem, out: *std.ArrayList(OwnedConstraint)) Allocator.Error!bool {
    if (problem.divisibilities.len > 0) {
        for (problem.inequalities) |c| for (c.terms) |t| if (t.var_id >= problem.aux_var_base) return false;
        for (problem.divisibilities) |d| {
            if (d.divisor <= 0) return false;
            for (d.terms) |t| if (t.var_id >= problem.aux_var_base) return false;
        }
    }
    for (problem.inequalities) |c| if (!(try appendScaledRow(allocator, out, c.terms, 1, null, 0, c.rhs))) return false;
    for (problem.divisibilities, 0..) |d, k| {
        const q_var = std.math.add(u32, problem.aux_var_base, @intCast(k)) catch return false;
        const neg_c = checked(.sub, 0, d.constant) orelse return false;
        const neg_d = checked(.sub, 0, d.divisor) orelse return false;
        if (!(try appendScaledRow(allocator, out, d.terms, 1, q_var, neg_d, neg_c))) return false;
        if (!(try appendScaledRow(allocator, out, d.terms, -1, q_var, d.divisor, d.constant))) return false;
    }
    return true;
}

fn appendScaledRow(allocator: Allocator, out: *std.ArrayList(OwnedConstraint), terms: []const Term, scale: i128, extra_var: ?u32, extra_coeff: i128, rhs: i128) Allocator.Error!bool {
    var acc: std.AutoHashMapUnmanaged(u32, i128) = .empty;
    defer acc.deinit(allocator);
    for (terms) |t| if (!(try addAcc(allocator, &acc, t.var_id, checked(.mul, t.coeff, scale) orelse return false))) return false;
    if (extra_var) |ev| if (!(try addAcc(allocator, &acc, ev, extra_coeff))) return false;
    const owned = try mapToTerms(allocator, &acc);
    errdefer allocator.free(owned);
    try out.append(allocator, .{ .terms = owned, .rhs = rhs });
    return true;
}

fn combineConstraints(allocator: Allocator, constraints: []const OwnedConstraint, weights: []const FarkasWeight) Allocator.Error!?OwnedConstraint {
    if (weights.len == 0) return null;
    var acc: std.AutoHashMapUnmanaged(u32, i128) = .empty;
    defer acc.deinit(allocator);
    var rhs_sum: i128 = 0;
    for (weights) |fw| {
        if (fw.weight <= 0 or fw.constraint_idx >= constraints.len) return null;
        const c = constraints[fw.constraint_idx];
        rhs_sum = checked(.add, rhs_sum, checked(.mul, fw.weight, c.rhs) orelse return null) orelse return null;
        for (c.terms) |t| if (!(try addAcc(allocator, &acc, t.var_id, checked(.mul, fw.weight, t.coeff) orelse return null))) return null;
    }
    return .{ .terms = try mapToTerms(allocator, &acc), .rhs = rhs_sum };
}

fn applySteps(allocator: Allocator, constraints: *std.ArrayList(OwnedConstraint), steps: []const CuttingPlaneStep) Allocator.Error!bool {
    for (steps) |st| {
        const next = switch (st) {
            .farkas_combine => |w| (try combineConstraints(allocator, constraints.items, w)) orelse return false,
            .cg_round => |cg| (try roundConstraint(allocator, constraints.items, cg.source_idx, cg.divisor)) orelse return false,
        };
        errdefer allocator.free(next.terms);
        try constraints.append(allocator, next);
    }
    return true;
}

fn roundConstraint(allocator: Allocator, constraints: []const OwnedConstraint, src_idx: u32, div: i128) Allocator.Error!?OwnedConstraint {
    if (div <= 0 or src_idx >= constraints.len) return null;
    const src = constraints[src_idx];
    for (src.terms) |t| if (@rem(t.coeff, div) != 0) return null;
    const new_rhs = floorDiv(src.rhs, div) orelse return null;
    const terms = try allocator.alloc(Term, src.terms.len);
    for (src.terms, 0..) |t, idx| terms[idx] = .{ .var_id = t.var_id, .coeff = @divExact(t.coeff, div) };
    return .{ .terms = terms, .rhs = new_rhs };
}

fn addAcc(allocator: Allocator, acc: *std.AutoHashMapUnmanaged(u32, i128), var_id: u32, delta: i128) Allocator.Error!bool {
    if (delta == 0) return true;
    const entry = try acc.getOrPut(allocator, var_id);
    entry.value_ptr.* = if (entry.found_existing) checked(.add, entry.value_ptr.*, delta) orelse return false else delta;
    return true;
}

fn mapToTerms(allocator: Allocator, acc: *const std.AutoHashMapUnmanaged(u32, i128)) Allocator.Error![]Term {
    var count: usize = 0;
    var it = acc.iterator();
    while (it.next()) |e| if (e.value_ptr.* != 0) {
        count += 1;
    };
    const out = try allocator.alloc(Term, count);
    var idx: usize = 0;
    var it2 = acc.iterator();
    while (it2.next()) |e| if (e.value_ptr.* != 0) {
        out[idx] = .{ .var_id = e.key_ptr.*, .coeff = e.value_ptr.* };
        idx += 1;
    };
    return out;
}

fn sumUniCoeff(terms: []const Term, var_id: u32) ?i128 {
    var coeff: i128 = 0;
    for (terms) |t| {
        if (t.coeff == 0) continue;
        if (t.var_id != var_id) return null;
        coeff = checked(.add, coeff, t.coeff) orelse return null;
    }
    return coeff;
}

fn extractUniBound(ineqs: []const LinearConstraint, idx: u32, var_id: u32, want_lower: bool) ?i128 {
    if (idx >= ineqs.len) return null;
    const coeff = sumUniCoeff(ineqs[idx].terms, var_id) orelse return null;
    if (!want_lower) return if (coeff > 0) floorDiv(ineqs[idx].rhs, coeff) else null;
    if (coeff >= 0) return null;
    const a = checked(.sub, 0, coeff) orelse return null;
    const neg_rhs = checked(.sub, 0, ineqs[idx].rhs) orelse return null;
    const q = @divTrunc(neg_rhs, a);
    return if (@rem(neg_rhs, a) != 0 and neg_rhs > 0) q + 1 else q;
}

fn extractUniMod(divs: []const DivConstraint, idx: u32, var_id: u32) ?struct { rem: i128, mod: i128 } {
    if (idx >= divs.len or divs[idx].divisor <= 0) return null;
    const coeff = sumUniCoeff(divs[idx].terms, var_id) orelse return null;
    if (coeff == 1) return .{ .rem = floorMod(checked(.sub, 0, divs[idx].constant) orelse return null, divs[idx].divisor) orelse return null, .mod = divs[idx].divisor };
    if (coeff == -1) return .{ .rem = floorMod(divs[idx].constant, divs[idx].divisor) orelse return null, .mod = divs[idx].divisor };
    return null;
}

fn freeSteps(allocator: Allocator, steps: []const CuttingPlaneStep) void {
    for (steps) |st| if (st == .farkas_combine) allocator.free(st.farkas_combine);
    allocator.free(steps);
}

fn truncateConstraints(allocator: Allocator, list: *std.ArrayList(OwnedConstraint), mark: usize) void {
    for (list.items[mark..]) |c| allocator.free(c.terms);
    list.shrinkRetainingCapacity(mark);
}

fn checked(comptime op: enum { add, sub, mul }, a: i128, b: i128) ?i128 {
    const r = switch (op) {
        .add => @addWithOverflow(a, b),
        .sub => @subWithOverflow(a, b),
        .mul => @mulWithOverflow(a, b),
    };
    return if (r[1] == 0) r[0] else null;
}

fn absU128(x: i128) u128 {
    return if (x < 0) @as(u128, 0) -% @as(u128, @bitCast(x)) else @as(u128, @intCast(x));
}

fn gcdU128(a_in: u128, b_in: u128) u128 {
    var a = a_in;
    var b = b_in;
    while (b != 0) {
        const t = a % b;
        a = b;
        b = t;
    }
    return a;
}

fn floorDiv(a: i128, b: i128) ?i128 {
    if (b <= 0) return null;
    const q = @divTrunc(a, b);
    return if (@rem(a, b) != 0 and a < 0) q - 1 else q;
}

fn floorMod(a: i128, b: i128) ?i128 {
    return checked(.sub, a, checked(.mul, floorDiv(a, b) orelse return null, b) orelse return null);
}

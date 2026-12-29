//! Multivariate Polynomial Ring & Bounded Buchberger / Gröbner-Basis Ideal Reduction (`src/poly.zig`).
//!
//! Provides canonical sparse polynomials in `R[x_0, ..., x_{max_vars - 1}]`, admissible monomial
//! orders (`grlex`, `lex`), S-polynomial construction, Buchberger's First Criterion (coprime
//! leading monomials), multivariate normal-form reduction (both leading and tail terms), and
//! bounded auto-interreduced Gröbner basis computation for `QF_NRA` / `QF_NIA` preprocessing.

const std = @import("std");
const Allocator = std.mem.Allocator;

pub const max_vars: usize = 12;
pub const VarId = u8;

pub const MonomialOrder = enum(u8) {
    /// Graded lexicographic (`totalDegree` first, then `x_{max_vars-1} > ... > x_0`).
    grlex,
    /// Pure lexicographic (`x_{max_vars-1} > ... > x_0`, ideal for variable elimination).
    lex,
};

pub const Monomial = struct {
    coeff: f64,
    exp: [max_vars]u8 = .{0} ** max_vars,

    pub fn totalDegree(self: Monomial) u16 {
        var d: u16 = 0;
        for (self.exp) |e| d += e;
        return d;
    }

    pub fn sameExponents(a: Monomial, b: Monomial) bool {
        return std.mem.eql(u8, &a.exp, &b.exp);
    }

    /// Canonical `grlex` storage order (`totalDegree`, then `x_{max_vars-1} > ... > x_0`).
    pub fn lessThan(_: void, a: Monomial, b: Monomial) bool {
        const da = a.totalDegree();
        const db = b.totalDegree();
        if (da != db) return da < db;
        var idx: usize = max_vars;
        while (idx > 0) {
            idx -= 1;
            if (a.exp[idx] != b.exp[idx]) return a.exp[idx] < b.exp[idx];
        }
        return false;
    }

    pub fn lessThanOrder(order: MonomialOrder, a: Monomial, b: Monomial) bool {
        switch (order) {
            .grlex => return lessThan({}, a, b),
            .lex => {
                var idx: usize = max_vars;
                while (idx > 0) {
                    idx -= 1;
                    if (a.exp[idx] != b.exp[idx]) return a.exp[idx] < b.exp[idx];
                }
                return false;
            },
        }
    }
};

pub inline fn expDivides(den: [max_vars]u8, num: [max_vars]u8) bool {
    for (0..max_vars) |v| {
        if (den[v] > num[v]) return false;
    }
    return true;
}

pub inline fn expSub(num: [max_vars]u8, den: [max_vars]u8) [max_vars]u8 {
    var out: [max_vars]u8 = .{0} ** max_vars;
    for (0..max_vars) |v| {
        out[v] = num[v] - den[v];
    }
    return out;
}

pub inline fn expLcm(a: [max_vars]u8, b: [max_vars]u8) [max_vars]u8 {
    var out: [max_vars]u8 = .{0} ** max_vars;
    for (0..max_vars) |v| {
        out[v] = @max(a[v], b[v]);
    }
    return out;
}

/// Buchberger's First Criterion: `gcd(LM(f), LM(g)) == 1` => `S(f, g)` reduces to `0` modulo `{f, g}`!
pub inline fn expAreCoprime(a: [max_vars]u8, b: [max_vars]u8) bool {
    for (0..max_vars) |v| {
        if (a[v] > 0 and b[v] > 0) return false;
    }
    return true;
}

pub inline fn expTotalDegree(e: [max_vars]u8) u16 {
    var d: u16 = 0;
    for (e) |k| d += k;
    return d;
}

/// Canonical sparse multivariate polynomial in `R[x_0, ..., x_{max_vars - 1}]`.
pub const MultiPoly = struct {
    terms: []Monomial = &.{},

    pub fn deinit(self: *MultiPoly, allocator: Allocator) void {
        if (self.terms.len > 0) allocator.free(self.terms);
        self.terms = &.{};
    }

    pub fn clone(self: MultiPoly, allocator: Allocator) Allocator.Error!MultiPoly {
        if (self.terms.len == 0) return .{ .terms = &.{} };
        return .{ .terms = try allocator.dupe(Monomial, self.terms) };
    }

    pub fn zero() MultiPoly {
        return .{ .terms = &.{} };
    }

    pub fn isZero(self: MultiPoly) bool {
        return self.terms.len == 0;
    }

    pub fn isConstant(self: MultiPoly) ?f64 {
        if (self.terms.len == 0) return 0.0;
        if (self.terms.len == 1 and self.terms[0].totalDegree() == 0) return self.terms[0].coeff;
        return null;
    }

    pub fn constant(allocator: Allocator, c: f64) Allocator.Error!MultiPoly {
        if (@abs(c) <= 1e-15) return zero();
        const t = try allocator.alloc(Monomial, 1);
        t[0] = .{ .coeff = c };
        return .{ .terms = t };
    }

    pub fn variable(allocator: Allocator, v: VarId) Allocator.Error!MultiPoly {
        std.debug.assert(v < max_vars);
        const t = try allocator.alloc(Monomial, 1);
        t[0] = .{ .coeff = 1.0 };
        t[0].exp[v] = 1;
        return .{ .terms = t };
    }

    pub fn fromMonomialsOwned(allocator: Allocator, raw: *std.ArrayList(Monomial)) Allocator.Error!MultiPoly {
        if (raw.items.len == 0) return zero();
        std.mem.sort(Monomial, raw.items, {}, Monomial.lessThan);

        var max_mag: f64 = 0.0;
        for (raw.items) |m| max_mag = @max(max_mag, @abs(m.coeff));
        const cutoff = @max(1e-14, max_mag * 1e-13);

        var w: usize = 0;
        for (raw.items) |m| {
            if (w > 0 and Monomial.sameExponents(raw.items[w - 1], m)) {
                raw.items[w - 1].coeff += m.coeff;
            } else {
                raw.items[w] = m;
                w += 1;
            }
        }
        var out_w: usize = 0;
        for (raw.items[0..w]) |m| {
            if (@abs(m.coeff) > cutoff) {
                raw.items[out_w] = m;
                out_w += 1;
            }
        }
        if (out_w == 0) return zero();
        const slice = try allocator.dupe(Monomial, raw.items[0..out_w]);
        return .{ .terms = slice };
    }

    pub fn leadingMonomial(self: MultiPoly, order: MonomialOrder) ?Monomial {
        if (self.terms.len == 0) return null;
        if (order == .grlex) return self.terms[self.terms.len - 1];
        var best = self.terms[0];
        for (self.terms[1..]) |m| {
            if (Monomial.lessThanOrder(.lex, best, m)) best = m;
        }
        return best;
    }

    /// Makes `self` monic (`leadingMonomial(order).coeff == 1.0`).
    pub fn makeMonic(self: MultiPoly, allocator: Allocator, order: MonomialOrder) Allocator.Error!MultiPoly {
        const lm = self.leadingMonomial(order) orelse return zero();
        if (@abs(lm.coeff) <= 1e-15) return zero();
        var list: std.ArrayList(Monomial) = .empty;
        defer list.deinit(allocator);
        try list.ensureTotalCapacity(allocator, self.terms.len);
        const inv = 1.0 / lm.coeff;
        for (self.terms) |m| {
            const c = m.coeff * inv;
            if (@abs(c) > 1e-13) {
                var nm = m;
                nm.coeff = c;
                list.appendAssumeCapacity(nm);
            }
        }
        return fromMonomialsOwned(allocator, &list);
    }

    pub fn mulShift(self: MultiPoly, allocator: Allocator, factor: f64, shift: [max_vars]u8) Allocator.Error!MultiPoly {
        if (self.terms.len == 0 or @abs(factor) <= 1e-15) return zero();
        var list: std.ArrayList(Monomial) = .empty;
        defer list.deinit(allocator);
        try list.ensureTotalCapacity(allocator, self.terms.len);
        for (self.terms) |m| {
            var nm: Monomial = .{ .coeff = m.coeff * factor };
            for (0..max_vars) |v| nm.exp[v] = m.exp[v] +| shift[v];
            list.appendAssumeCapacity(nm);
        }
        return fromMonomialsOwned(allocator, &list);
    }

    pub fn maxVar(self: MultiPoly) ?VarId {
        var best: ?VarId = null;
        for (self.terms) |m| {
            var v: usize = max_vars;
            while (v > 0) {
                v -= 1;
                if (m.exp[v] > 0) {
                    const vid: VarId = @intCast(v);
                    if (best == null or vid > best.?) best = vid;
                    break;
                }
            }
        }
        return best;
    }

    pub fn degreeIn(self: MultiPoly, v: VarId) usize {
        var d: usize = 0;
        for (self.terms) |m| {
            if (m.exp[v] > d) d = m.exp[v];
        }
        return d;
    }

    pub fn evalFull(self: MultiPoly, vals: []const f64) f64 {
        var sum: f64 = 0.0;
        for (self.terms) |m| {
            var prod: f64 = m.coeff;
            for (0..@min(vals.len, max_vars)) |v| {
                const e = m.exp[v];
                if (e == 1) {
                    prod *= vals[v];
                } else if (e > 1) {
                    var p: f64 = 1.0;
                    for (0..e) |_| p *= vals[v];
                    prod *= p;
                }
            }
            sum += prod;
        }
        return sum;
    }

    pub fn evalToUnivariate(
        self: MultiPoly,
        allocator: Allocator,
        main_var: VarId,
        partial: []const f64,
    ) Allocator.Error![]f64 {
        const deg = self.degreeIn(main_var);
        const coeffs = try allocator.alloc(f64, deg + 1);
        @memset(coeffs, 0.0);

        for (self.terms) |m| {
            var prod: f64 = m.coeff;
            for (0..main_var) |v| {
                const e = m.exp[v];
                if (e == 1) {
                    prod *= partial[v];
                } else if (e > 1) {
                    var p: f64 = 1.0;
                    for (0..e) |_| p *= partial[v];
                    prod *= p;
                }
            }
            coeffs[m.exp[main_var]] += prod;
        }
        return coeffs;
    }

    pub fn neg(self: MultiPoly, allocator: Allocator) Allocator.Error!MultiPoly {
        if (self.terms.len == 0) return zero();
        const out = try allocator.dupe(Monomial, self.terms);
        for (out) |*m| m.coeff = -m.coeff;
        return .{ .terms = out };
    }

    pub fn scale(self: MultiPoly, allocator: Allocator, factor: f64) Allocator.Error!MultiPoly {
        if (self.terms.len == 0 or @abs(factor) <= 1e-15) return zero();
        const out = try allocator.dupe(Monomial, self.terms);
        for (out) |*m| m.coeff *= factor;
        return .{ .terms = out };
    }

    pub fn normalizeUnit(self: MultiPoly, allocator: Allocator) Allocator.Error!MultiPoly {
        if (self.terms.len == 0) return zero();
        var max_abs: f64 = 0.0;
        for (self.terms) |m| max_abs = @max(max_abs, @abs(m.coeff));
        if (max_abs <= 1e-15) return zero();
        const sign: f64 = if (self.terms[self.terms.len - 1].coeff < 0.0) -1.0 else 1.0;
        var list: std.ArrayList(Monomial) = .empty;
        defer list.deinit(allocator);
        try list.ensureTotalCapacity(allocator, self.terms.len);
        const inv = sign / max_abs;
        for (self.terms) |m| {
            const c = m.coeff * inv;
            if (@abs(c) > 1e-12) {
                var nm = m;
                nm.coeff = c;
                list.appendAssumeCapacity(nm);
            }
        }
        return fromMonomialsOwned(allocator, &list);
    }

    pub fn approxEqualUpToSign(a: MultiPoly, b: MultiPoly) bool {
        if (a.terms.len != b.terms.len) return false;
        if (a.terms.len == 0) return true;
        var same_pos = true;
        var same_neg = true;
        for (a.terms, b.terms) |ma, mb| {
            if (!Monomial.sameExponents(ma, mb)) return false;
            if (@abs(ma.coeff - mb.coeff) > 1e-8) same_pos = false;
            if (@abs(ma.coeff + mb.coeff) > 1e-8) same_neg = false;
        }
        return same_pos or same_neg;
    }

    pub fn add(allocator: Allocator, a: MultiPoly, b: MultiPoly) Allocator.Error!MultiPoly {
        var list: std.ArrayList(Monomial) = .empty;
        defer list.deinit(allocator);
        try list.ensureTotalCapacity(allocator, a.terms.len + b.terms.len);
        list.appendSliceAssumeCapacity(a.terms);
        list.appendSliceAssumeCapacity(b.terms);
        return fromMonomialsOwned(allocator, &list);
    }

    pub fn sub(allocator: Allocator, a: MultiPoly, b: MultiPoly) Allocator.Error!MultiPoly {
        var list: std.ArrayList(Monomial) = .empty;
        defer list.deinit(allocator);
        try list.ensureTotalCapacity(allocator, a.terms.len + b.terms.len);
        list.appendSliceAssumeCapacity(a.terms);
        for (b.terms) |m| {
            var nm = m;
            nm.coeff = -m.coeff;
            list.appendAssumeCapacity(nm);
        }
        return fromMonomialsOwned(allocator, &list);
    }

    pub fn mul(allocator: Allocator, a: MultiPoly, b: MultiPoly) Allocator.Error!MultiPoly {
        if (a.terms.len == 0 or b.terms.len == 0) return zero();
        var list: std.ArrayList(Monomial) = .empty;
        defer list.deinit(allocator);
        try list.ensureTotalCapacity(allocator, a.terms.len * b.terms.len);
        for (a.terms) |ma| {
            for (b.terms) |mb| {
                var prod: Monomial = .{ .coeff = ma.coeff * mb.coeff };
                for (0..max_vars) |v| {
                    prod.exp[v] = ma.exp[v] +| mb.exp[v];
                }
                list.appendAssumeCapacity(prod);
            }
        }
        return fromMonomialsOwned(allocator, &list);
    }

    pub fn pow(allocator: Allocator, base: MultiPoly, exp_n: u8) Allocator.Error!MultiPoly {
        if (exp_n == 0) return constant(allocator, 1.0);
        if (exp_n == 1) return base.clone(allocator);
        var acc = try constant(allocator, 1.0);
        errdefer acc.deinit(allocator);
        for (0..exp_n) |_| {
            const next = try mul(allocator, acc, base);
            acc.deinit(allocator);
            acc = next;
        }
        return acc;
    }

    pub fn derivative(self: MultiPoly, allocator: Allocator, v: VarId) Allocator.Error!MultiPoly {
        var list: std.ArrayList(Monomial) = .empty;
        defer list.deinit(allocator);
        for (self.terms) |m| {
            const e = m.exp[v];
            if (e == 0) continue;
            var dm = m;
            dm.coeff *= @floatFromInt(e);
            dm.exp[v] = e - 1;
            try list.append(allocator, dm);
        }
        return fromMonomialsOwned(allocator, &list);
    }

    pub fn coeffInVar(self: MultiPoly, allocator: Allocator, v: VarId, deg: usize) Allocator.Error!MultiPoly {
        var list: std.ArrayList(Monomial) = .empty;
        defer list.deinit(allocator);
        for (self.terms) |m| {
            if (m.exp[v] == deg) {
                var cm = m;
                cm.exp[v] = 0;
                try list.append(allocator, cm);
            }
        }
        return fromMonomialsOwned(allocator, &list);
    }

    pub fn maxTotalDegree(self: MultiPoly) u16 {
        var d: u16 = 0;
        for (self.terms) |m| {
            const td = m.totalDegree();
            if (td > d) d = td;
        }
        return d;
    }

    pub fn constantValue(self: MultiPoly) ?f64 {
        if (self.terms.len == 0) return 0.0;
        if (self.terms.len == 1 and self.terms[0].totalDegree() == 0) return self.terms[0].coeff;
        return null;
    }

    pub fn substituteVar(self: MultiPoly, allocator: Allocator, v: VarId, repl: MultiPoly) Allocator.Error!MultiPoly {
        if (self.degreeIn(v) == 0) return self.clone(allocator);
        var acc = zero();
        errdefer acc.deinit(allocator);

        for (self.terms) |m| {
            const ev = m.exp[v];
            var base_m = m;
            base_m.exp[v] = 0;
            var base_list: std.ArrayList(Monomial) = .empty;
            defer base_list.deinit(allocator);
            try base_list.append(allocator, base_m);
            var base_p = try fromMonomialsOwned(allocator, &base_list);
            defer base_p.deinit(allocator);

            if (ev == 0) {
                const next = try add(allocator, acc, base_p);
                acc.deinit(allocator);
                acc = next;
            } else {
                var pw = try pow(allocator, repl, ev);
                defer pw.deinit(allocator);
                var term_p = try mul(allocator, base_p, pw);
                defer term_p.deinit(allocator);
                const next = try add(allocator, acc, term_p);
                acc.deinit(allocator);
                acc = next;
            }
        }
        return acc;
    }

    pub fn halveVarExponent(self: MultiPoly, allocator: Allocator, v: VarId) Allocator.Error!MultiPoly {
        if (self.terms.len == 0) return zero();
        var list: std.ArrayList(Monomial) = .empty;
        defer list.deinit(allocator);
        try list.ensureTotalCapacity(allocator, self.terms.len);
        for (self.terms) |m| {
            var nm = m;
            std.debug.assert((nm.exp[v] & 1) == 0);
            nm.exp[v] >>= 1;
            list.appendAssumeCapacity(nm);
        }
        return fromMonomialsOwned(allocator, &list);
    }

    pub fn permuteVars(self: MultiPoly, allocator: Allocator, old_to_new: []const u8) Allocator.Error!MultiPoly {
        if (self.terms.len == 0) return zero();
        var list: std.ArrayList(Monomial) = .empty;
        defer list.deinit(allocator);
        try list.ensureTotalCapacity(allocator, self.terms.len);
        for (self.terms) |m| {
            var nm: Monomial = .{ .coeff = m.coeff };
            for (0..max_vars) |ov| {
                if (m.exp[ov] > 0) {
                    nm.exp[old_to_new[ov]] = m.exp[ov];
                }
            }
            list.appendAssumeCapacity(nm);
        }
        return fromMonomialsOwned(allocator, &list);
    }
};

// ===========================================================================
// Bounded Buchberger / S-Polynomial Gröbner Ideal Reduction Engine
// ===========================================================================

pub const BuchbergerConfig = struct {
    max_spolys: usize = 48,
    max_basis: usize = 24,
    max_degree: u16 = 4,
    max_terms: usize = 24,
    max_reduction_steps: usize = 32,
};

pub const ReduceResult = struct {
    poly: MultiPoly,
    steps: usize,
};

pub const GroebnerResult = union(enum) {
    /// Ideal contains `1` (nonzero constant polynomial `c == 0`), proving unconditional `UNSAT`!
    inconsistent,
    /// Bounded interreduced Gröbner basis (caller frees each `MultiPoly` and the slice).
    basis: struct {
        polys: []MultiPoly,
        spolys_computed: usize,
        reductions: usize,
    },

    pub fn deinit(self: *GroebnerResult, allocator: Allocator) void {
        if (self.* == .basis) {
            for (self.basis.polys) |*p| p.deinit(allocator);
            if (self.basis.polys.len > 0) allocator.free(self.basis.polys);
        }
    }
};

/// Exact Buchberger S-polynomial:
/// `S(f, g) = (lcm(LM(f), LM(g)) / LT(f)) * f - (lcm(LM(f), LM(g)) / LT(g)) * g`.
pub fn sPolynomial(
    allocator: Allocator,
    f: MultiPoly,
    g: MultiPoly,
    order: MonomialOrder,
) Allocator.Error!MultiPoly {
    const lmf = f.leadingMonomial(order) orelse return MultiPoly.zero();
    const lmg = g.leadingMonomial(order) orelse return MultiPoly.zero();
    if (@abs(lmf.coeff) <= 1e-15 or @abs(lmg.coeff) <= 1e-15) return MultiPoly.zero();

    const lcm_exp = expLcm(lmf.exp, lmg.exp);
    const shift_f = expSub(lcm_exp, lmf.exp);
    const shift_g = expSub(lcm_exp, lmg.exp);

    var tf = try f.mulShift(allocator, 1.0 / lmf.coeff, shift_f);
    defer tf.deinit(allocator);
    var tg = try g.mulShift(allocator, 1.0 / lmg.coeff, shift_g);
    defer tg.deinit(allocator);

    return MultiPoly.sub(allocator, tf, tg);
}

/// Multivariate normal-form reduction of `poly_in` modulo `basis` (reducing both leading and tail terms).
/// Optional `skip_idx` skips `basis[skip_idx]` during basis auto-interreduction.
pub fn reduceModuloBasisEx(
    allocator: Allocator,
    poly_in: MultiPoly,
    basis: []const MultiPoly,
    order: MonomialOrder,
    cfg: BuchbergerConfig,
    skip_idx: ?usize,
) Allocator.Error!ReduceResult {
    var cur = try poly_in.clone(allocator);
    errdefer cur.deinit(allocator);

    var steps: usize = 0;
    while (steps < cfg.max_reduction_steps and !cur.isZero()) {
        // Pick largest reducible term `mt` of `cur` under `order`:
        var best_term: ?Monomial = null;
        var best_g_idx: usize = 0;
        var best_lm_g: Monomial = undefined;

        for (cur.terms) |mt| {
            if (best_term != null and !Monomial.lessThanOrder(order, best_term.?, mt)) continue;
            for (basis, 0..) |g, g_idx| {
                if (skip_idx != null and skip_idx.? == g_idx) continue;
                const lmg = g.leadingMonomial(order) orelse continue;
                if (lmg.totalDegree() == 0) continue;
                if (@abs(lmg.coeff) <= 1e-12) continue;
                if (expDivides(lmg.exp, mt.exp)) {
                    const shift = expSub(mt.exp, lmg.exp);
                    const cand_deg = expTotalDegree(shift) + g.maxTotalDegree();
                    if (cand_deg > cfg.max_degree and cand_deg > cur.maxTotalDegree()) continue;
                    best_term = mt;
                    best_g_idx = g_idx;
                    best_lm_g = lmg;
                    break;
                }
            }
        }

        const target_mt = best_term orelse break;
        const g = basis[best_g_idx];
        const shift = expSub(target_mt.exp, best_lm_g.exp);
        const scale_factor = -target_mt.coeff / best_lm_g.coeff;

        var delta = try g.mulShift(allocator, scale_factor, shift);
        defer delta.deinit(allocator);

        var next_cur = try MultiPoly.add(allocator, cur, delta);
        if (next_cur.terms.len > cfg.max_terms) {
            next_cur.deinit(allocator);
            break;
        }
        cur.deinit(allocator);
        cur = next_cur;
        steps += 1;
    }

    return .{ .poly = cur, .steps = steps };
}

pub fn reduceModuloBasis(
    allocator: Allocator,
    poly_in: MultiPoly,
    basis: []const MultiPoly,
    order: MonomialOrder,
    cfg: BuchbergerConfig,
) Allocator.Error!ReduceResult {
    return reduceModuloBasisEx(allocator, poly_in, basis, order, cfg, null);
}

/// Computes a bounded, auto-interreduced Gröbner basis for `eq_polys` under `order`.
pub fn computeBoundedGroebnerBasis(
    allocator: Allocator,
    eq_polys: []const MultiPoly,
    order: MonomialOrder,
    cfg: BuchbergerConfig,
) Allocator.Error!GroebnerResult {
    var basis: std.ArrayList(MultiPoly) = .empty;
    errdefer {
        for (basis.items) |*p| p.deinit(allocator);
        basis.deinit(allocator);
    }

    var reductions: usize = 0;
    var spolys: usize = 0;

    for (eq_polys) |ep| {
        if (ep.isZero()) continue;
        if (ep.constantValue()) |cv| {
            if (@abs(cv) > 1e-9) {
                for (basis.items) |*p| p.deinit(allocator);
                basis.deinit(allocator);
                return .inconsistent;
            }
            continue;
        }
        var red = try reduceModuloBasis(allocator, ep, basis.items, order, cfg);
        defer red.poly.deinit(allocator);
        reductions += red.steps;
        if (red.poly.isZero()) {
            continue;
        }
        if (red.poly.constantValue()) |cv| {
            if (@abs(cv) > 1e-8) {
                for (basis.items) |*p| p.deinit(allocator);
                basis.deinit(allocator);
                return .inconsistent;
            }
            continue;
        }
        var monic = try red.poly.makeMonic(allocator, order);
        errdefer monic.deinit(allocator);
        if (basis.items.len < cfg.max_basis) {
            try basis.append(allocator, monic);
        } else {
            monic.deinit(allocator);
        }
    }

    const Pair = struct { i: usize, j: usize, deg: u16 };
    var pairs: std.ArrayList(Pair) = .empty;
    defer pairs.deinit(allocator);

    for (0..basis.items.len) |i| {
        const lmi = basis.items[i].leadingMonomial(order) orelse continue;
        for (i + 1..basis.items.len) |j| {
            const lmj = basis.items[j].leadingMonomial(order) orelse continue;
            if (expAreCoprime(lmi.exp, lmj.exp)) continue;
            const d = expTotalDegree(expLcm(lmi.exp, lmj.exp));
            if (d <= cfg.max_degree) {
                try pairs.append(allocator, .{ .i = i, .j = j, .deg = d });
            }
        }
    }

    var head: usize = 0;
    while (head < pairs.items.len and spolys < cfg.max_spolys and basis.items.len < cfg.max_basis) {
        // Sugar / normal selection strategy: pick lowest-LCM-degree critical pair first!
        var best_k = head;
        for (head + 1..pairs.items.len) |k| {
            if (pairs.items[k].deg < pairs.items[best_k].deg) best_k = k;
        }
        if (best_k != head) std.mem.swap(Pair, &pairs.items[head], &pairs.items[best_k]);
        const pr = pairs.items[head];
        head += 1;

        const fi = basis.items[pr.i];
        const fj = basis.items[pr.j];
        const lmi = fi.leadingMonomial(order) orelse continue;
        const lmj = fj.leadingMonomial(order) orelse continue;
        if (expAreCoprime(lmi.exp, lmj.exp)) continue;

        var red = blk_sp: {
            var sp = try sPolynomial(allocator, fi, fj, order);
            defer sp.deinit(allocator);
            spolys += 1;
            if (sp.isZero()) continue;
            break :blk_sp try reduceModuloBasis(allocator, sp, basis.items, order, cfg);
        };
        defer red.poly.deinit(allocator);
        reductions += red.steps;

        if (red.poly.isZero()) {
            continue;
        }
        if (red.poly.constantValue()) |cv| {
            if (@abs(cv) > 1e-7) {
                for (basis.items) |*p| p.deinit(allocator);
                basis.deinit(allocator);
                return .inconsistent;
            }
            continue;
        }
        if (red.poly.maxTotalDegree() > cfg.max_degree or red.poly.terms.len > cfg.max_terms) {
            continue;
        }

        var monic = try red.poly.makeMonic(allocator, order);
        if (monic.isZero()) {
            monic.deinit(allocator);
            continue;
        }

        var duplicate = false;
        for (basis.items) |existing| {
            if (MultiPoly.approxEqualUpToSign(existing, monic)) {
                duplicate = true;
                break;
            }
        }
        if (duplicate) {
            monic.deinit(allocator);
            continue;
        }

        const new_idx = basis.items.len;
        {
            errdefer monic.deinit(allocator);
            try basis.append(allocator, monic);
        }
        const lm_new = basis.items[new_idx].leadingMonomial(order).?;
        for (0..new_idx) |prev_idx| {
            const lm_prev = basis.items[prev_idx].leadingMonomial(order) orelse continue;
            if (expAreCoprime(lm_prev.exp, lm_new.exp)) continue;
            const d = expTotalDegree(expLcm(lm_prev.exp, lm_new.exp));
            if (d <= cfg.max_degree) {
                try pairs.append(allocator, .{ .i = prev_idx, .j = new_idx, .deg = d });
            }
        }
    }

    // Final auto-interreduction pass so linear/low-degree basis elements simplify earlier ones:
    var idx: usize = 0;
    while (idx < basis.items.len) : (idx += 1) {
        if (basis.items[idx].isZero()) continue;
        var red = try reduceModuloBasisEx(allocator, basis.items[idx], basis.items, order, cfg, idx);
        defer red.poly.deinit(allocator);
        reductions += red.steps;
        if (red.poly.isZero()) {
            basis.items[idx].deinit(allocator);
            basis.items[idx] = MultiPoly.zero();
            continue;
        }
        if (red.poly.constantValue()) |cv| {
            if (@abs(cv) > 1e-7) {
                for (basis.items) |*p| p.deinit(allocator);
                basis.deinit(allocator);
                return .inconsistent;
            }
            continue;
        }
        const monic = try red.poly.makeMonic(allocator, order);
        basis.items[idx].deinit(allocator);
        basis.items[idx] = monic;
    }

    var w: usize = 0;
    for (basis.items) |p| {
        if (!p.isZero()) {
            basis.items[w] = p;
            w += 1;
        }
    }
    basis.shrinkRetainingCapacity(w);

    return .{ .basis = .{
        .polys = try basis.toOwnedSlice(allocator),
        .spolys_computed = spolys,
        .reductions = reductions,
    } };
}

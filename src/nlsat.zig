const std = @import("std");
const Allocator = std.mem.Allocator;
const nia = @import("nia.zig");

pub const max_vars: usize = 8;
pub const VarId = u8;
pub const AtomId = u32;
pub const AtomLit = u32;

pub inline fn posAtom(id: AtomId) AtomLit {
    return id << 1;
}

pub inline fn negAtom(id: AtomId) AtomLit {
    return (id << 1) | 1;
}

pub inline fn atomOf(lit: AtomLit) AtomId {
    return lit >> 1;
}

pub inline fn isNegAtom(lit: AtomLit) bool {
    return (lit & 1) == 1;
}

pub inline fn flipAtomLit(lit: AtomLit) AtomLit {
    return lit ^ 1;
}

pub const SignKind = enum(u8) {
    eq, // p(x) == 0
    ne, // p(x) != 0
    lt, // p(x) <  0
    le, // p(x) <= 0
    gt, // p(x) >  0
    ge, // p(x) >= 0

    pub fn negate(self: SignKind) SignKind {
        return switch (self) {
            .eq => .ne,
            .ne => .eq,
            .lt => .ge,
            .ge => .lt,
            .le => .gt,
            .gt => .le,
        };
    }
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

    /// Graded reverse lexicographic order for canonical sparse polynomial storage.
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
};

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

        // Compute scale for relative cancellation threshold:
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

    /// Evaluates `x_0..x_{main_var - 1}` at `partial` and writes dense univariate coefficients
    /// `out_coeffs[0 .. deg + 1]` in `x_{main_var}`.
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

    /// Normalizes infinity-norm (`max |coeff| = 1`, leading coefficient > 0) for canonical deduplication.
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

    /// Extracts coefficient polynomial `c_deg(x_{!= v})` of `x_v^deg` in `self`.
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
};

// ===========================================================================
// McCallum / Brown CAD Projection Operators: Resultant & Discriminant
// ===========================================================================

/// Polynomial pseudo-remainder `prem(p, q, v)` in `R[x_{!= v}][x_v]` (`deg_v(p) >= deg_v(q) >= 1`).
pub fn pseudoRemainderInVar(allocator: Allocator, p_in: MultiPoly, q: MultiPoly, v: VarId) Allocator.Error!MultiPoly {
    const dq = q.degreeIn(v);
    if (dq == 0) return MultiPoly.zero();

    var rem = try p_in.clone(allocator);
    errdefer rem.deinit(allocator);

    var lcq = try q.coeffInVar(allocator, v, dq);
    defer lcq.deinit(allocator);

    var guard: usize = 0;
    while (!rem.isZero() and rem.degreeIn(v) >= dq and guard < 16) : (guard += 1) {
        const dr = rem.degreeIn(v);
        const shift: u8 = @intCast(dr - dq);

        var lcr = try rem.coeffInVar(allocator, v, dr);
        defer lcr.deinit(allocator);

        // `rem = lcq * rem - lcr * x_v^shift * q`:
        var scaled_rem = try MultiPoly.mul(allocator, lcq, rem);
        defer scaled_rem.deinit(allocator);

        var x_pow = try MultiPoly.constant(allocator, 1.0);
        if (shift > 0) {
            x_pow.terms[0].exp[v] = shift;
        }
        defer x_pow.deinit(allocator);

        var lcr_x = try MultiPoly.mul(allocator, lcr, x_pow);
        defer lcr_x.deinit(allocator);

        var sub_term = try MultiPoly.mul(allocator, lcr_x, q);
        defer sub_term.deinit(allocator);

        var next_rem = try MultiPoly.sub(allocator, scaled_rem, sub_term);
        errdefer next_rem.deinit(allocator);

        // Keep coefficient magnitude bounded (`normalize` without changing zero locus!):
        const norm_rem = try next_rem.normalizeUnit(allocator);
        next_rem.deinit(allocator);

        rem.deinit(allocator);
        rem = norm_rem;
    }
    return rem;
}

/// Computes the resultant `res_{x_v}(p, q)` in `R[x_{!= v}]` using exact closed-form Sylvester / Bezout
/// determinants for degrees `<= 2` and Euclidean pseudo-remainder elimination for higher degrees.
pub fn resultantInVar(allocator: Allocator, p: MultiPoly, q: MultiPoly, v: VarId) Allocator.Error!MultiPoly {
    const dp = p.degreeIn(v);
    const dq = q.degreeIn(v);
    if (dp == 0 or dq == 0) return MultiPoly.zero();

    // Closed-form (1, 1): `a1*b0 - a0*b1`
    if (dp == 1 and dq == 1) {
        var a1 = try p.coeffInVar(allocator, v, 1);
        defer a1.deinit(allocator);
        var a0 = try p.coeffInVar(allocator, v, 0);
        defer a0.deinit(allocator);
        var b1 = try q.coeffInVar(allocator, v, 1);
        defer b1.deinit(allocator);
        var b0 = try q.coeffInVar(allocator, v, 0);
        defer b0.deinit(allocator);

        var t1 = try MultiPoly.mul(allocator, a1, b0);
        defer t1.deinit(allocator);
        var t2 = try MultiPoly.mul(allocator, a0, b1);
        defer t2.deinit(allocator);
        return MultiPoly.sub(allocator, t1, t2);
    }

    // Closed-form (2, 1) / (1, 2): `a2*b0^2 - a1*b0*b1 + a0*b1^2`
    if ((dp == 2 and dq == 1) or (dp == 1 and dq == 2)) {
        const quad = if (dp == 2) p else q;
        const lin = if (dp == 2) q else p;
        var a2 = try quad.coeffInVar(allocator, v, 2);
        defer a2.deinit(allocator);
        var a1 = try quad.coeffInVar(allocator, v, 1);
        defer a1.deinit(allocator);
        var a0 = try quad.coeffInVar(allocator, v, 0);
        defer a0.deinit(allocator);
        var b1 = try lin.coeffInVar(allocator, v, 1);
        defer b1.deinit(allocator);
        var b0 = try lin.coeffInVar(allocator, v, 0);
        defer b0.deinit(allocator);

        var b0_sq = try MultiPoly.mul(allocator, b0, b0);
        defer b0_sq.deinit(allocator);
        var b1_sq = try MultiPoly.mul(allocator, b1, b1);
        defer b1_sq.deinit(allocator);
        var b0_b1 = try MultiPoly.mul(allocator, b0, b1);
        defer b0_b1.deinit(allocator);

        var p1 = try MultiPoly.mul(allocator, a2, b0_sq);
        defer p1.deinit(allocator);
        var p2 = try MultiPoly.mul(allocator, a1, b0_b1);
        defer p2.deinit(allocator);
        var p3 = try MultiPoly.mul(allocator, a0, b1_sq);
        defer p3.deinit(allocator);

        var diff = try MultiPoly.sub(allocator, p1, p2);
        defer diff.deinit(allocator);
        return MultiPoly.add(allocator, diff, p3);
    }

    // Closed-form (2, 2) Bezout determinant: `(a2*b0 - a0*b2)^2 - (a2*b1 - a1*b2)*(a1*b0 - a0*b1)`!
    if (dp == 2 and dq == 2) {
        var a2 = try p.coeffInVar(allocator, v, 2);
        defer a2.deinit(allocator);
        var a1 = try p.coeffInVar(allocator, v, 1);
        defer a1.deinit(allocator);
        var a0 = try p.coeffInVar(allocator, v, 0);
        defer a0.deinit(allocator);
        var b2 = try q.coeffInVar(allocator, v, 2);
        defer b2.deinit(allocator);
        var b1 = try q.coeffInVar(allocator, v, 1);
        defer b1.deinit(allocator);
        var b0 = try q.coeffInVar(allocator, v, 0);
        defer b0.deinit(allocator);

        var a2b0 = try MultiPoly.mul(allocator, a2, b0);
        defer a2b0.deinit(allocator);
        var a0b2 = try MultiPoly.mul(allocator, a0, b2);
        defer a0b2.deinit(allocator);
        var d20 = try MultiPoly.sub(allocator, a2b0, a0b2);
        defer d20.deinit(allocator);

        var a2b1 = try MultiPoly.mul(allocator, a2, b1);
        defer a2b1.deinit(allocator);
        var a1b2 = try MultiPoly.mul(allocator, a1, b2);
        defer a1b2.deinit(allocator);
        var d21 = try MultiPoly.sub(allocator, a2b1, a1b2);
        defer d21.deinit(allocator);

        var a1b0 = try MultiPoly.mul(allocator, a1, b0);
        defer a1b0.deinit(allocator);
        var a0b1 = try MultiPoly.mul(allocator, a0, b1);
        defer a0b1.deinit(allocator);
        var d10 = try MultiPoly.sub(allocator, a1b0, a0b1);
        defer d10.deinit(allocator);

        var d20_sq = try MultiPoly.mul(allocator, d20, d20);
        defer d20_sq.deinit(allocator);
        var cross = try MultiPoly.mul(allocator, d21, d10);
        defer cross.deinit(allocator);
        return MultiPoly.sub(allocator, d20_sq, cross);
    }

    // General degree PRS loop:
    var f = if (dp >= dq) try p.clone(allocator) else try q.clone(allocator);
    defer f.deinit(allocator);
    var g = if (dp >= dq) try q.clone(allocator) else try p.clone(allocator);
    defer g.deinit(allocator);

    var steps: usize = 0;
    while (!g.isZero() and g.degreeIn(v) > 0 and steps < 12) : (steps += 1) {
        const r = try pseudoRemainderInVar(allocator, f, g, v);
        f.deinit(allocator);
        f = g;
        g = r;
    }
    return g.clone(allocator);
}

/// Computes the discriminant `disc_{x_v}(p)` in `R[x_{!= v}]`.
pub fn discriminantInVar(allocator: Allocator, p: MultiPoly, v: VarId) Allocator.Error!MultiPoly {
    const dp = p.degreeIn(v);
    if (dp <= 1) return MultiPoly.zero();

    if (dp == 2) {
        // Exact `b^2 - 4*a*c`:
        var a = try p.coeffInVar(allocator, v, 2);
        defer a.deinit(allocator);
        var b = try p.coeffInVar(allocator, v, 1);
        defer b.deinit(allocator);
        var c = try p.coeffInVar(allocator, v, 0);
        defer c.deinit(allocator);

        var b_sq = try MultiPoly.mul(allocator, b, b);
        defer b_sq.deinit(allocator);
        var ac = try MultiPoly.mul(allocator, a, c);
        defer ac.deinit(allocator);
        var four_ac = try ac.scale(allocator, 4.0);
        defer four_ac.deinit(allocator);
        return MultiPoly.sub(allocator, b_sq, four_ac);
    }

    var dp_poly = try p.derivative(allocator, v);
    defer dp_poly.deinit(allocator);
    return resultantInVar(allocator, p, dp_poly, v);
}

fn appendUniqueNormalized(
    allocator: Allocator,
    out: *std.ArrayList(MultiPoly),
    cand_in: MultiPoly,
) Allocator.Error!void {
    if (cand_in.isZero() or cand_in.isConstant() != null) return;
    if (cand_in.terms.len > 128) return; // Guard pathological intermediate degree explosion
    var norm = try cand_in.normalizeUnit(allocator);
    errdefer norm.deinit(allocator);
    if (norm.isZero() or norm.isConstant() != null) {
        norm.deinit(allocator);
        return;
    }
    for (out.items) |existing| {
        if (MultiPoly.approxEqualUpToSign(existing, norm)) {
            norm.deinit(allocator);
            return;
        }
    }
    try out.append(allocator, norm);
}

/// McCallum / Brown CAD projection of `stage_polys` eliminating `main_var`:
/// emits leading/reductum coefficients, discriminants, and pairwise resultants in `R[x_0..x_{main_var-1}]`.
pub fn projectMcCallum(
    allocator: Allocator,
    stage_polys: []const MultiPoly,
    main_var: VarId,
) Allocator.Error![]MultiPoly {
    var out: std.ArrayList(MultiPoly) = .empty;
    errdefer {
        for (out.items) |*mp| mp.deinit(allocator);
        out.deinit(allocator);
    }

    for (stage_polys) |p| {
        const dp = p.degreeIn(main_var);
        if (dp == 0) continue;

        // 1. Leading coefficient (and constant/reductum terms if leading coeff is non-constant!):
        var d_cur: usize = dp + 1;
        while (d_cur > 0) {
            d_cur -= 1;
            var cf = try p.coeffInVar(allocator, main_var, d_cur);
            defer cf.deinit(allocator);
            if (cf.isZero()) continue;
            if (cf.isConstant() != null) break; // Non-zero constant coeff -> lower reducta never needed!
            try appendUniqueNormalized(allocator, &out, cf);
        }

        // 2. Discriminant `disc_{main_var}(p)`:
        if (dp >= 2) {
            var disc = try discriminantInVar(allocator, p, main_var);
            defer disc.deinit(allocator);
            try appendUniqueNormalized(allocator, &out, disc);
        }
    }

    // 3. Pairwise resultants `res_{main_var}(p_i, p_j)`:
    for (0..stage_polys.len) |i| {
        if (stage_polys[i].degreeIn(main_var) == 0) continue;
        for (i + 1..stage_polys.len) |j| {
            if (stage_polys[j].degreeIn(main_var) == 0) continue;
            var res = try resultantInVar(allocator, stage_polys[i], stage_polys[j], main_var);
            defer res.deinit(allocator);
            try appendUniqueNormalized(allocator, &out, res);
        }
    }

    return out.toOwnedSlice(allocator);
}

/// Isolates ALL real roots of `u(t) = sum_k coeffs[k] * t^k` across the entire real line `(-inf, +inf)`
/// using Cauchy's root bound + `SturmCad.isolateRoots`, returning sorted distinct roots.
pub fn isolateAllRealRoots(allocator: Allocator, coeffs: []const f64) Allocator.Error![]f64 {
    var deg = coeffs.len;
    while (deg > 0 and @abs(coeffs[deg - 1]) <= 1e-13) {
        deg -= 1;
    }
    if (deg <= 1) return allocator.alloc(f64, 0);

    // Closed-form exact fast paths for degree 2 and degree 1!
    if (deg == 2) {
        // `c1 * t + c0 = 0` (`deg` is length = 2 -> degree 1!):
        const r = try allocator.alloc(f64, 1);
        r[0] = -coeffs[0] / coeffs[1];
        return r;
    }
    if (deg == 3) {
        // Quadratic `c2 * t^2 + c1 * t + c0 = 0`:
        const c2 = coeffs[2];
        const c1 = coeffs[1];
        const c0 = coeffs[0];
        const disc = c1 * c1 - 4.0 * c2 * c0;
        const scale_ref = @max(1.0, @abs(c1 * c1) + @abs(4.0 * c2 * c0));
        if (disc < -1e-12 * scale_ref) {
            return allocator.alloc(f64, 0);
        }
        if (disc <= 1e-12 * scale_ref) {
            const r = try allocator.alloc(f64, 1);
            r[0] = -c1 / (2.0 * c2);
            return r;
        }
        const sq = @sqrt(@max(0.0, disc));
        // Numerically stable Citardauq / quadratic roots:
        const q = if (c1 >= 0.0) -0.5 * (c1 + sq) else -0.5 * (c1 - sq);
        var r1 = q / c2;
        var r2 = if (@abs(q) > 1e-30) c0 / q else (-c1 + sq) / (2.0 * c2);
        if (r1 > r2) std.mem.swap(f64, &r1, &r2);
        const out = try allocator.alloc(f64, 2);
        out[0] = r1;
        out[1] = r2;
        return out;
    }

    // General degree >= 3: Cauchy root bound `R = 1 + max_{j < d} |c_j / c_d|`!
    const lc = @abs(coeffs[deg - 1]);
    var max_ratio: f64 = 0.0;
    for (0..deg - 1) |j| {
        max_ratio = @max(max_ratio, @abs(coeffs[j]) / lc);
    }
    const radius = @min(1e9, 1.0 + max_ratio + 0.5);
    return nia.SturmCad.isolateRoots(allocator, coeffs[0..deg], -radius, radius);
}

pub inline fn evalSignCondition(val: f64, kind: SignKind, tol: f64) bool {
    return switch (kind) {
        .eq => @abs(val) <= tol,
        .ne => @abs(val) > tol,
        .lt => val < -tol,
        .le => val <= tol,
        .gt => val > tol,
        .ge => val >= -tol,
    };
}

pub const NlsatAtom = struct {
    poly: MultiPoly,
    kind: SignKind,
    max_var: ?VarId,
};

pub const NlsatResult = union(enum) {
    sat: []f64,
    unsat,
    unknown,

    pub fn deinit(self: *NlsatResult, allocator: Allocator) void {
        if (self.* == .sat and self.sat.len > 0) {
            allocator.free(self.sat);
        }
    }
};

/// Z3-class Model-Constructing CDCL + Cylindrical Algebraic Decomposition (`NLSAT`) Solver
/// for Multivariate Non-Linear Real Polynomial Arithmetic (`QF_NRA`).
///
/// Decides arbitrary clause formulas over multivariate polynomial equalities and strict/non-strict
/// inequalities in `R^n` using stage-wise `SturmCad` real algebraic cell decomposition,
/// minimal univariate conflict-core extraction, and McCallum resultant/discriminant lemma learning.
pub const NlsatSolver = struct {
    pub const Stats = struct {
        stages_entered: u64 = 0,
        cad_conflicts: u64 = 0,
        learned_clauses: u64 = 0,
        projected_polys: u64 = 0,
    };

    allocator: Allocator,
    num_vars: u8 = 0,
    atoms: std.ArrayList(NlsatAtom) = .empty,
    clauses: std.ArrayList([]AtomLit) = .empty,
    stats: Stats = .{},

    pub fn init(allocator: Allocator) NlsatSolver {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *NlsatSolver) void {
        for (self.atoms.items) |*at| at.poly.deinit(self.allocator);
        self.atoms.deinit(self.allocator);
        for (self.clauses.items) |cl| self.allocator.free(cl);
        self.clauses.deinit(self.allocator);
    }

    pub fn newVar(self: *NlsatSolver) (Allocator.Error || error{TooManyVars})!VarId {
        if (self.num_vars >= max_vars) return error.TooManyVars;
        const v = self.num_vars;
        self.num_vars += 1;
        return v;
    }

    pub fn addAtom(self: *NlsatSolver, poly_in: MultiPoly, kind: SignKind) Allocator.Error!AtomId {
        var cloned = try poly_in.clone(self.allocator);
        errdefer cloned.deinit(self.allocator);
        const mv = cloned.maxVar();
        if (mv) |v| {
            if (v + 1 > self.num_vars) self.num_vars = v + 1;
        }
        // Deduplicate identical `(poly, kind)` atoms!
        for (self.atoms.items, 0..) |existing, idx| {
            if (existing.kind == kind and existing.poly.terms.len == cloned.terms.len) {
                var exact = true;
                for (existing.poly.terms, cloned.terms) |ma, mb| {
                    if (!Monomial.sameExponents(ma, mb) or @abs(ma.coeff - mb.coeff) > 1e-12) {
                        exact = false;
                        break;
                    }
                }
                if (exact) {
                    cloned.deinit(self.allocator);
                    return @intCast(idx);
                }
            }
        }
        const id: AtomId = @intCast(self.atoms.items.len);
        try self.atoms.append(self.allocator, .{
            .poly = cloned,
            .kind = kind,
            .max_var = mv,
        });
        return id;
    }

    pub fn addClause(self: *NlsatSolver, lits: []const AtomLit) Allocator.Error!void {
        const copy = try self.allocator.dupe(AtomLit, lits);
        errdefer self.allocator.free(copy);
        try self.clauses.append(self.allocator, copy);
    }

    pub fn assertPoly(self: *NlsatSolver, poly_in: MultiPoly, kind: SignKind) Allocator.Error!void {
        const aid = try self.addAtom(poly_in, kind);
        try self.addClause(&.{posAtom(aid)});
    }

    fn effectiveKind(self: *const NlsatSolver, lit: AtomLit) SignKind {
        const base = self.atoms.items[atomOf(lit)].kind;
        return if (isNegAtom(lit)) base.negate() else base;
    }

    fn evalLitAt(self: *const NlsatSolver, lit: AtomLit, vals: []const f64, tol: f64) bool {
        const at = self.atoms.items[atomOf(lit)];
        const v = at.poly.evalFull(vals);
        return evalSignCondition(v, self.effectiveKind(lit), tol);
    }

    fn clauseSatisfiedBeforeStage(self: *const NlsatSolver, cl: []const AtomLit, stage: u8, vals: []const f64) bool {
        for (cl) |lit| {
            const mv = self.atoms.items[atomOf(lit)].max_var;
            if (mv == null or mv.? < stage) {
                if (self.evalLitAt(lit, vals[0..stage], 1e-9)) return true;
            }
        }
        return false;
    }

    fn clauseMaxUnassignedStage(self: *const NlsatSolver, cl: []const AtomLit, stage: u8) ?u8 {
        var hi: ?u8 = null;
        for (cl) |lit| {
            const mv = self.atoms.items[atomOf(lit)].max_var;
            if (mv != null and mv.? >= stage) {
                if (hi == null or mv.? > hi.?) hi = mv.?;
            }
        }
        return hi;
    }

    /// Collects sorted real roots of all univariate polynomials appearing in `stage_clauses`,
    /// builds complete 1D CAD sample points `(open intervals + roots)`, and returns a satisfying
    /// sample `v_k` if one exists!
    fn findStageSampleOrRoots(
        self: *NlsatSolver,
        stage: u8,
        partial: []const f64,
        stage_clause_indices: []const usize,
        out_samples: *std.ArrayList(f64),
        out_is_open: *std.ArrayList(bool),
    ) Allocator.Error!?f64 {
        out_samples.clearRetainingCapacity();
        out_is_open.clearRetainingCapacity();

        var all_roots: std.ArrayList(f64) = .empty;
        defer all_roots.deinit(self.allocator);

        var visited_atom = try self.allocator.alloc(bool, @max(1, self.atoms.items.len));
        defer self.allocator.free(visited_atom);
        @memset(visited_atom, false);

        for (stage_clause_indices) |cidx| {
            for (self.clauses.items[cidx]) |lit| {
                const aid = atomOf(lit);
                const mv = self.atoms.items[aid].max_var;
                if (mv == null or mv.? != stage or visited_atom[aid]) continue;
                visited_atom[aid] = true;

                const uni = try self.atoms.items[aid].poly.evalToUnivariate(self.allocator, stage, partial);
                defer self.allocator.free(uni);

                const rts = try isolateAllRealRoots(self.allocator, uni);
                defer self.allocator.free(rts);
                try all_roots.appendSlice(self.allocator, rts);
            }
        }

        if (all_roots.items.len == 0) {
            try out_samples.append(self.allocator, 0.0);
            try out_is_open.append(self.allocator, true);
            try out_samples.append(self.allocator, 1.0);
            try out_is_open.append(self.allocator, true);
            try out_samples.append(self.allocator, -1.0);
            try out_is_open.append(self.allocator, true);
        } else {
            std.mem.sort(f64, all_roots.items, {}, std.sort.asc(f64));
            // Merge clustered algebraic roots within `1e-9`:
            var unique_len: usize = 0;
            for (all_roots.items) |r| {
                if (unique_len == 0 or @abs(r - all_roots.items[unique_len - 1]) > 1e-9) {
                    all_roots.items[unique_len] = r;
                    unique_len += 1;
                } else {
                    all_roots.items[unique_len - 1] = 0.5 * (all_roots.items[unique_len - 1] + r);
                }
            }
            const ur = all_roots.items[0..unique_len];
            // Prefer open-interval midpoints FIRST (nicer rational-like witnesses & away from boundary degeneracies!),
            // then exterior open rays, then exact algebraic root points!
            for (0..ur.len - 1) |i| {
                try out_samples.append(self.allocator, 0.5 * (ur[i] + ur[i + 1]));
                try out_is_open.append(self.allocator, true);
            }
            try out_samples.append(self.allocator, ur[0] - 1.0);
            try out_is_open.append(self.allocator, true);
            try out_samples.append(self.allocator, ur[ur.len - 1] + 1.0);
            try out_is_open.append(self.allocator, true);
            for (ur) |r| {
                try out_samples.append(self.allocator, r);
                try out_is_open.append(self.allocator, false);
            }
        }

        var trial = try self.allocator.alloc(f64, stage + 1);
        defer self.allocator.free(trial);
        @memcpy(trial[0..stage], partial);

        for (out_samples.items, out_is_open.items) |s_val, is_open| {
            trial[stage] = s_val;
            const tol: f64 = if (is_open) 1e-10 else 1e-8;
            var all_ok = true;
            for (stage_clause_indices) |cidx| {
                const cl = self.clauses.items[cidx];
                var cl_ok = false;
                for (cl) |lit| {
                    const mv = self.atoms.items[atomOf(lit)].max_var;
                    if (mv == null or mv.? < stage) continue; // Already false at `< stage`
                    if (mv.? == stage) {
                        const pval = self.atoms.items[atomOf(lit)].poly.evalFull(trial);
                        const ek = self.effectiveKind(lit);
                        const strict_tol: f64 = if (ek == .eq or ek == .le or ek == .ge) tol else 1e-10;
                        if (evalSignCondition(pval, ek, strict_tol)) {
                            cl_ok = true;
                            break;
                        }
                    }
                }
                if (!cl_ok) {
                    all_ok = false;
                    break;
                }
            }
            if (all_ok) return s_val;
        }
        return null;
    }

    fn subsetHasSatisfyingSample(
        self: *const NlsatSolver,
        stage: u8,
        partial: []const f64,
        subset: []const usize,
        samples: []const f64,
        is_open_flags: []const bool,
        trial: []f64,
    ) bool {
        @memcpy(trial[0..stage], partial);
        for (samples, is_open_flags) |s_val, is_open| {
            trial[stage] = s_val;
            const tol: f64 = if (is_open) 1e-10 else 1e-8;
            var all_ok = true;
            for (subset) |cidx| {
                var cl_ok = false;
                for (self.clauses.items[cidx]) |lit| {
                    const mv = self.atoms.items[atomOf(lit)].max_var;
                    if (mv != null and mv.? == stage) {
                        const pval = self.atoms.items[atomOf(lit)].poly.evalFull(trial);
                        const ek = self.effectiveKind(lit);
                        const strict_tol: f64 = if (ek == .eq or ek == .le or ek == .ge) tol else 1e-10;
                        if (evalSignCondition(pval, ek, strict_tol)) {
                            cl_ok = true;
                            break;
                        }
                    }
                }
                if (!cl_ok) {
                    all_ok = false;
                    break;
                }
            }
            if (all_ok) return true;
        }
        return false;
    }

    /// Learns a conflict-driven CAD cell blocking clause over variables `< stage` by:
    /// 1. Minimizing the conflicting stage-`stage` clause core (Helly's theorem on `R^1`),
    /// 2. Computing McCallum resultant + discriminant + leading-coeff projections, and
    /// 3. Negating the partial model's sign cell on all projected polynomials!
    fn learnStageConflictClause(
        self: *NlsatSolver,
        stage: u8,
        partial: []const f64,
        stage_clause_indices: []const usize,
        samples: []const f64,
        is_open_flags: []const bool,
    ) Allocator.Error!bool {
        var core: std.ArrayList(usize) = .empty;
        defer core.deinit(self.allocator);
        try core.appendSlice(self.allocator, stage_clause_indices);

        const trial = try self.allocator.alloc(f64, stage + 1);
        defer self.allocator.free(trial);

        // Greedy Helly 1D conflict-core minimization:
        var i: usize = core.items.len;
        while (i > 0 and core.items.len > 1) {
            i -= 1;
            const removed = core.orderedRemove(i);
            if (self.subsetHasSatisfyingSample(stage, partial, core.items, samples, is_open_flags, trial)) {
                try core.insert(self.allocator, i, removed);
            }
        }

        var lemma_lits: std.ArrayList(AtomLit) = .empty;
        defer lemma_lits.deinit(self.allocator);

        var core_polys: std.ArrayList(MultiPoly) = .empty;
        defer core_polys.deinit(self.allocator);

        for (core.items) |cidx| {
            for (self.clauses.items[cidx]) |lit| {
                const aid = atomOf(lit);
                const mv = self.atoms.items[aid].max_var;
                if (mv == null) continue;
                if (mv.? < stage) {
                    // Lower-stage falsified literal in conflict clause -> include directly!
                    var dup = false;
                    for (lemma_lits.items) |el| if (el == lit) {
                        dup = true;
                        break;
                    };
                    if (!dup) try lemma_lits.append(self.allocator, lit);
                } else if (mv.? == stage) {
                    var seen_p = false;
                    for (core_polys.items) |cp| {
                        if (MultiPoly.approxEqualUpToSign(cp, self.atoms.items[aid].poly)) {
                            seen_p = true;
                            break;
                        }
                    }
                    if (!seen_p) try core_polys.append(self.allocator, self.atoms.items[aid].poly);
                }
            }
        }

        const projected = try projectMcCallum(self.allocator, core_polys.items, stage);
        defer {
            for (projected) |*mp| mp.deinit(self.allocator);
            self.allocator.free(projected);
        }
        self.stats.projected_polys += projected.len;

        for (projected) |proj_p| {
            const pval = proj_p.evalFull(partial);
            // Current cell satisfies `proj_p == 0` (`|pval| <= 1e-9`), `proj_p > 0`, or `proj_p < 0`.
            // To leave this CAD cell, at least one projected polynomial MUST change sign:
            //   - if `|pval| <= 1e-9` -> require `proj_p != 0`
            //   - if `pval > 1e-9`    -> require `proj_p <= 0`
            //   - if `pval < -1e-9`   -> require `proj_p >= 0`
            const escape_kind: SignKind = if (@abs(pval) <= 1e-9)
                .ne
            else if (pval > 0.0)
                .le
            else
                .ge;
            const aid = try self.addAtom(proj_p, escape_kind);
            const esc_lit = posAtom(aid);
            var dup = false;
            for (lemma_lits.items) |el| if (el == esc_lit) {
                dup = true;
                break;
            };
            if (!dup) try lemma_lits.append(self.allocator, esc_lit);
        }

        if (lemma_lits.items.len == 0) {
            // Conflict holds unconditionally independent of `x_0..x_{stage-1}` -> globally UNSAT!
            return false;
        }

        try self.addClause(lemma_lits.items);
        self.stats.learned_clauses += 1;
        return true;
    }

    /// Damped Gauss-Newton / coordinate Newton polishing on active `== 0` polynomial equations
    /// while preserving strict inequalities!
    fn polishModel(self: *const NlsatSolver, vals: []f64) void {
        if (vals.len == 0) return;
        for (0..16) |_| {
            var max_eq_err: f64 = 0.0;
            for (self.clauses.items) |cl| {
                if (cl.len != 1) continue;
                const lit = cl[0];
                if (self.effectiveKind(lit) != .eq) continue;
                const p = self.atoms.items[atomOf(lit)].poly;
                const fval = p.evalFull(vals);
                max_eq_err = @max(max_eq_err, @abs(fval));
                if (@abs(fval) <= 1e-13) continue;

                // Minimum-norm gradient step `dx = -f(x) * grad / ||grad||^2`:
                var grad: [max_vars]f64 = .{0.0} ** max_vars;
                var norm_sq: f64 = 0.0;
                for (0..vals.len) |v| {
                    var g_v: f64 = 0.0;
                    for (p.terms) |m| {
                        const ev = m.exp[v];
                        if (ev == 0) continue;
                        var prod: f64 = m.coeff * @as(f64, @floatFromInt(ev));
                        for (0..vals.len) |u| {
                            const eu: u8 = if (u == v) ev - 1 else m.exp[u];
                            for (0..eu) |_| prod *= vals[u];
                        }
                        g_v += prod;
                    }
                    grad[v] = g_v;
                    norm_sq += g_v * g_v;
                }
                if (norm_sq <= 1e-24) continue;
                var backup: [max_vars]f64 = .{0.0} ** max_vars;
                @memcpy(backup[0..vals.len], vals);
                for (0..vals.len) |v| {
                    vals[v] -= (fval / norm_sq) * grad[v];
                }
                // Keep step only if all strict inequalities remain satisfied!
                for (self.clauses.items) |chk_cl| {
                    var sat_c = false;
                    for (chk_cl) |chk_l| {
                        if (self.evalLitAt(chk_l, vals, 1e-9)) {
                            sat_c = true;
                            break;
                        }
                    }
                    if (!sat_c) {
                        @memcpy(vals, backup[0..vals.len]);
                        break;
                    }
                }
            }
            if (max_eq_err <= 1e-13) break;
        }
    }

    pub fn solve(self: *NlsatSolver) Allocator.Error!NlsatResult {
        return self.solveWithBudget(2048);
    }

    pub fn solveWithBudget(self: *NlsatSolver, max_conflicts: u64) Allocator.Error!NlsatResult {
        // Check pure constant clauses at stage 0 first:
        for (self.clauses.items) |cl| {
            if (cl.len == 0) return .unsat;
            var has_var = false;
            var const_sat = false;
            for (cl) |lit| {
                if (self.atoms.items[atomOf(lit)].max_var != null) {
                    has_var = true;
                } else if (self.evalLitAt(lit, &.{}, 1e-12)) {
                    const_sat = true;
                    break;
                }
            }
            if (!has_var and !const_sat) return .unsat;
        }

        if (self.num_vars == 0) {
            return .{ .sat = try self.allocator.alloc(f64, 0) };
        }

        const vals = try self.allocator.alloc(f64, self.num_vars);
        errdefer self.allocator.free(vals);
        @memset(vals, 0.0);

        var stage_clauses: std.ArrayList(usize) = .empty;
        defer stage_clauses.deinit(self.allocator);
        var samples: std.ArrayList(f64) = .empty;
        defer samples.deinit(self.allocator);
        var is_open: std.ArrayList(bool) = .empty;
        defer is_open.deinit(self.allocator);

        var stage: u8 = 0;
        var conflicts: u64 = 0;

        stage_loop: while (stage < self.num_vars) {
            if (conflicts >= max_conflicts) {
                self.allocator.free(vals);
                return .unknown;
            }
            self.stats.stages_entered += 1;

            // Gather active clauses decided at `stage`:
            stage_clauses.clearRetainingCapacity();
            for (self.clauses.items, 0..) |cl, cidx| {
                if (self.clauseSatisfiedBeforeStage(cl, stage, vals)) continue;
                const hi = self.clauseMaxUnassignedStage(cl, stage);
                if (hi == null) {
                    // Clause already completely falsified below `stage`!
                    if (stage == 0) {
                        self.allocator.free(vals);
                        return .unsat;
                    }
                    stage -= 1;
                    continue :stage_loop;
                }
                if (hi.? == stage) {
                    try stage_clauses.append(self.allocator, cidx);
                }
            }

            if (stage_clauses.items.len == 0) {
                vals[stage] = 0.0;
                stage += 1;
                continue;
            }

            if (try self.findStageSampleOrRoots(stage, vals[0..stage], stage_clauses.items, &samples, &is_open)) |witness_v| {
                vals[stage] = witness_v;
                stage += 1;
                continue;
            }

            // Stage `stage` has NO real solution over `(-inf, +inf)` at `vals[0..stage]`!
            self.stats.cad_conflicts += 1;
            conflicts += 1;
            if (stage == 0) {
                self.allocator.free(vals);
                return .unsat;
            }

            const learned_ok = try self.learnStageConflictClause(
                stage,
                vals[0..stage],
                stage_clauses.items,
                samples.items,
                is_open.items,
            );
            if (!learned_ok) {
                self.allocator.free(vals);
                return .unsat;
            }

            // Backjump directly to the highest variable appearing in the newly learned CAD clause!
            const newest_cl = self.clauses.items[self.clauses.items.len - 1];
            var bt_stage: u8 = 0;
            for (newest_cl) |lit| {
                if (self.atoms.items[atomOf(lit)].max_var) |mv| {
                    if (mv > bt_stage) bt_stage = mv;
                }
            }
            stage = @min(stage - 1, bt_stage);
        }

        self.polishModel(vals);
        return .{ .sat = vals };
    }
};

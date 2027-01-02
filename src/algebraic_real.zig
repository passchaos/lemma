//! Certified Exact Univariate Algebraic Real Root Isolation, Exact Sturm Decision Procedure
//! & Decoupled Exact Multivariate Polynomial Evaluation (`v1.8.0`).
//!
//! Built on `rational_simplex.{BigInt, BigRat}` with ZERO floating-point rounding in root isolation,
//! multiplicity deflation (`squareFree`), exact sign evaluation (`signOfPoly`), and exact Tarski-Sturm
//! univariate satisfiability over the reals (`solveUnivariateSystem`).

const std = @import("std");
const Allocator = std.mem.Allocator;
const rs = @import("rational_simplex.zig");
const BigInt = rs.BigInt;
const BigRat = rs.BigRat;
const transcendental = @import("transcendental.zig");

/// Exact closed rational interval `[lo, hi]` with `lo <= hi`.
pub const RatInterval = struct {
    lo: BigRat,
    hi: BigRat,

    pub fn deinit(self: *RatInterval) void {
        self.lo.deinit();
        self.hi.deinit();
        self.* = .{ .lo = BigRat.zero, .hi = BigRat.zero };
    }

    pub fn exact(allocator: Allocator, q: *const BigRat) Allocator.Error!RatInterval {
        var l = try q.clone(allocator);
        errdefer l.deinit();
        const h = try q.clone(allocator);
        return .{ .lo = l, .hi = h };
    }

    pub fn clone(self: *const RatInterval, allocator: Allocator) Allocator.Error!RatInterval {
        var l = try self.lo.clone(allocator);
        errdefer l.deinit();
        const h = try self.hi.clone(allocator);
        return .{ .lo = l, .hi = h };
    }

    pub fn add(allocator: Allocator, a: *const RatInterval, b: *const RatInterval) Allocator.Error!RatInterval {
        var l = try BigRat.add(allocator, &a.lo, &b.lo);
        errdefer l.deinit();
        const h = try BigRat.add(allocator, &a.hi, &b.hi);
        return .{ .lo = l, .hi = h };
    }

    pub fn scale(allocator: Allocator, a: *const RatInterval, s: *const BigRat) Allocator.Error!RatInterval {
        if (s.isZero()) return .{ .lo = BigRat.zero, .hi = BigRat.zero };
        var p1 = try BigRat.mul(allocator, &a.lo, s);
        errdefer p1.deinit();
        var p2 = try BigRat.mul(allocator, &a.hi, s);
        errdefer p2.deinit();
        if (s.isPos()) {
            return .{ .lo = p1, .hi = p2 };
        }
        return .{ .lo = p2, .hi = p1 };
    }

    pub fn mul(allocator: Allocator, a: *const RatInterval, b: *const RatInterval) Allocator.Error!RatInterval {
        var corners: [4]BigRat = .{ BigRat.zero, BigRat.zero, BigRat.zero, BigRat.zero };
        defer for (&corners) |*c| c.deinit();
        corners[0] = try BigRat.mul(allocator, &a.lo, &b.lo);
        corners[1] = try BigRat.mul(allocator, &a.lo, &b.hi);
        corners[2] = try BigRat.mul(allocator, &a.hi, &b.lo);
        corners[3] = try BigRat.mul(allocator, &a.hi, &b.hi);

        var min_idx: usize = 0;
        var max_idx: usize = 0;
        for (1..4) |i| {
            if ((try BigRat.order(allocator, &corners[i], &corners[min_idx])) == .lt) min_idx = i;
            if ((try BigRat.order(allocator, &corners[i], &corners[max_idx])) == .gt) max_idx = i;
        }
        var l = try corners[min_idx].clone(allocator);
        errdefer l.deinit();
        const h = try corners[max_idx].clone(allocator);
        return .{ .lo = l, .hi = h };
    }

    pub fn powU32(allocator: Allocator, a: *const RatInterval, exp: u32) Allocator.Error!RatInterval {
        if (exp == 0) return .{ .lo = BigRat.one, .hi = BigRat.one };
        if (exp == 1) return a.clone(allocator);
        // For even powers spanning 0, `[0, max(lo^e, hi^e)]` is strictly tighter than repeated `mul`!
        if (exp % 2 == 0 and !a.lo.isPos() and !a.hi.isNeg()) {
            var p_lo = try powRatU32(allocator, &a.lo, exp);
            defer p_lo.deinit();
            var p_hi = try powRatU32(allocator, &a.hi, exp);
            defer p_hi.deinit();
            const h = if ((try BigRat.order(allocator, &p_lo, &p_hi)) == .gt)
                try p_lo.clone(allocator)
            else
                try p_hi.clone(allocator);
            return .{ .lo = BigRat.zero, .hi = h };
        }
        var acc = try a.clone(allocator);
        errdefer acc.deinit();
        var base = try a.clone(allocator);
        defer base.deinit();
        var e = exp - 1;
        while (e > 0) : (e >>= 1) {
            if ((e & 1) != 0) {
                const next = try mul(allocator, &acc, &base);
                acc.deinit();
                acc = next;
            }
            if (e > 1) {
                const sq = try mul(allocator, &base, &base);
                base.deinit();
                base = sq;
            }
        }
        return acc;
    }

    pub fn toRealInterval(self: *const RatInterval, allocator: Allocator) Allocator.Error!transcendental.RealInterval {
        const lo_iv = try self.lo.toRealInterval(allocator);
        const hi_iv = try self.hi.toRealInterval(allocator);
        return transcendental.RealInterval.init(lo_iv.lo, hi_iv.hi);
    }
};

fn powRatU32(allocator: Allocator, base: *const BigRat, exp: u32) Allocator.Error!BigRat {
    if (exp == 0) return BigRat.one;
    if (exp == 1) return base.clone(allocator);
    if (base.isZero()) return BigRat.zero;
    var n = try BigInt.powU32(allocator, &base.num, exp);
    errdefer n.deinit();
    const d = try BigInt.powU32(allocator, &base.den, exp);
    return .{ .num = n, .den = d };
}

/// Exact univariate polynomial in `Q[x]`, stored densely as `coeffs[0] + coeffs[1]*x + ... + coeffs[d]*x^d`.
/// Invariant: trailing zero coefficients are always trimmed (`coeffs.len == 0` iff zero polynomial).
pub const RatPoly = struct {
    coeffs: []BigRat = &.{},

    pub const zero: RatPoly = .{ .coeffs = &.{} };

    pub fn deinit(self: *RatPoly, allocator: Allocator) void {
        for (self.coeffs) |*c| c.deinit();
        if (self.coeffs.len > 0) allocator.free(self.coeffs);
        self.coeffs = &.{};
    }

    pub fn clone(self: *const RatPoly, allocator: Allocator) Allocator.Error!RatPoly {
        if (self.coeffs.len == 0) return zero;
        const out = try allocator.alloc(BigRat, self.coeffs.len);
        var built: usize = 0;
        errdefer {
            for (out[0..built]) |*c| c.deinit();
            allocator.free(out);
        }
        for (self.coeffs, 0..) |*c, i| {
            out[i] = try c.clone(allocator);
            built = i + 1;
        }
        return .{ .coeffs = out };
    }

    pub fn fromOwnedTrimmed(allocator: Allocator, raw: []BigRat) Allocator.Error!RatPoly {
        var len = raw.len;
        while (len > 0 and raw[len - 1].isZero()) {
            len -= 1;
        }
        if (len == 0) {
            for (raw) |*c| c.deinit();
            if (raw.len > 0) allocator.free(raw);
            return zero;
        }
        if (len == raw.len) return .{ .coeffs = raw };
        const trimmed = allocator.alloc(BigRat, len) catch |err| {
            for (raw) |*c| c.deinit();
            allocator.free(raw);
            return err;
        };
        for (0..len) |i| trimmed[i] = raw[i];
        for (len..raw.len) |i| raw[i].deinit();
        allocator.free(raw);
        return .{ .coeffs = trimmed };
    }

    pub fn fromRat(allocator: Allocator, c: *const BigRat) Allocator.Error!RatPoly {
        if (c.isZero()) return zero;
        const arr = try allocator.alloc(BigRat, 1);
        errdefer allocator.free(arr);
        arr[0] = try c.clone(allocator);
        return .{ .coeffs = arr };
    }

    pub fn fromVar(allocator: Allocator) Allocator.Error!RatPoly {
        const arr = try allocator.alloc(BigRat, 2);
        arr[0] = BigRat.zero;
        arr[1] = BigRat.one;
        return .{ .coeffs = arr };
    }

    pub fn fromSmallInts(allocator: Allocator, ints: []const i128) Allocator.Error!RatPoly {
        var len = ints.len;
        while (len > 0 and ints[len - 1] == 0) len -= 1;
        if (len == 0) return zero;
        const arr = try allocator.alloc(BigRat, len);
        var built: usize = 0;
        errdefer {
            for (arr[0..built]) |*c| c.deinit();
            allocator.free(arr);
        }
        for (0..len) |i| {
            arr[i] = try BigRat.fromInt(allocator, ints[i]);
            built = i + 1;
        }
        return .{ .coeffs = arr };
    }

    pub inline fn isZero(self: *const RatPoly) bool {
        return self.coeffs.len == 0;
    }

    pub inline fn isConst(self: *const RatPoly) bool {
        return self.coeffs.len <= 1;
    }

    pub inline fn degree(self: *const RatPoly) usize {
        return if (self.coeffs.len == 0) 0 else self.coeffs.len - 1;
    }

    pub inline fn leadingCoeff(self: *const RatPoly) *const BigRat {
        return &self.coeffs[self.coeffs.len - 1];
    }

    pub fn neg(self: *const RatPoly, allocator: Allocator) Allocator.Error!RatPoly {
        if (self.isZero()) return zero;
        const out = try allocator.alloc(BigRat, self.coeffs.len);
        var built: usize = 0;
        errdefer {
            for (out[0..built]) |*c| c.deinit();
            allocator.free(out);
        }
        for (self.coeffs, 0..) |*c, i| {
            out[i] = try c.neg(allocator);
            built = i + 1;
        }
        return .{ .coeffs = out };
    }

    pub fn scale(self: *const RatPoly, allocator: Allocator, s: *const BigRat) Allocator.Error!RatPoly {
        if (self.isZero() or s.isZero()) return zero;
        const out = try allocator.alloc(BigRat, self.coeffs.len);
        var built: usize = 0;
        errdefer {
            for (out[0..built]) |*c| c.deinit();
            allocator.free(out);
        }
        for (self.coeffs, 0..) |*c, i| {
            out[i] = try BigRat.mul(allocator, c, s);
            built = i + 1;
        }
        return .{ .coeffs = out };
    }

    pub fn monic(self: *const RatPoly, allocator: Allocator) Allocator.Error!RatPoly {
        if (self.isZero()) return zero;
        if (self.leadingCoeff().isOne()) return self.clone(allocator);
        var inv_lc = try self.leadingCoeff().inv(allocator);
        defer inv_lc.deinit();
        return self.scale(allocator, &inv_lc);
    }

    /// Scales by `1 / |leadingCoeff|` (strictly positive!) preserving signs at every `x in R`.
    pub fn signPreservingNormalize(self: *const RatPoly, allocator: Allocator) Allocator.Error!RatPoly {
        if (self.isZero()) return zero;
        var abs_lc = try self.leadingCoeff().abs(allocator);
        defer abs_lc.deinit();
        if (abs_lc.isOne()) return self.clone(allocator);
        var inv_abs = try abs_lc.inv(allocator);
        defer inv_abs.deinit();
        return self.scale(allocator, &inv_abs);
    }

    pub fn add(allocator: Allocator, a: *const RatPoly, b: *const RatPoly) Allocator.Error!RatPoly {
        const len = @max(a.coeffs.len, b.coeffs.len);
        if (len == 0) return zero;
        const raw = try allocator.alloc(BigRat, len);
        var built: usize = 0;
        var owned = true;
        errdefer if (owned) {
            for (raw[0..built]) |*c| c.deinit();
            allocator.free(raw);
        };
        for (0..len) |i| {
            if (i < a.coeffs.len and i < b.coeffs.len) {
                raw[i] = try BigRat.add(allocator, &a.coeffs[i], &b.coeffs[i]);
            } else if (i < a.coeffs.len) {
                raw[i] = try a.coeffs[i].clone(allocator);
            } else {
                raw[i] = try b.coeffs[i].clone(allocator);
            }
            built = i + 1;
        }
        owned = false;
        return fromOwnedTrimmed(allocator, raw);
    }

    pub fn sub(allocator: Allocator, a: *const RatPoly, b: *const RatPoly) Allocator.Error!RatPoly {
        var nb = try b.neg(allocator);
        defer nb.deinit(allocator);
        return add(allocator, a, &nb);
    }

    pub fn mul(allocator: Allocator, a: *const RatPoly, b: *const RatPoly) Allocator.Error!RatPoly {
        if (a.isZero() or b.isZero()) return zero;
        const len = a.coeffs.len + b.coeffs.len - 1;
        const raw = try allocator.alloc(BigRat, len);
        for (raw) |*c| c.* = BigRat.zero;
        var owned = true;
        errdefer if (owned) {
            for (raw) |*c| c.deinit();
            allocator.free(raw);
        };
        for (a.coeffs, 0..) |*ca, i| {
            if (ca.isZero()) continue;
            for (b.coeffs, 0..) |*cb, j| {
                if (cb.isZero()) continue;
                var prod = try BigRat.mul(allocator, ca, cb);
                defer prod.deinit();
                const next = try BigRat.add(allocator, &raw[i + j], &prod);
                raw[i + j].deinit();
                raw[i + j] = next;
            }
        }
        owned = false;
        return fromOwnedTrimmed(allocator, raw);
    }

    pub fn derivative(self: *const RatPoly, allocator: Allocator) Allocator.Error!RatPoly {
        if (self.coeffs.len <= 1) return zero;
        const out = try allocator.alloc(BigRat, self.coeffs.len - 1);
        var built: usize = 0;
        var owned = true;
        errdefer if (owned) {
            for (out[0..built]) |*c| c.deinit();
            allocator.free(out);
        };
        for (1..self.coeffs.len) |i| {
            var k = try BigRat.fromInt(allocator, @intCast(i));
            defer k.deinit();
            out[i - 1] = try BigRat.mul(allocator, &self.coeffs[i], &k);
            built = i;
        }
        owned = false;
        return fromOwnedTrimmed(allocator, out);
    }

    pub fn divRem(allocator: Allocator, a: *const RatPoly, b: *const RatPoly) Allocator.Error!struct { q: RatPoly, r: RatPoly } {
        std.debug.assert(!b.isZero());
        if (a.isZero() or a.coeffs.len < b.coeffs.len) {
            return .{ .q = zero, .r = try a.clone(allocator) };
        }
        const deg_a = a.degree();
        const deg_b = b.degree();
        const q_len = deg_a - deg_b + 1;
        const q_raw = try allocator.alloc(BigRat, q_len);
        for (q_raw) |*c| c.* = BigRat.zero;
        var q_owned = true;
        errdefer if (q_owned) {
            for (q_raw) |*c| c.deinit();
            allocator.free(q_raw);
        };

        const r_raw = try allocator.alloc(BigRat, a.coeffs.len);
        var r_built: usize = 0;
        var r_owned = true;
        errdefer if (r_owned) {
            for (r_raw[0..r_built]) |*c| c.deinit();
            allocator.free(r_raw);
        };
        for (a.coeffs, 0..) |*c, i| {
            r_raw[i] = try c.clone(allocator);
            r_built = i + 1;
        }

        const lb = b.leadingCoeff();
        var k: usize = q_len;
        while (k > 0) {
            k -= 1;
            const hi_idx = k + deg_b;
            if (r_raw[hi_idx].isZero()) continue;
            var factor = try BigRat.div(allocator, &r_raw[hi_idx], lb);
            defer factor.deinit();
            q_raw[k].deinit();
            q_raw[k] = try factor.clone(allocator);
            for (0..b.coeffs.len) |j| {
                var sub_t = try BigRat.mul(allocator, &factor, &b.coeffs[j]);
                defer sub_t.deinit();
                const next = try BigRat.sub(allocator, &r_raw[k + j], &sub_t);
                r_raw[k + j].deinit();
                r_raw[k + j] = next;
            }
        }

        q_owned = false;
        var qp = try fromOwnedTrimmed(allocator, q_raw);
        errdefer qp.deinit(allocator);
        r_owned = false;
        const rp = try fromOwnedTrimmed(allocator, r_raw);
        return .{ .q = qp, .r = rp };
    }

    /// Monic Euclidean GCD of `a` and `b` in `Q[x]`.
    pub fn gcd(allocator: Allocator, a: *const RatPoly, b: *const RatPoly) Allocator.Error!RatPoly {
        if (a.isZero()) return b.monic(allocator);
        if (b.isZero()) return a.monic(allocator);
        var u = try a.monic(allocator);
        errdefer u.deinit(allocator);
        var v = try b.monic(allocator);
        defer v.deinit(allocator);
        while (!v.isZero()) {
            var qr = try divRem(allocator, &u, &v);
            qr.q.deinit(allocator);
            const r_monic = blk: {
                errdefer qr.r.deinit(allocator);
                break :blk try qr.r.monic(allocator);
            };
            qr.r.deinit(allocator);
            u.deinit(allocator);
            u = v;
            v = r_monic;
        }
        return u;
    }

    /// Monic square-free part `p / gcd(p, p')` — has the EXACT same real roots as `p`, all with multiplicity 1!
    pub fn squareFree(self: *const RatPoly, allocator: Allocator) Allocator.Error!RatPoly {
        if (self.isZero()) return zero;
        if (self.isConst()) return .{ .coeffs = blk: {
            const arr = try allocator.alloc(BigRat, 1);
            arr[0] = BigRat.one;
            break :blk arr;
        } };
        var dp = try self.derivative(allocator);
        defer dp.deinit(allocator);
        var g = try gcd(allocator, self, &dp);
        defer g.deinit(allocator);
        var qr = try divRem(allocator, self, &g);
        qr.r.deinit(allocator);
        defer qr.q.deinit(allocator);
        return qr.q.monic(allocator);
    }

    /// Exact Horner evaluation `p(x)` over `BigRat`.
    pub fn eval(self: *const RatPoly, allocator: Allocator, x: *const BigRat) Allocator.Error!BigRat {
        if (self.isZero()) return BigRat.zero;
        var acc = try self.coeffs[self.coeffs.len - 1].clone(allocator);
        errdefer acc.deinit();
        var i: usize = self.coeffs.len - 1;
        while (i > 0) {
            i -= 1;
            var prod = try BigRat.mul(allocator, &acc, x);
            defer prod.deinit();
            const next = try BigRat.add(allocator, &prod, &self.coeffs[i]);
            acc.deinit();
            acc = next;
        }
        return acc;
    }

    /// Exact `RatInterval` evaluation `p([lo, hi])` using Horner form.
    pub fn evalInterval(self: *const RatPoly, allocator: Allocator, lo: *const BigRat, hi: *const BigRat) Allocator.Error!RatInterval {
        if (self.isZero()) return .{ .lo = BigRat.zero, .hi = BigRat.zero };
        var x_iv = RatInterval{
            .lo = try lo.clone(allocator),
            .hi = BigRat.zero,
        };
        defer x_iv.deinit();
        x_iv.hi = try hi.clone(allocator);

        var acc = try RatInterval.exact(allocator, &self.coeffs[self.coeffs.len - 1]);
        errdefer acc.deinit();
        var i: usize = self.coeffs.len - 1;
        while (i > 0) {
            i -= 1;
            var prod = try RatInterval.mul(allocator, &acc, &x_iv);
            defer prod.deinit();
            var c_iv = try RatInterval.exact(allocator, &self.coeffs[i]);
            defer c_iv.deinit();
            const next = try RatInterval.add(allocator, &prod, &c_iv);
            acc.deinit();
            acc = next;
        }
        return acc;
    }

    /// Cauchy strict upper bound `B = 1 + max_{i < d} |a_i / a_d|`: EVERY root `alpha` satisfies `|alpha| < B`!
    pub fn cauchyBound(self: *const RatPoly, allocator: Allocator) Allocator.Error!BigRat {
        if (self.coeffs.len <= 1) return BigRat.one;
        var abs_lc = try self.leadingCoeff().abs(allocator);
        defer abs_lc.deinit();
        var max_ratio = BigRat.zero;
        defer max_ratio.deinit();
        for (0..self.coeffs.len - 1) |i| {
            if (self.coeffs[i].isZero()) continue;
            var ai = try self.coeffs[i].abs(allocator);
            defer ai.deinit();
            var ratio = try BigRat.div(allocator, &ai, &abs_lc);
            if ((try BigRat.order(allocator, &ratio, &max_ratio)) == .gt) {
                max_ratio.deinit();
                max_ratio = ratio;
            } else {
                ratio.deinit();
            }
        }
        return BigRat.add(allocator, &BigRat.one, &max_ratio);
    }
};

/// Exact Sturm sequence for a square-free polynomial `p` of degree `>= 1`.
pub const SturmChain = struct {
    polys: []RatPoly,

    pub fn init(allocator: Allocator, sf_poly: *const RatPoly) Allocator.Error!SturmChain {
        std.debug.assert(sf_poly.degree() >= 1);
        var list: std.ArrayList(RatPoly) = .empty;
        errdefer {
            for (list.items) |*p| p.deinit(allocator);
            list.deinit(allocator);
        }
        {
            var p0 = try sf_poly.signPreservingNormalize(allocator);
            errdefer p0.deinit(allocator);
            try list.append(allocator, p0);
        }
        {
            var d0 = try list.items[0].derivative(allocator);
            defer d0.deinit(allocator);
            var p1 = try d0.signPreservingNormalize(allocator);
            errdefer p1.deinit(allocator);
            try list.append(allocator, p1);
        }
        while (list.items[list.items.len - 1].degree() > 0) {
            const n = list.items.len;
            var qr = try RatPoly.divRem(allocator, &list.items[n - 2], &list.items[n - 1]);
            qr.q.deinit(allocator);
            defer qr.r.deinit(allocator);
            if (qr.r.isZero()) break;
            var neg_r = try qr.r.neg(allocator);
            defer neg_r.deinit(allocator);
            var next_p = try neg_r.signPreservingNormalize(allocator);
            errdefer next_p.deinit(allocator);
            try list.append(allocator, next_p);
        }
        return .{ .polys = try list.toOwnedSlice(allocator) };
    }

    pub fn deinit(self: *SturmChain, allocator: Allocator) void {
        for (self.polys) |*p| p.deinit(allocator);
        if (self.polys.len > 0) allocator.free(self.polys);
        self.polys = &.{};
    }

    pub fn variationsAt(self: *const SturmChain, allocator: Allocator, x: *const BigRat) Allocator.Error!usize {
        var variations: usize = 0;
        var prev_sign: i2 = 0;
        for (self.polys) |*p| {
            var val = try p.eval(allocator, x);
            const s = val.sign();
            val.deinit();
            if (s != 0) {
                if (prev_sign != 0 and prev_sign != s) variations += 1;
                prev_sign = s;
            }
        }
        return variations;
    }

    /// Exact count of distinct real roots of `p` in `(lo, hi]` assuming `p(lo) != 0` and `p(hi) != 0`!
    pub fn countRootsInInterval(self: *const SturmChain, allocator: Allocator, lo: *const BigRat, hi: *const BigRat) Allocator.Error!usize {
        const v_lo = try self.variationsAt(allocator, lo);
        const v_hi = try self.variationsAt(allocator, hi);
        std.debug.assert(v_lo >= v_hi);
        return v_lo - v_hi;
    }
};

/// Exact certified representation of a real algebraic number `alpha`:
/// - `poly`: monic square-free defining polynomial (`poly(alpha) == 0`).
/// - Either exact rational (`lo == hi`, `poly(lo) == 0`), or strict isolating open interval `(lo, hi)`
///   where `poly(lo) * poly(hi) < 0` and `alpha` is the UNIQUE root of `poly` in `(lo, hi)`.
pub const AlgebraicReal = struct {
    poly: RatPoly,
    lo: BigRat,
    hi: BigRat,

    pub fn deinit(self: *AlgebraicReal, allocator: Allocator) void {
        self.poly.deinit(allocator);
        self.lo.deinit();
        self.hi.deinit();
        self.* = .{ .poly = RatPoly.zero, .lo = BigRat.zero, .hi = BigRat.zero };
    }

    pub fn clone(self: *const AlgebraicReal, allocator: Allocator) Allocator.Error!AlgebraicReal {
        var p = try self.poly.clone(allocator);
        errdefer p.deinit(allocator);
        var l = try self.lo.clone(allocator);
        errdefer l.deinit();
        const h = try self.hi.clone(allocator);
        return .{ .poly = p, .lo = l, .hi = h };
    }

    pub fn fromRat(allocator: Allocator, q: *const BigRat) Allocator.Error!AlgebraicReal {
        const arr = try allocator.alloc(BigRat, 2);
        var built: usize = 0;
        var arr_owned = true;
        errdefer if (arr_owned) {
            for (arr[0..built]) |*c| c.deinit();
            allocator.free(arr);
        };
        arr[0] = try q.neg(allocator);
        built = 1;
        arr[1] = BigRat.one;
        built = 2;
        arr_owned = false;
        var p = RatPoly{ .coeffs = arr };
        errdefer p.deinit(allocator);
        var l = try q.clone(allocator);
        errdefer l.deinit();
        const h = try q.clone(allocator);
        return .{ .poly = p, .lo = l, .hi = h };
    }

    pub fn isRational(self: *const AlgebraicReal) bool {
        return BigRat.eql(&self.lo, &self.hi);
    }

    /// Refines the isolating interval `(lo, hi)` by 1 exact rational bisection step
    /// (snapping immediately to an exact integer root when one lies uniquely inside `(lo, hi)`!).
    pub fn refineOnce(self: *AlgebraicReal, allocator: Allocator) Allocator.Error!void {
        if (self.isRational()) return;
        // Fast integer snap when `(lo, hi)` straddles a unique integer `k`:
        var fl_lo = try self.lo.floor(allocator);
        defer fl_lo.deinit();
        var cand_int = try BigInt.add(allocator, &fl_lo, &BigInt.one);
        defer cand_int.deinit();
        var cand_rat = BigRat{ .num = try cand_int.clone(allocator), .den = BigInt.one };
        var cand_owned = true;
        errdefer if (cand_owned) cand_rat.deinit();
        if ((try BigRat.order(allocator, &cand_rat, &self.hi)) == .lt) {
            var next_int = try BigRat.add(allocator, &cand_rat, &BigRat.one);
            const unique_int = (try BigRat.order(allocator, &next_int, &self.hi)) != .lt;
            next_int.deinit();
            if (unique_int) {
                var val_c = try self.poly.eval(allocator, &cand_rat);
                const is_z = val_c.isZero();
                val_c.deinit();
                if (is_z) {
                    const hi_copy = try cand_rat.clone(allocator);
                    self.lo.deinit();
                    self.hi.deinit();
                    self.lo = cand_rat;
                    cand_owned = false;
                    self.hi = hi_copy;
                    return;
                }
            }
        }
        cand_rat.deinit();
        cand_owned = false;

        var sum = try BigRat.add(allocator, &self.lo, &self.hi);
        defer sum.deinit();
        const two = BigRat.fromSmallInt(2);
        var mid = try BigRat.div(allocator, &sum, &two);
        var mid_owned = true;
        errdefer if (mid_owned) mid.deinit();

        var val_mid = try self.poly.eval(allocator, &mid);
        const s_mid = val_mid.sign();
        val_mid.deinit();
        if (s_mid == 0) {
            const hi_copy = try mid.clone(allocator);
            self.lo.deinit();
            self.hi.deinit();
            self.lo = mid;
            mid_owned = false;
            self.hi = hi_copy;
            return;
        }
        var val_lo = try self.poly.eval(allocator, &self.lo);
        const s_lo = val_lo.sign();
        val_lo.deinit();
        if (s_lo * s_mid < 0) {
            self.hi.deinit();
            self.hi = mid;
            mid_owned = false;
        } else {
            self.lo.deinit();
            self.lo = mid;
            mid_owned = false;
        }
    }

    pub fn refineToWidth(self: *AlgebraicReal, allocator: Allocator, max_width: *const BigRat) Allocator.Error!void {
        while (!self.isRational()) {
            var width = try BigRat.sub(allocator, &self.hi, &self.lo);
            const ord = try BigRat.order(allocator, &width, max_width);
            width.deinit();
            if (ord != .gt) break;
            try self.refineOnce(allocator);
        }
    }

    /// Exact sign (`-1`, `0`, `+1`) of ANY polynomial `q in Q[x]` evaluated at `self`!
    pub fn signOfPoly(self: *AlgebraicReal, allocator: Allocator, q: *const RatPoly) Allocator.Error!i2 {
        if (q.isZero()) return 0;
        if (q.isConst()) return q.coeffs[0].sign();
        if (self.isRational()) {
            var v = try q.eval(allocator, &self.lo);
            const s = v.sign();
            v.deinit();
            return s;
        }
        // Step 1: Exact GCD check — since `self.poly` is square-free with unique root `alpha in (lo, hi)`
        // and `self.poly(lo) != 0, self.poly(hi) != 0`, ANY divisor `g | self.poly` vanishes at `alpha`
        // iff `g(lo) * g(hi) < 0`!
        var g = try RatPoly.gcd(allocator, &self.poly, q);
        defer g.deinit(allocator);
        if (g.degree() >= 1) {
            var glo = try g.eval(allocator, &self.lo);
            const slo = glo.sign();
            glo.deinit();
            var ghi = try g.eval(allocator, &self.hi);
            const shi = ghi.sign();
            ghi.deinit();
            if (slo * shi < 0) return 0;
        }
        // Step 2: Guaranteed `q(alpha) != 0`! Refine `(lo, hi)` until exact `RatInterval` excludes `0`!
        while (true) {
            if (self.isRational()) {
                var v = try q.eval(allocator, &self.lo);
                const s = v.sign();
                v.deinit();
                return s;
            }
            var iv = try q.evalInterval(allocator, &self.lo, &self.hi);
            const lo_pos = iv.lo.isPos();
            const hi_neg = iv.hi.isNeg();
            iv.deinit();
            if (lo_pos) return 1;
            if (hi_neg) return -1;
            try self.refineOnce(allocator);
        }
    }

    pub fn compare(allocator: Allocator, a: *AlgebraicReal, b: *AlgebraicReal) Allocator.Error!std.math.Order {
        while (true) {
            if ((try BigRat.order(allocator, &a.hi, &b.lo)) == .lt) return .lt;
            if ((try BigRat.order(allocator, &a.lo, &b.hi)) == .gt) return .gt;
            if (a.isRational() and b.isRational()) return BigRat.order(allocator, &a.lo, &b.lo);
            if (a.isRational()) {
                var v = try b.poly.eval(allocator, &a.lo);
                const is_root = v.isZero();
                v.deinit();
                if (is_root and
                    (try BigRat.order(allocator, &b.lo, &a.lo)) == .lt and
                    (try BigRat.order(allocator, &a.lo, &b.hi)) == .lt)
                {
                    return .eq;
                }
                try b.refineOnce(allocator);
                continue;
            }
            if (b.isRational()) {
                var v = try a.poly.eval(allocator, &b.lo);
                const is_root = v.isZero();
                v.deinit();
                if (is_root and
                    (try BigRat.order(allocator, &a.lo, &b.lo)) == .lt and
                    (try BigRat.order(allocator, &b.lo, &a.hi)) == .lt)
                {
                    return .eq;
                }
                try a.refineOnce(allocator);
                continue;
            }
            // Check exact equality via `g = gcd(a.poly, b.poly)` on the overlap `(max(a.lo, b.lo), min(a.hi, b.hi))`!
            var g = try RatPoly.gcd(allocator, &a.poly, &b.poly);
            defer g.deinit(allocator);
            if (g.degree() >= 1) {
                // Refine until one interval strictly separates or both share the unique root of `g`:
                var a_g_lo = try g.eval(allocator, &a.lo);
                const sa_lo = a_g_lo.sign();
                a_g_lo.deinit();
                var a_g_hi = try g.eval(allocator, &a.hi);
                const sa_hi = a_g_hi.sign();
                a_g_hi.deinit();
                var b_g_lo = try g.eval(allocator, &b.lo);
                const sb_lo = b_g_lo.sign();
                b_g_lo.deinit();
                var b_g_hi = try g.eval(allocator, &b.hi);
                const sb_hi = b_g_hi.sign();
                b_g_hi.deinit();
                if (sa_lo * sa_hi < 0 and sb_lo * sb_hi < 0) {
                    const ov_lo = if ((try BigRat.order(allocator, &a.lo, &b.lo)) == .gt) &a.lo else &b.lo;
                    const ov_hi = if ((try BigRat.order(allocator, &a.hi, &b.hi)) == .lt) &a.hi else &b.hi;
                    if ((try BigRat.order(allocator, ov_lo, ov_hi)) == .lt) {
                        var ov_g_lo = try g.eval(allocator, ov_lo);
                        const sov_lo = ov_g_lo.sign();
                        ov_g_lo.deinit();
                        var ov_g_hi = try g.eval(allocator, ov_hi);
                        const sov_hi = ov_g_hi.sign();
                        ov_g_hi.deinit();
                        if (sov_lo * sov_hi < 0) return .eq;
                    }
                }
            }
            try a.refineOnce(allocator);
            try b.refineOnce(allocator);
        }
    }

    pub fn toF64Approx(self: *const AlgebraicReal) f64 {
        if (self.isRational()) return self.lo.toF64Approx();
        return 0.5 * (self.lo.toF64Approx() + self.hi.toF64Approx());
    }

    pub fn toRealInterval(self: *const AlgebraicReal, allocator: Allocator) Allocator.Error!transcendental.RealInterval {
        const l = try self.lo.toRealInterval(allocator);
        const h = try self.hi.toRealInterval(allocator);
        return transcendental.RealInterval.init(l.lo, h.hi);
    }
};

fn exactSqrtBigInt(allocator: Allocator, n: *const BigInt) Allocator.Error!?BigInt {
    if (n.isNeg()) return null;
    if (n.isZero()) return BigInt.zero;
    if (n.* == .small) {
        const u: u128 = @intCast(n.small);
        const s: u128 = std.math.sqrt(u);
        if (s * s == u) return BigInt{ .small = @intCast(s) };
        return null;
    }
    var m = try n.toManaged(allocator);
    defer m.deinit();
    var root = try std.math.big.int.Managed.init(allocator);
    defer root.deinit();
    root.sqrt(&m) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        error.SqrtOfNegativeNumber => return null,
    };
    var sq = try std.math.big.int.Managed.init(allocator);
    defer sq.deinit();
    try sq.mul(&root, &root);
    if (sq.order(m) != .eq) return null;
    return BigInt.fromManagedOwned(try root.cloneWithDifferentAllocator(allocator));
}

fn exactSqrtBigRat(allocator: Allocator, r: *const BigRat) Allocator.Error!?BigRat {
    if (r.isNeg()) return null;
    if (r.isZero()) return BigRat.zero;
    var sn = (try exactSqrtBigInt(allocator, &r.num)) orelse return null;
    errdefer sn.deinit();
    const sd = (try exactSqrtBigInt(allocator, &r.den)) orelse {
        sn.deinit();
        return null;
    };
    return BigRat{ .num = sn, .den = sd };
}

/// Isolates ALL distinct real roots of ANY nonzero univariate polynomial `p in Q[x]`, sorted ascending!
/// Automatically deflates all multiplicities via `p.squareFree()`.
pub fn isolateRoots(allocator: Allocator, p: *const RatPoly) Allocator.Error![]AlgebraicReal {
    if (p.coeffs.len <= 1) return &.{};
    var sf = try p.squareFree(allocator);
    defer sf.deinit(allocator);

    var roots: std.ArrayList(AlgebraicReal) = .empty;
    errdefer {
        for (roots.items) |*r| r.deinit(allocator);
        roots.deinit(allocator);
    }

    // Fast degree-1 exact rational root `x + c0 == 0 => x = -c0`:
    if (sf.degree() == 1) {
        var r0 = try sf.coeffs[0].neg(allocator);
        defer r0.deinit();
        {
            var ar = try AlgebraicReal.fromRat(allocator, &r0);
            errdefer ar.deinit(allocator);
            try roots.append(allocator, ar);
        }
        return roots.toOwnedSlice(allocator);
    }

    // Fast degree-2 exact rational root shortcut for monic `x^2 + b*x + c == 0` when `b^2 - 4*c` is an exact rational square!
    if (sf.degree() == 2) {
        const b_c = &sf.coeffs[1];
        const c_c = &sf.coeffs[0];
        var b2 = try BigRat.mul(allocator, b_c, b_c);
        defer b2.deinit();
        const four = BigRat.fromSmallInt(4);
        var c4 = try BigRat.mul(allocator, &four, c_c);
        defer c4.deinit();
        var disc = try BigRat.sub(allocator, &b2, &c4);
        defer disc.deinit();
        if (disc.isNeg()) return &.{};
        if (try exactSqrtBigRat(allocator, &disc)) |sd_in| {
            var sd = sd_in;
            defer sd.deinit();
            var neg_b = try b_c.neg(allocator);
            defer neg_b.deinit();
            const two = BigRat.fromSmallInt(2);
            var num1 = try BigRat.sub(allocator, &neg_b, &sd);
            defer num1.deinit();
            var r1 = try BigRat.div(allocator, &num1, &two);
            defer r1.deinit();
            {
                var ar1 = try AlgebraicReal.fromRat(allocator, &r1);
                errdefer ar1.deinit(allocator);
                try roots.append(allocator, ar1);
            }
            if (!sd.isZero()) {
                var num2 = try BigRat.add(allocator, &neg_b, &sd);
                defer num2.deinit();
                var r2 = try BigRat.div(allocator, &num2, &two);
                defer r2.deinit();
                var ar2 = try AlgebraicReal.fromRat(allocator, &r2);
                errdefer ar2.deinit(allocator);
                try roots.append(allocator, ar2);
            }
            return roots.toOwnedSlice(allocator);
        }
    }

    // Deflate any exact `x == 0` root immediately!
    if (sf.coeffs[0].isZero()) {
        {
            var ar0 = try AlgebraicReal.fromRat(allocator, &BigRat.zero);
            errdefer ar0.deinit(allocator);
            try roots.append(allocator, ar0);
        }
        var x_poly = try RatPoly.fromVar(allocator);
        defer x_poly.deinit(allocator);
        var qr = try RatPoly.divRem(allocator, &sf, &x_poly);
        qr.r.deinit(allocator);
        sf.deinit(allocator);
        sf = qr.q;
        if (sf.degree() == 0) return roots.toOwnedSlice(allocator);
        if (sf.degree() == 1) {
            var r0 = try sf.coeffs[0].neg(allocator);
            defer r0.deinit();
            {
                var ar = try AlgebraicReal.fromRat(allocator, &r0);
                errdefer ar.deinit(allocator);
                try roots.append(allocator, ar);
            }
            return sortRoots(allocator, &roots);
        }
    }

    // Use a restartable bisection loop: whenever an exact rational root `mid` is hit (`sf(mid) == 0`),
    // record `mid` and deflate `sf := sf / (x - mid)` so Sturm endpoints NEVER land on roots!
    while (sf.degree() >= 1) {
        if (sf.degree() == 1) {
            var r0 = try sf.coeffs[0].neg(allocator);
            defer r0.deinit();
            {
                var ar = try AlgebraicReal.fromRat(allocator, &r0);
                errdefer ar.deinit(allocator);
                try roots.append(allocator, ar);
            }
            break;
        }
        var chain = try SturmChain.init(allocator, &sf);
        defer chain.deinit(allocator);
        var bound = try sf.cauchyBound(allocator);
        defer bound.deinit();
        var neg_bound = try bound.neg(allocator);
        defer neg_bound.deinit();

        const IntervalTask = struct { lo: BigRat, hi: BigRat };
        var stack: std.ArrayList(IntervalTask) = .empty;
        defer {
            for (stack.items) |*it| {
                it.lo.deinit();
                it.hi.deinit();
            }
            stack.deinit(allocator);
        }

        const total_roots = try chain.countRootsInInterval(allocator, &neg_bound, &bound);
        if (total_roots == 0) break;

        {
            var lo_c = try neg_bound.clone(allocator);
            errdefer lo_c.deinit();
            var hi_c = try bound.clone(allocator);
            errdefer hi_c.deinit();
            try stack.append(allocator, .{ .lo = lo_c, .hi = hi_c });
        }

        var hit_rational_root: ?BigRat = null;
        defer if (hit_rational_root) |*hr| hr.deinit();

        while (stack.items.len > 0) {
            var cur = stack.pop().?;
            defer {
                cur.lo.deinit();
                cur.hi.deinit();
            }
            const cnt = try chain.countRootsInInterval(allocator, &cur.lo, &cur.hi);
            if (cnt == 0) continue;
            if (cnt == 1) {
                var sf_clone = try sf.clone(allocator);
                errdefer sf_clone.deinit(allocator);
                var lo_c = try cur.lo.clone(allocator);
                errdefer lo_c.deinit();
                var hi_c = try cur.hi.clone(allocator);
                errdefer hi_c.deinit();
                try roots.append(allocator, .{ .poly = sf_clone, .lo = lo_c, .hi = hi_c });
                continue;
            }
            var sum = try BigRat.add(allocator, &cur.lo, &cur.hi);
            defer sum.deinit();
            const two = BigRat.fromSmallInt(2);
            var mid = try BigRat.div(allocator, &sum, &two);
            defer mid.deinit();

            var val_mid = try sf.eval(allocator, &mid);
            const is_zero = val_mid.isZero();
            val_mid.deinit();
            if (is_zero) {
                hit_rational_root = try mid.clone(allocator);
                break;
            }
            // Push right then left so left half is processed first:
            {
                var ml = try mid.clone(allocator);
                errdefer ml.deinit();
                var rh = try cur.hi.clone(allocator);
                errdefer rh.deinit();
                try stack.append(allocator, .{ .lo = ml, .hi = rh });
            }
            {
                var ll = try cur.lo.clone(allocator);
                errdefer ll.deinit();
                var mh = try mid.clone(allocator);
                errdefer mh.deinit();
                try stack.append(allocator, .{ .lo = ll, .hi = mh });
            }
        }

        if (hit_rational_root) |*hr| {
            // Discard any partial non-rational intervals collected before deflation (they will be re-isolated cleanly
            // on the deflated lower-degree `sf`!), keep all already-confirmed exact rational roots, record `hr`, and deflate!
            var kept: usize = 0;
            for (roots.items) |*r| {
                if (r.isRational()) {
                    roots.items[kept] = r.*;
                    kept += 1;
                } else {
                    r.deinit(allocator);
                }
            }
            roots.items.len = kept;

            {
                var ar = try AlgebraicReal.fromRat(allocator, hr);
                errdefer ar.deinit(allocator);
                try roots.append(allocator, ar);
            }
            // Deflate `sf := sf / (x - hr)`:
            var lin_arr = try allocator.alloc(BigRat, 2);
            var lin_built: usize = 0;
            var lin_owned = true;
            errdefer if (lin_owned) {
                for (lin_arr[0..lin_built]) |*c| c.deinit();
                allocator.free(lin_arr);
            };
            lin_arr[0] = try hr.neg(allocator);
            lin_built = 1;
            lin_arr[1] = BigRat.one;
            lin_built = 2;
            lin_owned = false;
            var lin = RatPoly{ .coeffs = lin_arr };
            defer lin.deinit(allocator);
            var qr = try RatPoly.divRem(allocator, &sf, &lin);
            qr.r.deinit(allocator);
            sf.deinit(allocator);
            sf = qr.q;
            continue;
        }
        break;
    }

    return sortRoots(allocator, &roots);
}

fn sortRoots(allocator: Allocator, roots: *std.ArrayList(AlgebraicReal)) Allocator.Error![]AlgebraicReal {
    const items = roots.items;
    // Insertion sort with exact `AlgebraicReal.compare` (number of real roots of univariate polynomials is tiny):
    var i: usize = 1;
    while (i < items.len) : (i += 1) {
        var j = i;
        while (j > 0) : (j -= 1) {
            if ((try AlgebraicReal.compare(allocator, &items[j - 1], &items[j])) == .gt) {
                const tmp = items[j - 1];
                items[j - 1] = items[j];
                items[j] = tmp;
            } else break;
        }
    }
    return roots.toOwnedSlice(allocator);
}

pub const SignKind = enum { eq, ne, lt, le, gt, ge };

pub const UnivariateConstraint = struct {
    poly: RatPoly,
    kind: SignKind,

    pub fn deinit(self: *UnivariateConstraint, allocator: Allocator) void {
        self.poly.deinit(allocator);
    }

    pub fn satisfiedBySign(kind: SignKind, s: i2) bool {
        return switch (kind) {
            .eq => s == 0,
            .ne => s != 0,
            .lt => s < 0,
            .le => s <= 0,
            .gt => s > 0,
            .ge => s >= 0,
        };
    }
};

pub const UnivariateResult = union(enum) {
    sat: AlgebraicReal,
    unsat,

    pub fn deinit(self: *UnivariateResult, allocator: Allocator) void {
        switch (self.*) {
            .sat => |*ar| ar.deinit(allocator),
            .unsat => {},
        }
        self.* = .unsat;
    }
};

/// 100% Complete, Exact Decision Procedure over `R` for ANY finite conjunction of univariate
/// polynomial constraints `p_i(x) op_i 0` (`p_i in Q[x]`, `op_i in {==, !=, <, <=, >, >=}`)!
pub fn solveUnivariateSystem(
    allocator: Allocator,
    constraints: []const UnivariateConstraint,
) Allocator.Error!UnivariateResult {
    // 1. Check constant constraints immediately & accumulate GCD of all nonzero equality constraints!
    var eq_gcd = RatPoly.zero;
    defer eq_gcd.deinit(allocator);
    var has_nontrivial_eq = false;

    for (constraints) |c| {
        if (c.poly.isConst()) {
            const s: i2 = if (c.poly.isZero()) 0 else c.poly.coeffs[0].sign();
            if (!UnivariateConstraint.satisfiedBySign(c.kind, s)) return .unsat;
            continue;
        }
        if (c.kind == .eq) {
            if (!has_nontrivial_eq) {
                eq_gcd = try c.poly.squareFree(allocator);
                has_nontrivial_eq = true;
            } else {
                const next_g = try RatPoly.gcd(allocator, &eq_gcd, &c.poly);
                eq_gcd.deinit(allocator);
                eq_gcd = next_g;
            }
        }
    }

    // 2. If there is an equality constraint `eq_gcd(x) == 0`, test ONLY the finite set of exact real roots of `eq_gcd`!
    if (has_nontrivial_eq) {
        if (eq_gcd.isConst()) return .unsat;
        const roots = try isolateRoots(allocator, &eq_gcd);
        defer {
            for (roots) |*r| r.deinit(allocator);
            if (roots.len > 0) allocator.free(roots);
        }
        for (roots) |*cand| {
            var all_ok = true;
            for (constraints) |c| {
                const s = try cand.signOfPoly(allocator, &c.poly);
                if (!UnivariateConstraint.satisfiedBySign(c.kind, s)) {
                    all_ok = false;
                    break;
                }
            }
            if (all_ok) {
                return .{ .sat = try cand.clone(allocator) };
            }
        }
        return .unsat;
    }

    // 3. Pure inequalities / disequalities: partition `R` by ALL real roots of the square-free product!
    var prod = try RatPoly.fromRat(allocator, &BigRat.one);
    defer prod.deinit(allocator);
    for (constraints) |c| {
        if (c.poly.isConst()) continue;
        var sf = try c.poly.squareFree(allocator);
        defer sf.deinit(allocator);
        const next_p = try RatPoly.mul(allocator, &prod, &sf);
        prod.deinit(allocator);
        prod = next_p;
    }

    const roots = try isolateRoots(allocator, &prod);
    defer {
        for (roots) |*r| r.deinit(allocator);
        if (roots.len > 0) allocator.free(roots);
    }

    if (roots.len == 0) {
        // Every polynomial has constant sign on all of `R` — sample `x = 0`!
        var sample = try AlgebraicReal.fromRat(allocator, &BigRat.zero);
        errdefer sample.deinit(allocator);
        for (constraints) |c| {
            const s = try sample.signOfPoly(allocator, &c.poly);
            if (!UnivariateConstraint.satisfiedBySign(c.kind, s)) {
                sample.deinit(allocator);
                return .unsat;
            }
        }
        return .{ .sat = sample };
    }

    // Separate adjacent isolating intervals strictly so exact rational midpoints lie strictly between roots!
    var i: usize = 0;
    while (i + 1 < roots.len) : (i += 1) {
        while ((try BigRat.order(allocator, &roots[i].hi, &roots[i + 1].lo)) != .lt) {
            if (!roots[i].isRational()) try roots[i].refineOnce(allocator);
            if (!roots[i + 1].isRational()) try roots[i + 1].refineOnce(allocator);
        }
    }

    // Build exact cell sample points: `roots[0].lo - 1`, `roots[0]`, `mid(0,1)`, ..., `roots[k-1]`, `roots[k-1].hi + 1`!
    const testCandidate = struct {
        fn check(alloc: Allocator, cand: *AlgebraicReal, cons: []const UnivariateConstraint) Allocator.Error!bool {
            for (cons) |c| {
                const s = try cand.signOfPoly(alloc, &c.poly);
                if (!UnivariateConstraint.satisfiedBySign(c.kind, s)) return false;
            }
            return true;
        }
    }.check;

    // Leftmost open cell `(-inf, roots[0])`:
    {
        var left_pt = try BigRat.sub(allocator, &roots[0].lo, &BigRat.one);
        defer left_pt.deinit();
        var cand = try AlgebraicReal.fromRat(allocator, &left_pt);
        errdefer cand.deinit(allocator);
        if (try testCandidate(allocator, &cand, constraints)) return .{ .sat = cand };
        cand.deinit(allocator);
    }

    // Each root & open gap `(roots[j], roots[j+1])`:
    for (0..roots.len) |j| {
        if (try testCandidate(allocator, &roots[j], constraints)) {
            return .{ .sat = try roots[j].clone(allocator) };
        }
        if (j + 1 < roots.len) {
            var sum = try BigRat.add(allocator, &roots[j].hi, &roots[j + 1].lo);
            defer sum.deinit();
            const two = BigRat.fromSmallInt(2);
            var mid = try BigRat.div(allocator, &sum, &two);
            defer mid.deinit();
            var cand = try AlgebraicReal.fromRat(allocator, &mid);
            errdefer cand.deinit(allocator);
            if (try testCandidate(allocator, &cand, constraints)) return .{ .sat = cand };
            cand.deinit(allocator);
        }
    }

    // Rightmost open cell `(roots[k-1], +inf)`:
    {
        var right_pt = try BigRat.add(allocator, &roots[roots.len - 1].hi, &BigRat.one);
        defer right_pt.deinit();
        var cand = try AlgebraicReal.fromRat(allocator, &right_pt);
        errdefer cand.deinit(allocator);
        if (try testCandidate(allocator, &cand, constraints)) return .{ .sat = cand };
        cand.deinit(allocator);
    }

    return .unsat;
}

// ===========================================================================
// Exact Sparse Multivariate Polynomial over `Q[x_0, ..., x_{n-1}]`
// ===========================================================================

pub const MonoPower = struct {
    var_id: u32,
    exp: u32,
};

pub const ExactTerm = struct {
    coeff: BigRat,
    powers: []MonoPower, // sorted ascending by `var_id`, all `exp >= 1`

    pub fn deinit(self: *ExactTerm, allocator: Allocator) void {
        self.coeff.deinit();
        if (self.powers.len > 0) allocator.free(self.powers);
        self.powers = &.{};
    }

    pub fn clone(self: *const ExactTerm, allocator: Allocator) Allocator.Error!ExactTerm {
        var c = try self.coeff.clone(allocator);
        errdefer c.deinit();
        const p: []MonoPower = if (self.powers.len > 0) try allocator.dupe(MonoPower, self.powers) else &.{};
        return .{ .coeff = c, .powers = p };
    }
};

fn powersEql(a: []const MonoPower, b: []const MonoPower) bool {
    if (a.len != b.len) return false;
    for (a, b) |pa, pb| {
        if (pa.var_id != pb.var_id or pa.exp != pb.exp) return false;
    }
    return true;
}

pub const ExactMultiPoly = struct {
    terms: std.ArrayList(ExactTerm) = .empty,

    pub const zero: ExactMultiPoly = .{ .terms = .empty };

    pub fn deinit(self: *ExactMultiPoly, allocator: Allocator) void {
        for (self.terms.items) |*t| t.deinit(allocator);
        self.terms.deinit(allocator);
    }

    pub fn clone(self: *const ExactMultiPoly, allocator: Allocator) Allocator.Error!ExactMultiPoly {
        var out: ExactMultiPoly = .zero;
        errdefer out.deinit(allocator);
        for (self.terms.items) |*t| {
            var tc = try t.clone(allocator);
            errdefer tc.deinit(allocator);
            try out.terms.append(allocator, tc);
        }
        return out;
    }

    pub fn fromRat(allocator: Allocator, c: *const BigRat) Allocator.Error!ExactMultiPoly {
        var out: ExactMultiPoly = .zero;
        if (c.isZero()) return out;
        errdefer out.deinit(allocator);
        var cc = try c.clone(allocator);
        errdefer cc.deinit();
        try out.terms.append(allocator, .{ .coeff = cc, .powers = &.{} });
        return out;
    }

    pub fn fromVar(allocator: Allocator, var_id: u32) Allocator.Error!ExactMultiPoly {
        var out: ExactMultiPoly = .zero;
        errdefer out.deinit(allocator);
        const p = try allocator.alloc(MonoPower, 1);
        errdefer allocator.free(p);
        p[0] = .{ .var_id = var_id, .exp = 1 };
        try out.terms.append(allocator, .{ .coeff = BigRat.one, .powers = p });
        return out;
    }

    pub fn addTerm(self: *ExactMultiPoly, allocator: Allocator, coeff: *const BigRat, powers: []const MonoPower) Allocator.Error!void {
        if (coeff.isZero()) return;
        for (self.terms.items, 0..) |*t, idx| {
            if (powersEql(t.powers, powers)) {
                const next = try BigRat.add(allocator, &t.coeff, coeff);
                t.coeff.deinit();
                if (next.isZero()) {
                    if (t.powers.len > 0) allocator.free(t.powers);
                    _ = self.terms.swapRemove(idx);
                } else {
                    t.coeff = next;
                }
                return;
            }
        }
        var c = try coeff.clone(allocator);
        errdefer c.deinit();
        const p: []MonoPower = if (powers.len > 0) try allocator.dupe(MonoPower, powers) else &.{};
        errdefer if (p.len > 0) allocator.free(p);
        try self.terms.append(allocator, .{ .coeff = c, .powers = p });
    }

    pub fn add(allocator: Allocator, a: *const ExactMultiPoly, b: *const ExactMultiPoly) Allocator.Error!ExactMultiPoly {
        var out = try a.clone(allocator);
        errdefer out.deinit(allocator);
        for (b.terms.items) |*t| {
            try out.addTerm(allocator, &t.coeff, t.powers);
        }
        return out;
    }

    pub fn sub(allocator: Allocator, a: *const ExactMultiPoly, b: *const ExactMultiPoly) Allocator.Error!ExactMultiPoly {
        var out = try a.clone(allocator);
        errdefer out.deinit(allocator);
        for (b.terms.items) |*t| {
            var nc = try t.coeff.neg(allocator);
            defer nc.deinit();
            try out.addTerm(allocator, &nc, t.powers);
        }
        return out;
    }

    pub fn scale(self: *const ExactMultiPoly, allocator: Allocator, s: *const BigRat) Allocator.Error!ExactMultiPoly {
        var out: ExactMultiPoly = .zero;
        if (s.isZero()) return out;
        errdefer out.deinit(allocator);
        for (self.terms.items) |*t| {
            var nc = try BigRat.mul(allocator, &t.coeff, s);
            errdefer nc.deinit();
            const p: []MonoPower = if (t.powers.len > 0) try allocator.dupe(MonoPower, t.powers) else &.{};
            errdefer if (p.len > 0) allocator.free(p);
            try out.terms.append(allocator, .{ .coeff = nc, .powers = p });
        }
        return out;
    }

    pub fn mul(allocator: Allocator, a: *const ExactMultiPoly, b: *const ExactMultiPoly) Allocator.Error!ExactMultiPoly {
        var out: ExactMultiPoly = .zero;
        errdefer out.deinit(allocator);
        var merged_buf: std.ArrayList(MonoPower) = .empty;
        defer merged_buf.deinit(allocator);

        for (a.terms.items) |*ta| {
            for (b.terms.items) |*tb| {
                var c = try BigRat.mul(allocator, &ta.coeff, &tb.coeff);
                defer c.deinit();
                merged_buf.clearRetainingCapacity();
                var ia: usize = 0;
                var ib: usize = 0;
                while (ia < ta.powers.len and ib < tb.powers.len) {
                    if (ta.powers[ia].var_id < tb.powers[ib].var_id) {
                        try merged_buf.append(allocator, ta.powers[ia]);
                        ia += 1;
                    } else if (tb.powers[ib].var_id < ta.powers[ia].var_id) {
                        try merged_buf.append(allocator, tb.powers[ib]);
                        ib += 1;
                    } else {
                        try merged_buf.append(allocator, .{
                            .var_id = ta.powers[ia].var_id,
                            .exp = ta.powers[ia].exp + tb.powers[ib].exp,
                        });
                        ia += 1;
                        ib += 1;
                    }
                }
                while (ia < ta.powers.len) : (ia += 1) try merged_buf.append(allocator, ta.powers[ia]);
                while (ib < tb.powers.len) : (ib += 1) try merged_buf.append(allocator, tb.powers[ib]);
                try out.addTerm(allocator, &c, merged_buf.items);
            }
        }
        return out;
    }

    /// If `self` depends on at most one variable, returns its `var_id` (`null` if constant);
    /// returns `error.Multivariate` if it depends on 2+ distinct variables.
    pub fn singleVarId(self: *const ExactMultiPoly) error{Multivariate}!?u32 {
        var found: ?u32 = null;
        for (self.terms.items) |t| {
            for (t.powers) |mp| {
                if (found) |v| {
                    if (v != mp.var_id) return error.Multivariate;
                } else {
                    found = mp.var_id;
                }
            }
        }
        return found;
    }

    /// Converts a constant or univariate `ExactMultiPoly` in `target_var` to dense `RatPoly`!
    pub fn toRatPoly(self: *const ExactMultiPoly, allocator: Allocator, target_var: u32) Allocator.Error!RatPoly {
        var max_deg: usize = 0;
        for (self.terms.items) |t| {
            for (t.powers) |mp| {
                std.debug.assert(mp.var_id == target_var);
                if (mp.exp > max_deg) max_deg = mp.exp;
            }
        }
        if (self.terms.items.len == 0) return RatPoly.zero;
        const raw = try allocator.alloc(BigRat, max_deg + 1);
        for (raw) |*c| c.* = BigRat.zero;
        var owned = true;
        errdefer if (owned) {
            for (raw) |*c| c.deinit();
            allocator.free(raw);
        };
        for (self.terms.items) |*t| {
            var deg: usize = 0;
            for (t.powers) |mp| {
                if (mp.var_id == target_var) deg = mp.exp;
            }
            const next = try BigRat.add(allocator, &raw[deg], &t.coeff);
            raw[deg].deinit();
            raw[deg] = next;
        }
        owned = false;
        return RatPoly.fromOwnedTrimmed(allocator, raw);
    }

    /// Substitutes exact `var_id := val` into `self`, returning a new `ExactMultiPoly`!
    pub fn substituteRat(self: *const ExactMultiPoly, allocator: Allocator, var_id: u32, val: *const BigRat) Allocator.Error!ExactMultiPoly {
        var out: ExactMultiPoly = .zero;
        errdefer out.deinit(allocator);
        var rem_pows: std.ArrayList(MonoPower) = .empty;
        defer rem_pows.deinit(allocator);

        for (self.terms.items) |*t| {
            var coeff = try t.coeff.clone(allocator);
            defer coeff.deinit();
            rem_pows.clearRetainingCapacity();
            for (t.powers) |mp| {
                if (mp.var_id == var_id) {
                    var pv = try powRatU32(allocator, val, mp.exp);
                    defer pv.deinit();
                    const next = try BigRat.mul(allocator, &coeff, &pv);
                    coeff.deinit();
                    coeff = next;
                } else {
                    try rem_pows.append(allocator, mp);
                }
            }
            try out.addTerm(allocator, &coeff, rem_pows.items);
        }
        return out;
    }

    /// Exact `RatInterval` evaluation of `self` over a box of variable intervals `var_ivs[var_id]`!
    pub fn evalBox(self: *const ExactMultiPoly, allocator: Allocator, var_ivs: []const RatInterval) Allocator.Error!RatInterval {
        var acc = RatInterval{ .lo = BigRat.zero, .hi = BigRat.zero };
        errdefer acc.deinit();
        for (self.terms.items) |*t| {
            var term_iv = try RatInterval.exact(allocator, &t.coeff);
            defer term_iv.deinit();
            for (t.powers) |mp| {
                var pow_iv = try RatInterval.powU32(allocator, &var_ivs[mp.var_id], mp.exp);
                defer pow_iv.deinit();
                const next_t = try RatInterval.mul(allocator, &term_iv, &pow_iv);
                term_iv.deinit();
                term_iv = next_t;
            }
            const next_acc = try RatInterval.add(allocator, &acc, &term_iv);
            acc.deinit();
            acc = next_acc;
        }
        return acc;
    }

    pub fn isZero(self: *const ExactMultiPoly) bool {
        return self.terms.items.len == 0;
    }

    pub fn isConstant(self: *const ExactMultiPoly) ?*const BigRat {
        if (self.terms.items.len == 0) return &BigRat.zero;
        if (self.terms.items.len == 1 and self.terms.items[0].powers.len == 0) {
            return &self.terms.items[0].coeff;
        }
        return null;
    }

    pub fn degreeIn(self: *const ExactMultiPoly, v: u32) u32 {
        var max_d: u32 = 0;
        for (self.terms.items) |t| {
            for (t.powers) |mp| {
                if (mp.var_id == v and mp.exp > max_d) max_d = mp.exp;
            }
        }
        return max_d;
    }

    pub fn coeffInVar(self: *const ExactMultiPoly, allocator: Allocator, v: u32, deg: u32) Allocator.Error!ExactMultiPoly {
        var out: ExactMultiPoly = .zero;
        errdefer out.deinit(allocator);
        var buf: std.ArrayList(MonoPower) = .empty;
        defer buf.deinit(allocator);

        for (self.terms.items) |*t| {
            var d: u32 = 0;
            for (t.powers) |mp| {
                if (mp.var_id == v) {
                    d = mp.exp;
                    break;
                }
            }
            if (d != deg) continue;
            buf.clearRetainingCapacity();
            for (t.powers) |mp| {
                if (mp.var_id != v) try buf.append(allocator, mp);
            }
            try out.addTerm(allocator, &t.coeff, buf.items);
        }
        return out;
    }

    pub fn leadingCoeffInVar(self: *const ExactMultiPoly, allocator: Allocator, v: u32) Allocator.Error!ExactMultiPoly {
        const d = self.degreeIn(v);
        if (d == 0) return self.clone(allocator);
        return self.coeffInVar(allocator, v, d);
    }

    pub fn derivativeInVar(self: *const ExactMultiPoly, allocator: Allocator, v: u32) Allocator.Error!ExactMultiPoly {
        var out: ExactMultiPoly = .zero;
        errdefer out.deinit(allocator);
        var buf: std.ArrayList(MonoPower) = .empty;
        defer buf.deinit(allocator);

        for (self.terms.items) |*t| {
            var d: u32 = 0;
            for (t.powers) |mp| {
                if (mp.var_id == v) {
                    d = mp.exp;
                    break;
                }
            }
            if (d == 0) continue;
            var d_rat = try BigRat.fromInt(allocator, @intCast(d));
            defer d_rat.deinit();
            var nc = try BigRat.mul(allocator, &t.coeff, &d_rat);
            defer nc.deinit();
            buf.clearRetainingCapacity();
            for (t.powers) |mp| {
                if (mp.var_id == v) {
                    if (d > 1) try buf.append(allocator, .{ .var_id = v, .exp = d - 1 });
                } else {
                    try buf.append(allocator, mp);
                }
            }
            try out.addTerm(allocator, &nc, buf.items);
        }
        return out;
    }

    pub fn powU32(self: *const ExactMultiPoly, allocator: Allocator, exp: u32) Allocator.Error!ExactMultiPoly {
        var acc = try ExactMultiPoly.fromRat(allocator, &BigRat.one);
        errdefer acc.deinit(allocator);
        if (exp == 0) return acc;
        var base = try self.clone(allocator);
        defer base.deinit(allocator);
        var e = exp;
        while (e > 0) : (e >>= 1) {
            if ((e & 1) != 0) {
                const next = try ExactMultiPoly.mul(allocator, &acc, &base);
                acc.deinit(allocator);
                acc = next;
            }
            if (e > 1) {
                const sq = try ExactMultiPoly.mul(allocator, &base, &base);
                base.deinit(allocator);
                base = sq;
            }
        }
        return acc;
    }

    pub fn evalExactRat(self: *const ExactMultiPoly, allocator: Allocator, vals: []const BigRat) Allocator.Error!BigRat {
        var acc = BigRat.zero;
        errdefer acc.deinit();
        for (self.terms.items) |*t| {
            var prod = try t.coeff.clone(allocator);
            defer prod.deinit();
            for (t.powers) |mp| {
                var pv = try powRatU32(allocator, &vals[mp.var_id], mp.exp);
                defer pv.deinit();
                const next_p = try BigRat.mul(allocator, &prod, &pv);
                prod.deinit();
                prod = next_p;
            }
            const next_acc = try BigRat.add(allocator, &acc, &prod);
            acc.deinit();
            acc = next_acc;
        }
        return acc;
    }

    /// Canonical descending lexicographic comparison of monomials (highest var_id / highest exp first).
    fn cmpPowersDesc(a: []const MonoPower, b: []const MonoPower) std.math.Order {
        var ia: usize = a.len;
        var ib: usize = b.len;
        while (ia > 0 and ib > 0) {
            ia -= 1;
            ib -= 1;
            if (a[ia].var_id != b[ib].var_id) {
                return if (a[ia].var_id > b[ib].var_id) .lt else .gt;
            }
            if (a[ia].exp != b[ib].exp) {
                return if (a[ia].exp > b[ib].exp) .lt else .gt;
            }
        }
        if (ia > 0) return .lt;
        if (ib > 0) return .gt;
        return .eq;
    }

    fn findLeadingTermIdx(self: *const ExactMultiPoly) ?usize {
        if (self.terms.items.len == 0) return null;
        var best: usize = 0;
        for (self.terms.items[1..], 1..) |t, i| {
            if (cmpPowersDesc(t.powers, self.terms.items[best].powers) == .lt) {
                best = i;
            }
        }
        return best;
    }

    /// Clears all denominators into coprime integers (`Z[x]`); if `canonical_sign` is true, makes the
    /// lex-leading coefficient positive (for projection deduplication), else preserves sign everywhere!
    pub fn primitiveNormalize(self: *const ExactMultiPoly, allocator: Allocator, canonical_sign: bool) Allocator.Error!ExactMultiPoly {
        if (self.terms.items.len == 0) return .zero;

        // 1. Compute LCM of all denominators (`lcm_den >= 1`):
        var lcm_den = BigInt.one;
        defer lcm_den.deinit();
        for (self.terms.items) |*t| {
            if (t.coeff.den.isOne()) continue;
            var g = try BigInt.gcd(allocator, &lcm_den, &t.coeff.den);
            defer g.deinit();
            var q = try BigInt.divExact(allocator, &lcm_den, &g);
            defer q.deinit();
            const next = try BigInt.mul(allocator, &q, &t.coeff.den);
            lcm_den.deinit();
            lcm_den = next;
        }

        // 2. Compute integer numerators `n_i = num_i * (lcm_den / den_i)` and their overall GCD:
        const nums = try allocator.alloc(BigInt, self.terms.items.len);
        var built: usize = 0;
        defer {
            for (nums[0..built]) |*ni| ni.deinit();
            allocator.free(nums);
        }
        var gcd_num = BigInt.zero;
        defer gcd_num.deinit();
        for (self.terms.items, 0..) |*t, idx| {
            var mult = try BigInt.divExact(allocator, &lcm_den, &t.coeff.den);
            defer mult.deinit();
            nums[idx] = try BigInt.mul(allocator, &t.coeff.num, &mult);
            built = idx + 1;
            var ab = try nums[idx].abs(allocator);
            defer ab.deinit();
            const ng = try BigInt.gcd(allocator, &gcd_num, &ab);
            gcd_num.deinit();
            gcd_num = ng;
        }
        if (gcd_num.isZero()) return .zero;

        var flip = false;
        if (canonical_sign) {
            const lead_i = self.findLeadingTermIdx().?;
            if (nums[lead_i].isNeg()) flip = true;
        }

        var out: ExactMultiPoly = .zero;
        errdefer out.deinit(allocator);
        for (self.terms.items, 0..) |*t, idx| {
            var reduced = try BigInt.divExact(allocator, &nums[idx], &gcd_num);
            if (flip) reduced.negateInPlace();
            var r_rat = BigRat{ .num = reduced, .den = BigInt.one };
            errdefer r_rat.deinit();
            const p: []MonoPower = if (t.powers.len > 0) try allocator.dupe(MonoPower, t.powers) else &.{};
            errdefer if (p.len > 0) allocator.free(p);
            try out.terms.append(allocator, .{ .coeff = r_rat, .powers = p });
        }
        return out;
    }

    pub fn eql(a: *const ExactMultiPoly, b: *const ExactMultiPoly) bool {
        if (a.terms.items.len != b.terms.items.len) return false;
        for (a.terms.items) |*ta| {
            var matched = false;
            for (b.terms.items) |*tb| {
                if (powersEql(ta.powers, tb.powers)) {
                    if (!BigRat.eql(&ta.coeff, &tb.coeff)) return false;
                    matched = true;
                    break;
                }
            }
            if (!matched) return false;
        }
        return true;
    }

    /// Exact multivariate polynomial division in `Q[x]`: returns `q` iff `a == b * q`, else `null`!
    pub fn divExact(allocator: Allocator, a: *const ExactMultiPoly, b: *const ExactMultiPoly) Allocator.Error!?ExactMultiPoly {
        if (b.isZero()) return null;
        if (a.isZero()) return .zero;
        if (b.isConstant()) |bc| {
            var inv_b = try bc.inv(allocator);
            defer inv_b.deinit();
            return try a.scale(allocator, &inv_b);
        }

        const lb_idx = b.findLeadingTermIdx().?;
        const lb_term = &b.terms.items[lb_idx];

        var rem = try a.clone(allocator);
        defer rem.deinit(allocator);
        var quot: ExactMultiPoly = .zero;
        errdefer quot.deinit(allocator);

        var q_pows: std.ArrayList(MonoPower) = .empty;
        defer q_pows.deinit(allocator);
        var m_pows: std.ArrayList(MonoPower) = .empty;
        defer m_pows.deinit(allocator);

        // Leading monomials strictly decrease, so exact division terminates.
        // An arbitrary step cap here could misclassify a divisible subresultant
        // and turn a resource bound into a panic in the PRS recurrence.
        while (!rem.isZero()) {
            const lr_idx = rem.findLeadingTermIdx().?;
            const lr_term = &rem.terms.items[lr_idx];

            // Check monomial divisibility `lb_term.powers | lr_term.powers`:
            q_pows.clearRetainingCapacity();
            var ir: usize = 0;
            var ib: usize = 0;
            while (ib < lb_term.powers.len) {
                while (ir < lr_term.powers.len and lr_term.powers[ir].var_id < lb_term.powers[ib].var_id) : (ir += 1) {
                    try q_pows.append(allocator, lr_term.powers[ir]);
                }
                if (ir >= lr_term.powers.len or lr_term.powers[ir].var_id != lb_term.powers[ib].var_id or
                    lr_term.powers[ir].exp < lb_term.powers[ib].exp)
                {
                    quot.deinit(allocator);
                    return null;
                }
                const diff_e = lr_term.powers[ir].exp - lb_term.powers[ib].exp;
                if (diff_e > 0) {
                    try q_pows.append(allocator, .{ .var_id = lr_term.powers[ir].var_id, .exp = diff_e });
                }
                ir += 1;
                ib += 1;
            }
            while (ir < lr_term.powers.len) : (ir += 1) {
                try q_pows.append(allocator, lr_term.powers[ir]);
            }

            var q_coeff = try BigRat.div(allocator, &lr_term.coeff, &lb_term.coeff);
            defer q_coeff.deinit();
            try quot.addTerm(allocator, &q_coeff, q_pows.items);

            // Subtract `q_term * b` from `rem`:
            var neg_qc = try q_coeff.neg(allocator);
            defer neg_qc.deinit();
            for (b.terms.items) |*tb| {
                var pc = try BigRat.mul(allocator, &neg_qc, &tb.coeff);
                defer pc.deinit();
                m_pows.clearRetainingCapacity();
                var iq: usize = 0;
                var itb: usize = 0;
                while (iq < q_pows.items.len and itb < tb.powers.len) {
                    if (q_pows.items[iq].var_id < tb.powers[itb].var_id) {
                        try m_pows.append(allocator, q_pows.items[iq]);
                        iq += 1;
                    } else if (tb.powers[itb].var_id < q_pows.items[iq].var_id) {
                        try m_pows.append(allocator, tb.powers[itb]);
                        itb += 1;
                    } else {
                        try m_pows.append(allocator, .{
                            .var_id = q_pows.items[iq].var_id,
                            .exp = q_pows.items[iq].exp + tb.powers[itb].exp,
                        });
                        iq += 1;
                        itb += 1;
                    }
                }
                while (iq < q_pows.items.len) : (iq += 1) try m_pows.append(allocator, q_pows.items[iq]);
                while (itb < tb.powers.len) : (itb += 1) try m_pows.append(allocator, tb.powers[itb]);
                try rem.addTerm(allocator, &pc, m_pows.items);
            }
        }
        return quot;
    }

    /// Content in Q[other variables][v]. Recursion only visits lower-variable
    /// coefficient rings; constants are units because the ground field is Q.
    fn contentInVar(allocator: Allocator, p: *const ExactMultiPoly, v: u32) Allocator.Error!ExactMultiPoly {
        var content: ExactMultiPoly = .zero;
        errdefer content.deinit(allocator);
        var d: u32 = 0;
        while (d <= p.degreeIn(v)) : (d += 1) {
            var cf = try p.coeffInVar(allocator, v, d);
            defer cf.deinit(allocator);
            if (cf.isZero()) continue;
            const next = if (content.isZero())
                try cf.primitiveNormalize(allocator, true)
            else
                try ExactMultiPoly.gcd(allocator, &content, &cf);
            content.deinit(allocator);
            content = next;
            if (content.isConstant() != null) break;
        }
        return content;
    }

    fn primitivePartInVar(allocator: Allocator, p: *const ExactMultiPoly, v: u32) Allocator.Error!ExactMultiPoly {
        if (p.isZero()) return .zero;
        var content = try contentInVar(allocator, p, v);
        defer content.deinit(allocator);
        var quotient = (try ExactMultiPoly.divExact(allocator, p, &content)) orelse unreachable;
        defer quotient.deinit(allocator);
        return quotient.primitiveNormalize(allocator, true);
    }

    /// Recursive primitive pseudo-remainder GCD over Q[x]. Each Euclidean step
    /// strictly lowers degree; coefficient-content recursion lowers variable ID.
    /// Used only to split repeated/shared projection factors, never to infer a sign.
    pub fn gcd(allocator: Allocator, a: *const ExactMultiPoly, b: *const ExactMultiPoly) Allocator.Error!ExactMultiPoly {
        if (a.isZero()) return b.primitiveNormalize(allocator, true);
        if (b.isZero()) return a.primitiveNormalize(allocator, true);
        if (a.isConstant() != null or b.isConstant() != null)
            return ExactMultiPoly.fromRat(allocator, &BigRat.one);
        var v: u32 = 0;
        for (a.terms.items) |t| for (t.powers) |mp| {
            v = @max(v, mp.var_id);
        };
        for (b.terms.items) |t| for (t.powers) |mp| {
            v = @max(v, mp.var_id);
        };
        var ca = try contentInVar(allocator, a, v);
        defer ca.deinit(allocator);
        var cb = try contentInVar(allocator, b, v);
        defer cb.deinit(allocator);
        var content_gcd = try ExactMultiPoly.gcd(allocator, &ca, &cb);
        defer content_gcd.deinit(allocator);
        var aa = try primitivePartInVar(allocator, a, v);
        defer aa.deinit(allocator);
        var bb = try primitivePartInVar(allocator, b, v);
        defer bb.deinit(allocator);
        if (aa.degreeIn(v) < bb.degreeIn(v)) std.mem.swap(ExactMultiPoly, &aa, &bb);
        while (!bb.isZero()) {
            var rem = try pseudoRemainderInVar(allocator, &aa, &bb, v);
            defer rem.deinit(allocator);
            const prim = try primitivePartInVar(allocator, &rem, v);
            aa.deinit(allocator);
            aa = bb;
            bb = prim;
        }
        var product = try ExactMultiPoly.mul(allocator, &content_gcd, &aa);
        defer product.deinit(allocator);
        return product.primitiveNormalize(allocator, true);
    }

    /// Multiplies `self` by `v^exp` (`exp >= 0`).
    fn mulVarPow(self: *const ExactMultiPoly, allocator: Allocator, v: u32, exp: u32) Allocator.Error!ExactMultiPoly {
        if (exp == 0 or self.isZero()) return self.clone(allocator);
        var vp = try ExactMultiPoly.fromVar(allocator, v);
        defer vp.deinit(allocator);
        var pwr = try vp.powU32(allocator, exp);
        defer pwr.deinit(allocator);
        return ExactMultiPoly.mul(allocator, self, &pwr);
    }

    /// Exact pseudo-remainder `prem_v(a, b)` in `Q[x_{!=v}][v]` satisfying
    /// `lc_v(b)^{deg_v(a) - deg_v(b) + 1} * a = q * b + prem_v(a, b)` with `deg_v(prem) < deg_v(b)`.
    pub fn pseudoRemainderInVar(
        allocator: Allocator,
        a: *const ExactMultiPoly,
        b: *const ExactMultiPoly,
        v: u32,
    ) Allocator.Error!ExactMultiPoly {
        const da = a.degreeIn(v);
        const db = b.degreeIn(v);
        if (b.isZero()) return .zero;
        if (db == 0) return .zero;
        if (da < db) return a.clone(allocator);

        var lc_b = try b.leadingCoeffInVar(allocator, v);
        defer lc_b.deinit(allocator);

        var rem = try a.clone(allocator);
        errdefer rem.deinit(allocator);

        var remaining_steps: u32 = da - db + 1;
        while (remaining_steps > 0) : (remaining_steps -= 1) {
            if (rem.isZero()) return rem;
            const dr = rem.degreeIn(v);
            if (dr < db) {
                const scaled = try ExactMultiPoly.mul(allocator, &rem, &lc_b);
                rem.deinit(allocator);
                rem = scaled;
                continue;
            }
            var old_lc_r = try rem.leadingCoeffInVar(allocator, v);
            defer old_lc_r.deinit(allocator);
            const scaled = try ExactMultiPoly.mul(allocator, &rem, &lc_b);
            rem.deinit(allocator);
            rem = scaled;
            var b_shift = try b.mulVarPow(allocator, v, dr - db);
            defer b_shift.deinit(allocator);
            var sub_term = try ExactMultiPoly.mul(allocator, &old_lc_r, &b_shift);
            defer sub_term.deinit(allocator);
            const next = try ExactMultiPoly.sub(allocator, &rem, &sub_term);
            rem.deinit(allocator);
            rem = next;
        }
        return rem;
    }

    /// Exact multivariate resultant `Res_v(p, q)` in `Q[x_{!=v}]` using exact Sylvester determinants
    /// for degrees `<= 2` and Collins / Brown-Traub Subresultant PRS (Cohen Algorithm 3.3.1) for all higher degrees!
    pub fn subresultantInVar(
        allocator: Allocator,
        p: *const ExactMultiPoly,
        q: *const ExactMultiPoly,
        v: u32,
    ) Allocator.Error!ExactMultiPoly {
        if (p.isZero() or q.isZero()) return .zero;
        const dp = p.degreeIn(v);
        const dq = q.degreeIn(v);
        if (dp == 0 and dq == 0) return ExactMultiPoly.fromRat(allocator, &BigRat.one);
        if (dp == 0) return p.powU32(allocator, dq);
        if (dq == 0) return q.powU32(allocator, dp);

        // Exact closed-form Sylvester determinants for quadratic/linear pairs (zero division overhead!):
        if (dp == 1 and dq == 1) {
            var a1 = try p.coeffInVar(allocator, v, 1);
            defer a1.deinit(allocator);
            var a0 = try p.coeffInVar(allocator, v, 0);
            defer a0.deinit(allocator);
            var b1 = try q.coeffInVar(allocator, v, 1);
            defer b1.deinit(allocator);
            var b0 = try q.coeffInVar(allocator, v, 0);
            defer b0.deinit(allocator);
            var t1 = try ExactMultiPoly.mul(allocator, &a1, &b0);
            defer t1.deinit(allocator);
            var t2 = try ExactMultiPoly.mul(allocator, &a0, &b1);
            defer t2.deinit(allocator);
            return ExactMultiPoly.sub(allocator, &t1, &t2);
        }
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

            var b0_sq = try ExactMultiPoly.mul(allocator, &b0, &b0);
            defer b0_sq.deinit(allocator);
            var b1_sq = try ExactMultiPoly.mul(allocator, &b1, &b1);
            defer b1_sq.deinit(allocator);
            var b0_b1 = try ExactMultiPoly.mul(allocator, &b0, &b1);
            defer b0_b1.deinit(allocator);

            var t1 = try ExactMultiPoly.mul(allocator, &a2, &b0_sq);
            defer t1.deinit(allocator);
            var t2 = try ExactMultiPoly.mul(allocator, &a1, &b0_b1);
            defer t2.deinit(allocator);
            var t3 = try ExactMultiPoly.mul(allocator, &a0, &b1_sq);
            defer t3.deinit(allocator);

            var d1 = try ExactMultiPoly.sub(allocator, &t1, &t2);
            defer d1.deinit(allocator);
            return ExactMultiPoly.add(allocator, &d1, &t3);
        }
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

            var a2b0 = try ExactMultiPoly.mul(allocator, &a2, &b0);
            defer a2b0.deinit(allocator);
            var a0b2 = try ExactMultiPoly.mul(allocator, &a0, &b2);
            defer a0b2.deinit(allocator);
            var d20 = try ExactMultiPoly.sub(allocator, &a2b0, &a0b2);
            defer d20.deinit(allocator);

            var a2b1 = try ExactMultiPoly.mul(allocator, &a2, &b1);
            defer a2b1.deinit(allocator);
            var a1b2 = try ExactMultiPoly.mul(allocator, &a1, &b2);
            defer a1b2.deinit(allocator);
            var d21 = try ExactMultiPoly.sub(allocator, &a2b1, &a1b2);
            defer d21.deinit(allocator);

            var a1b0 = try ExactMultiPoly.mul(allocator, &a1, &b0);
            defer a1b0.deinit(allocator);
            var a0b1 = try ExactMultiPoly.mul(allocator, &a0, &b1);
            defer a0b1.deinit(allocator);
            var d10 = try ExactMultiPoly.sub(allocator, &a1b0, &a0b1);
            defer d10.deinit(allocator);

            var d20_sq = try ExactMultiPoly.mul(allocator, &d20, &d20);
            defer d20_sq.deinit(allocator);
            var cross = try ExactMultiPoly.mul(allocator, &d21, &d10);
            defer cross.deinit(allocator);
            return ExactMultiPoly.sub(allocator, &d20_sq, &cross);
        }

        // General Collins / Brown-Traub Subresultant PRS (Cohen Algorithm 3.3.1):
        var a_cur = if (dp >= dq) try p.clone(allocator) else try q.clone(allocator);
        defer a_cur.deinit(allocator);
        var b_cur = if (dp >= dq) try q.clone(allocator) else try p.clone(allocator);
        defer b_cur.deinit(allocator);

        var neg_sign = (dp < dq) and (((dp * dq) & 1) != 0);
        var g = try ExactMultiPoly.fromRat(allocator, &BigRat.one);
        defer g.deinit(allocator);
        var h = try ExactMultiPoly.fromRat(allocator, &BigRat.one);
        defer h.deinit(allocator);

        while (true) {
            const da = a_cur.degreeIn(v);
            const db = b_cur.degreeIn(v);
            const delta = da - db;
            if (((da & 1) != 0) and ((db & 1) != 0)) neg_sign = !neg_sign;

            var rem = try ExactMultiPoly.pseudoRemainderInVar(allocator, &a_cur, &b_cur, v);
            if (rem.isZero()) {
                rem.deinit(allocator);
                return .zero;
            }
            defer rem.deinit(allocator);

            // `next_b = rem / (g * h^delta)` (exact by Subresultant Theorem!):
            var h_pow = try h.powU32(allocator, delta);
            defer h_pow.deinit(allocator);
            var denom = try ExactMultiPoly.mul(allocator, &g, &h_pow);
            defer denom.deinit(allocator);
            const next_b = (try ExactMultiPoly.divExact(allocator, &rem, &denom)) orelse unreachable;

            a_cur.deinit(allocator);
            a_cur = b_cur;
            b_cur = next_b;

            const next_g = try a_cur.leadingCoeffInVar(allocator, v);
            g.deinit(allocator);
            g = next_g;

            // `next_h = g^delta / h^{delta - 1}` (unchanged if `delta == 0`, `g` if `delta == 1`):
            if (delta == 1) {
                const next_h = try g.clone(allocator);
                h.deinit(allocator);
                h = next_h;
            } else if (delta > 1) {
                var g_pow = try g.powU32(allocator, delta);
                defer g_pow.deinit(allocator);
                var h_dm1 = try h.powU32(allocator, delta - 1);
                defer h_dm1.deinit(allocator);
                const next_h = (try ExactMultiPoly.divExact(allocator, &g_pow, &h_dm1)) orelse unreachable;
                h.deinit(allocator);
                h = next_h;
            }

            if (b_cur.degreeIn(v) == 0) break;
        }

        const da_final = a_cur.degreeIn(v);
        var b_pow = try b_cur.powU32(allocator, da_final);
        defer b_pow.deinit(allocator);
        var h_pow_f = try h.powU32(allocator, da_final - 1);
        defer h_pow_f.deinit(allocator);
        var res = (try ExactMultiPoly.divExact(allocator, &b_pow, &h_pow_f)) orelse unreachable;
        if (neg_sign) {
            defer res.deinit(allocator);
            return res.scale(allocator, &BigRat.neg_one);
        }
        return res;
    }

    /// Exact multivariate discriminant `disc_v(p) = (-1)^{d(d-1)/2} * Res_v(p, dp/dv) / lc_v(p)`!
    pub fn discriminantInVar(allocator: Allocator, p: *const ExactMultiPoly, v: u32) Allocator.Error!ExactMultiPoly {
        const d = p.degreeIn(v);
        if (d <= 1) return .zero;
        if (d == 2) {
            var a = try p.coeffInVar(allocator, v, 2);
            defer a.deinit(allocator);
            var b = try p.coeffInVar(allocator, v, 1);
            defer b.deinit(allocator);
            var c = try p.coeffInVar(allocator, v, 0);
            defer c.deinit(allocator);
            var b_sq = try ExactMultiPoly.mul(allocator, &b, &b);
            defer b_sq.deinit(allocator);
            var ac = try ExactMultiPoly.mul(allocator, &a, &c);
            defer ac.deinit(allocator);
            var four = BigRat.fromSmallInt(4);
            var four_ac = try ac.scale(allocator, &four);
            defer four_ac.deinit(allocator);
            return ExactMultiPoly.sub(allocator, &b_sq, &four_ac);
        }
        var dp = try p.derivativeInVar(allocator, v);
        defer dp.deinit(allocator);
        var r = try ExactMultiPoly.subresultantInVar(allocator, p, &dp, v);
        defer r.deinit(allocator);
        if (r.isZero()) return .zero;
        var lc = try p.leadingCoeffInVar(allocator, v);
        defer lc.deinit(allocator);
        var q = (try ExactMultiPoly.divExact(allocator, &r, &lc)) orelse unreachable;
        if (((d * (d - 1) / 2) & 1) != 0) {
            defer q.deinit(allocator);
            return q.scale(allocator, &BigRat.neg_one);
        }
        return q;
    }

    /// Converts a univariate `RatPoly` in variable `var_id` into an `ExactMultiPoly`!
    pub fn fromRatPoly(allocator: Allocator, rp: *const RatPoly, var_id: u32) Allocator.Error!ExactMultiPoly {
        var out: ExactMultiPoly = .zero;
        errdefer out.deinit(allocator);
        for (rp.coeffs, 0..) |*c, deg| {
            if (c.isZero()) continue;
            if (deg == 0) {
                try out.addTerm(allocator, c, &.{});
            } else {
                const mp = [_]MonoPower{.{ .var_id = var_id, .exp = @intCast(deg) }};
                try out.addTerm(allocator, c, &mp);
            }
        }
        return out;
    }
};

pub const MultiConstraint = struct {
    poly: ExactMultiPoly,
    kind: SignKind,

    pub fn deinit(self: *MultiConstraint, allocator: Allocator) void {
        self.poly.deinit(allocator);
    }

    pub fn clone(self: *const MultiConstraint, allocator: Allocator) Allocator.Error!MultiConstraint {
        return .{ .poly = try self.poly.clone(allocator), .kind = self.kind };
    }
};

pub const MultiSolveResult = union(enum) {
    sat: []AlgebraicReal, // indexed `0..num_vars-1`
    unsat,
    unknown,

    pub fn deinit(self: *MultiSolveResult, allocator: Allocator) void {
        switch (self.*) {
            .sat => |vals| {
                for (vals) |*v| v.deinit(allocator);
                if (vals.len > 0) allocator.free(vals);
            },
            .unsat, .unknown => {},
        }
        self.* = .unknown;
    }
};

/// Solves exact univariate AND decoupled algebraic multivariate polynomial systems over `R`:
/// 1. Iteratively pins variables determined by univariate linear equalities (`a*x + b == 0`) via exact rational substitution.
/// 2. If `<= 1` active variable remains, invokes the 100% complete `solveUnivariateSystem` Tarski-Sturm engine!
/// 3. If multiple active variables remain and every active variable has a univariate defining polynomial `p_v(x_v) == 0`
///    (e.g. `x^2 == 2 /\ y^2 == 3 /\ x + y < 3.15`), enumerates the isolated algebraic root tuples (cap `64`) and
///    certifies or refutes coupled inequalities via exact arbitrary-precision `BigRat` interval refinement!
pub fn solveDecoupledAlgebraicSystem(
    allocator: Allocator,
    num_vars: usize,
    constraints_in: []const MultiConstraint,
) Allocator.Error!MultiSolveResult {
    var work: std.ArrayList(MultiConstraint) = .empty;
    defer {
        for (work.items) |*c| c.deinit(allocator);
        work.deinit(allocator);
    }
    for (constraints_in) |*c| {
        var cc = try c.clone(allocator);
        errdefer cc.deinit(allocator);
        try work.append(allocator, cc);
    }

    const pinned = try allocator.alloc(?BigRat, num_vars);
    defer {
        for (pinned) |*p| if (p.*) |*q| q.deinit();
        if (num_vars > 0) allocator.free(pinned);
    }
    @memset(pinned, null);

    // Phase 1: Fixpoint exact rational substitution from univariate linear equalities!
    var progress = true;
    while (progress) {
        progress = false;
        for (work.items) |*c| {
            // Check constant constraints immediately:
            if (c.poly.terms.items.len == 0) {
                if (!UnivariateConstraint.satisfiedBySign(c.kind, 0)) return .unsat;
                continue;
            }
            const sv = c.poly.singleVarId() catch continue;
            if (sv == null) {
                const s = c.poly.terms.items[0].coeff.sign();
                if (!UnivariateConstraint.satisfiedBySign(c.kind, s)) return .unsat;
                continue;
            }
            if (c.kind != .eq) continue;
            const vid = sv.?;
            var rp = try c.poly.toRatPoly(allocator, vid);
            defer rp.deinit(allocator);
            if (rp.degree() == 1) {
                var neg_c0 = try rp.coeffs[0].neg(allocator);
                defer neg_c0.deinit();
                var root = try BigRat.div(allocator, &neg_c0, &rp.coeffs[1]);
                if (pinned[vid]) |*prev| {
                    const same = BigRat.eql(prev, &root);
                    root.deinit();
                    if (!same) return .unsat;
                } else {
                    pinned[vid] = root;
                    for (work.items) |*wc| {
                        const subbed = try wc.poly.substituteRat(allocator, vid, &pinned[vid].?);
                        wc.poly.deinit(allocator);
                        wc.poly = subbed;
                    }
                    progress = true;
                    break;
                }
            }
        }
    }

    // Collect remaining unpinned active variables:
    var active_vars: std.ArrayList(u32) = .empty;
    defer active_vars.deinit(allocator);
    for (work.items) |*c| {
        if (c.poly.terms.items.len == 0) {
            if (!UnivariateConstraint.satisfiedBySign(c.kind, 0)) return .unsat;
            continue;
        }
        const sv = c.poly.singleVarId() catch null;
        if (sv == null) {
            // Either constant or multivariate:
            if (c.poly.terms.items.len == 1 and c.poly.terms.items[0].powers.len == 0) {
                const s = c.poly.terms.items[0].coeff.sign();
                if (!UnivariateConstraint.satisfiedBySign(c.kind, s)) return .unsat;
                continue;
            }
        }
        for (c.poly.terms.items) |t| {
            for (t.powers) |mp| {
                var seen = false;
                for (active_vars.items) |av| if (av == mp.var_id) {
                    seen = true;
                    break;
                };
                if (!seen) try active_vars.append(allocator, mp.var_id);
            }
        }
    }

    // Helper to build full `num_vars` witness from `pinned` + optional active assignments:
    const buildWitness = struct {
        fn build(
            alloc: Allocator,
            nvars: usize,
            pin: []const ?BigRat,
            act_ids: []const u32,
            act_vals: []const AlgebraicReal,
        ) Allocator.Error![]AlgebraicReal {
            const out = try alloc.alloc(AlgebraicReal, nvars);
            var built: usize = 0;
            errdefer {
                for (out[0..built]) |*ar| ar.deinit(alloc);
                if (nvars > 0) alloc.free(out);
            }
            for (0..nvars) |v| {
                var assigned = false;
                for (act_ids, 0..) |aid, idx| {
                    if (aid == v) {
                        out[v] = try act_vals[idx].clone(alloc);
                        assigned = true;
                        break;
                    }
                }
                if (!assigned) {
                    if (pin[v]) |*q| {
                        out[v] = try AlgebraicReal.fromRat(alloc, q);
                    } else {
                        out[v] = try AlgebraicReal.fromRat(alloc, &BigRat.zero);
                    }
                }
                built = v + 1;
            }
            return out;
        }
    }.build;

    // Phase 2: 0 active variables -> ALL constraints already verified satisfied!
    if (active_vars.items.len == 0) {
        return .{ .sat = try buildWitness(allocator, num_vars, pinned, &.{}, &.{}) };
    }

    // Phase 3: Exactly 1 active variable -> Complete Exact Tarski-Sturm Decision Procedure!
    if (active_vars.items.len == 1) {
        const av = active_vars.items[0];
        var uni_cons: std.ArrayList(UnivariateConstraint) = .empty;
        defer {
            for (uni_cons.items) |*uc| uc.deinit(allocator);
            uni_cons.deinit(allocator);
        }
        for (work.items) |*c| {
            var rp = try c.poly.toRatPoly(allocator, av);
            errdefer rp.deinit(allocator);
            try uni_cons.append(allocator, .{ .poly = rp, .kind = c.kind });
        }
        var ures = try solveUnivariateSystem(allocator, uni_cons.items);
        switch (ures) {
            .unsat => return .unsat,
            .sat => |*ar| {
                defer ar.deinit(allocator);
                const ids = [_]u32{av};
                const vals = [_]AlgebraicReal{ar.*};
                return .{ .sat = try buildWitness(allocator, num_vars, pinned, &ids, &vals) };
            },
        }
    }

    // Phase 4: Multiple active variables where EVERY active variable has a univariate equality `p_v(x_v) == 0`!
    const k = active_vars.items.len;
    if (k > 6) return .unknown;

    const var_roots = try allocator.alloc([]AlgebraicReal, k);
    for (var_roots) |*vr| vr.* = &.{};
    defer {
        for (var_roots) |vr| {
            for (vr) |*ar| ar.deinit(allocator);
            if (vr.len > 0) allocator.free(vr);
        }
        allocator.free(var_roots);
    }

    var total_combos: usize = 1;
    for (active_vars.items, 0..) |av, idx| {
        var uni_eq_gcd = RatPoly.zero;
        defer uni_eq_gcd.deinit(allocator);
        var has_eq = false;
        var uni_cons: std.ArrayList(UnivariateConstraint) = .empty;
        defer {
            for (uni_cons.items) |*uc| uc.deinit(allocator);
            uni_cons.deinit(allocator);
        }
        for (work.items) |*c| {
            const sv = c.poly.singleVarId() catch continue;
            if (sv == null or sv.? != av) continue;
            var rp = try c.poly.toRatPoly(allocator, av);
            errdefer rp.deinit(allocator);
            if (c.kind == .eq) {
                if (!has_eq) {
                    uni_eq_gcd = try rp.squareFree(allocator);
                    has_eq = true;
                } else {
                    const ng = try RatPoly.gcd(allocator, &uni_eq_gcd, &rp);
                    uni_eq_gcd.deinit(allocator);
                    uni_eq_gcd = ng;
                }
            }
            try uni_cons.append(allocator, .{ .poly = rp, .kind = c.kind });
        }
        if (!has_eq) return .unknown;
        if (uni_eq_gcd.isConst()) return .unsat;

        const all_r = try isolateRoots(allocator, &uni_eq_gcd);
        var filtered: std.ArrayList(AlgebraicReal) = .empty;
        errdefer {
            for (filtered.items) |*r| r.deinit(allocator);
            filtered.deinit(allocator);
        }
        defer {
            for (all_r) |*r| r.deinit(allocator);
            if (all_r.len > 0) allocator.free(all_r);
        }
        for (all_r) |*cand| {
            var ok = true;
            for (uni_cons.items) |uc| {
                const s = try cand.signOfPoly(allocator, &uc.poly);
                if (!UnivariateConstraint.satisfiedBySign(uc.kind, s)) {
                    ok = false;
                    break;
                }
            }
            if (ok) {
                var cl = try cand.clone(allocator);
                errdefer cl.deinit(allocator);
                try filtered.append(allocator, cl);
            }
        }
        if (filtered.items.len == 0) return .unsat;
        var_roots[idx] = try filtered.toOwnedSlice(allocator);
        const prod_r = @mulWithOverflow(total_combos, var_roots[idx].len);
        if (prod_r[1] != 0 or prod_r[0] > 64) return .unknown;
        total_combos = prod_r[0];
    }

    // Enumerate the `total_combos <= 64` isolated algebraic root tuples and check all remaining multivariate constraints!
    const tuple_idx = try allocator.alloc(usize, k);
    defer allocator.free(tuple_idx);
    @memset(tuple_idx, 0);

    const box = try allocator.alloc(RatInterval, num_vars);
    for (box) |*b| b.* = .{ .lo = BigRat.zero, .hi = BigRat.zero };
    defer {
        for (box) |*b| b.deinit();
        if (num_vars > 0) allocator.free(box);
    }

    var any_indeterminate = false;

    for (0..total_combos) |_| {
        // Clone current tuple's roots locally so refinement doesn't bloat shared state across tuples:
        const cur_roots = try allocator.alloc(AlgebraicReal, k);
        var cr_built: usize = 0;
        defer {
            for (cur_roots[0..cr_built]) |*ar| ar.deinit(allocator);
            allocator.free(cur_roots);
        }
        for (0..k) |idx| {
            cur_roots[idx] = try var_roots[idx][tuple_idx[idx]].clone(allocator);
            cr_built = idx + 1;
        }

        // Iteratively refine up to 48 bisections until every multivariate constraint is strictly certified or strictly refuted!
        var tuple_status: enum { sat, unsat, indeterminate } = .indeterminate;
        for (0..48) |_| {
            for (0..num_vars) |v| {
                box[v].deinit();
                box[v] = if (pinned[v]) |*q|
                    try RatInterval.exact(allocator, q)
                else
                    .{ .lo = BigRat.zero, .hi = BigRat.zero };
            }
            for (active_vars.items, 0..) |av, idx| {
                box[av].deinit();
                var lo_c = try cur_roots[idx].lo.clone(allocator);
                errdefer lo_c.deinit();
                const hi_c = try cur_roots[idx].hi.clone(allocator);
                box[av] = .{ .lo = lo_c, .hi = hi_c };
            }

            var all_certified = true;
            var any_refuted = false;
            for (work.items) |*c| {
                const sv = c.poly.singleVarId() catch null;
                if (sv != null) continue; // already checked exactly via `signOfPoly`!
                var iv = try c.poly.evalBox(allocator, box);
                defer iv.deinit();
                const cert_sat = switch (c.kind) {
                    .lt => iv.hi.isNeg(),
                    .le => !iv.hi.isPos(),
                    .gt => iv.lo.isPos(),
                    .ge => !iv.lo.isNeg(),
                    .ne => iv.lo.isPos() or iv.hi.isNeg(),
                    .eq => iv.lo.isZero() and iv.hi.isZero(),
                };
                const cert_unsat = switch (c.kind) {
                    .lt => !iv.lo.isNeg(),
                    .le => iv.lo.isPos(),
                    .gt => !iv.hi.isPos(),
                    .ge => iv.hi.isNeg(),
                    .ne => iv.lo.isZero() and iv.hi.isZero(),
                    .eq => iv.lo.isPos() or iv.hi.isNeg(),
                };
                if (cert_unsat) {
                    any_refuted = true;
                    break;
                }
                if (!cert_sat) all_certified = false;
            }
            if (any_refuted) {
                tuple_status = .unsat;
                break;
            }
            if (all_certified) {
                tuple_status = .sat;
                break;
            }
            var any_nonrat = false;
            for (cur_roots) |*ar| {
                if (!ar.isRational()) {
                    try ar.refineOnce(allocator);
                    any_nonrat = true;
                }
            }
            if (!any_nonrat) break;
        }

        if (tuple_status == .sat) {
            return .{ .sat = try buildWitness(allocator, num_vars, pinned, active_vars.items, cur_roots) };
        }
        if (tuple_status == .indeterminate) any_indeterminate = true;

        // Advance odometer `tuple_idx`:
        var pos: usize = k;
        while (pos > 0) {
            pos -= 1;
            tuple_idx[pos] += 1;
            if (tuple_idx[pos] < var_roots[pos].len) break;
            tuple_idx[pos] = 0;
        }
    }

    if (any_indeterminate) return .unknown;
    return .unsat;
}

// ===========================================================================
// Phase 20 (`v1.10.0`): Exact Multivariate Subresultant-PRS CAD Projection,
// Exact `AlgebraicReal` Polynomial Sign Determination & 2D–4D Certified Solver
// ===========================================================================

pub const CadConfig = struct {
    max_vars: usize = 4,
    max_proj_terms: usize = 256,
    max_proj_polys: usize = 64,
    max_cells: usize = 4096,
    max_refine_steps: u32 = 96,
};

fn appendUniqueProjPoly(
    allocator: Allocator,
    out: *std.ArrayList(ExactMultiPoly),
    cand: *const ExactMultiPoly,
    max_terms: usize,
    max_polys: usize,
) Allocator.Error!bool {
    if (cand.isZero() or cand.isConstant() != null) return true;
    if (cand.terms.items.len > max_terms) return false;

    // Factor out any common variable monomial powers `v^e` (`e >= 1`) dividing ALL terms of `cand`,
    // splitting into linear `v` + reduced cofactor to prevent projection degree blowup!
    var common_vars: [16]u32 = undefined;
    var common_exps: [16]u32 = undefined;
    var n_common: usize = 0;
    const first_pows = cand.terms.items[0].powers;
    for (first_pows) |mp| {
        if (n_common >= common_vars.len) break;
        var min_e: u32 = mp.exp;
        for (cand.terms.items[1..]) |t| {
            var found_e: u32 = 0;
            for (t.powers) |tp| {
                if (tp.var_id == mp.var_id) {
                    found_e = tp.exp;
                    break;
                }
            }
            if (found_e < min_e) min_e = found_e;
            if (min_e == 0) break;
        }
        if (min_e > 0) {
            common_vars[n_common] = mp.var_id;
            common_exps[n_common] = min_e;
            n_common += 1;
        }
    }

    var reduced: ExactMultiPoly = .zero;
    defer reduced.deinit(allocator);
    if (n_common > 0) {
        // Append each linear factor `v` first:
        for (0..n_common) |ci| {
            var vp = try ExactMultiPoly.fromVar(allocator, common_vars[ci]);
            defer vp.deinit(allocator);
            var dup = false;
            for (out.items) |*ex| {
                if (ExactMultiPoly.eql(ex, &vp)) {
                    dup = true;
                    break;
                }
            }
            if (!dup) {
                if (out.items.len >= max_polys) return false;
                var cl = try vp.clone(allocator);
                errdefer cl.deinit(allocator);
                try out.append(allocator, cl);
            }
        }
        var pbuf: std.ArrayList(MonoPower) = .empty;
        defer pbuf.deinit(allocator);
        for (cand.terms.items) |*t| {
            pbuf.clearRetainingCapacity();
            for (t.powers) |mp| {
                var sub_e: u32 = 0;
                for (0..n_common) |ci| {
                    if (common_vars[ci] == mp.var_id) {
                        sub_e = common_exps[ci];
                        break;
                    }
                }
                if (mp.exp > sub_e) {
                    try pbuf.append(allocator, .{ .var_id = mp.var_id, .exp = mp.exp - sub_e });
                }
            }
            try reduced.addTerm(allocator, &t.coeff, pbuf.items);
        }
    }
    const target: *const ExactMultiPoly = if (n_common > 0) &reduced else cand;
    if (target.isZero() or target.isConstant() != null) return true;
    if (target.terms.items.len > max_terms) return false;

    var norm = try target.primitiveNormalize(allocator, true);
    errdefer norm.deinit(allocator);
    if (norm.isZero() or norm.isConstant() != null) {
        norm.deinit(allocator);
        return true;
    }
    for (out.items) |*existing| {
        if (ExactMultiPoly.eql(existing, &norm)) {
            norm.deinit(allocator);
            return true;
        }
    }
    if (out.items.len >= max_polys) {
        norm.deinit(allocator);
        return false;
    }
    try out.append(allocator, norm);
    return true;
}

/// Split repeated/shared factors before projection. The exact identities
/// p = g*(p/g), q = g*(q/g) preserve the union of zero sets; only multiplicity
/// is discarded. Restart projection on the smaller squarefree/coprime basis.
fn projectSplitBasis(
    allocator: Allocator,
    polys: []const ExactMultiPoly,
    i: usize,
    j: ?usize,
    factor: *const ExactMultiPoly,
    elim_var: u32,
    max_terms: usize,
    max_polys: usize,
) Allocator.Error!?[]ExactMultiPoly {
    var basis: std.ArrayList(ExactMultiPoly) = .empty;
    defer {
        for (basis.items) |*b| b.deinit(allocator);
        basis.deinit(allocator);
    }
    var qi = (try ExactMultiPoly.divExact(allocator, &polys[i], factor)) orelse return null;
    defer qi.deinit(allocator);
    if (factor.degreeIn(elim_var) == 0) return null;
    if (j == null and qi.degreeIn(elim_var) == 0) return null;
    for (polys, 0..) |*poly, k| {
        if (k == i or (j != null and k == j.?)) continue;
        if (!(try appendUniqueProjPoly(allocator, &basis, poly, max_terms, max_polys))) return null;
    }
    if (!(try appendUniqueProjPoly(allocator, &basis, factor, max_terms, max_polys))) return null;
    if (!(try appendUniqueProjPoly(allocator, &basis, &qi, max_terms, max_polys))) return null;
    if (j) |jj| {
        var qj = (try ExactMultiPoly.divExact(allocator, &polys[jj], factor)) orelse return null;
        defer qj.deinit(allocator);
        if (!(try appendUniqueProjPoly(allocator, &basis, &qj, max_terms, max_polys))) return null;
    }
    return projectExactCad(allocator, basis.items, elim_var, max_terms, max_polys);
}

/// Exact coefficient/discriminant/resultant (McCallum) CAD projection.
/// Splits repeated/shared factors by exact primitive PRS GCD before using
/// discriminants/resultants. Nullification during lifting disables UNSAT,
/// but never prevents exact SAT certification. Returns `null` on budget exhaustion.
pub fn projectExactCad(
    allocator: Allocator,
    polys: []const ExactMultiPoly,
    elim_var: u32,
    max_terms: usize,
    max_polys: usize,
) Allocator.Error!?[]ExactMultiPoly {
    var out: std.ArrayList(ExactMultiPoly) = .empty;
    errdefer {
        for (out.items) |*p| p.deinit(allocator);
        out.deinit(allocator);
    }

    for (polys, 0..) |*p, pi| {
        const dp = p.degreeIn(elim_var);
        if (dp == 0) {
            if (!(try appendUniqueProjPoly(allocator, &out, p, max_terms, max_polys))) {
                for (out.items) |*q| q.deinit(allocator);
                out.deinit(allocator);
                return null;
            }
            continue;
        }
        // Project degree-drop coefficients until a nonzero constant guarantees
        // non-nullification. Lower coefficients need no extra projection there.
        var d_cur: u32 = dp + 1;
        while (d_cur > 0) {
            d_cur -= 1;
            var cf = try p.coeffInVar(allocator, elim_var, d_cur);
            defer cf.deinit(allocator);
            if (cf.isZero()) continue;
            if (cf.isConstant() != null) break;
            if (!(try appendUniqueProjPoly(allocator, &out, &cf, max_terms, max_polys))) {
                for (out.items) |*q| q.deinit(allocator);
                out.deinit(allocator);
                return null;
            }
        }
        if (dp >= 2) {
            var disc = try ExactMultiPoly.discriminantInVar(allocator, p, elim_var);
            defer disc.deinit(allocator);
            if (disc.isZero()) {
                var deriv = try p.derivativeInVar(allocator, elim_var);
                defer deriv.deinit(allocator);
                var factor = try ExactMultiPoly.gcd(allocator, p, &deriv);
                defer factor.deinit(allocator);
                for (out.items) |*q| q.deinit(allocator);
                out.deinit(allocator);
                out = .empty;
                return projectSplitBasis(allocator, polys, pi, null, &factor, elim_var, max_terms, max_polys);
            }
            if (!(try appendUniqueProjPoly(allocator, &out, &disc, max_terms, max_polys))) {
                for (out.items) |*q| q.deinit(allocator);
                out.deinit(allocator);
                return null;
            }
        }
    }

    for (0..polys.len) |i| {
        if (polys[i].degreeIn(elim_var) == 0) continue;
        for (i + 1..polys.len) |j| {
            if (polys[j].degreeIn(elim_var) == 0) continue;
            var res = try ExactMultiPoly.subresultantInVar(allocator, &polys[i], &polys[j], elim_var);
            defer res.deinit(allocator);
            if (res.isZero()) {
                var factor = try ExactMultiPoly.gcd(allocator, &polys[i], &polys[j]);
                defer factor.deinit(allocator);
                for (out.items) |*q| q.deinit(allocator);
                out.deinit(allocator);
                out = .empty;
                return projectSplitBasis(allocator, polys, i, j, &factor, elim_var, max_terms, max_polys);
            }
            if (!(try appendUniqueProjPoly(allocator, &out, &res, max_terms, max_polys))) {
                for (out.items) |*q| q.deinit(allocator);
                out.deinit(allocator);
                return null;
            }
        }
    }

    return try out.toOwnedSlice(allocator);
}

/// 100% Exact Sign Determination (`-1`, `0`, `+1`) of a multivariate polynomial `poly` at an
/// `AlgebraicReal` point `vals` (indexed by `var_id`), NEVER using `f64` certification!
/// Uses exact rational substitution, univariate `AlgebraicReal.signOfPoly`, and iterated
/// Subresultant Norm Polynomial + exact Cauchy nonzero-root separation for multi-irrational tuples.
/// Returns `null` only if the refinement/term budget is exceeded.
pub fn evalExactSignAlgebraic(
    allocator: Allocator,
    poly: *const ExactMultiPoly,
    vals: []AlgebraicReal,
    max_refine_steps: u32,
) Allocator.Error!?i2 {
    if (poly.isZero()) return 0;
    if (poly.isConstant()) |c| return c.sign();

    // Step 1: Substitute all rational coordinates immediately via exact `substituteRat`!
    var reduced = try poly.clone(allocator);
    defer reduced.deinit(allocator);

    var irrat_vars: std.ArrayList(u32) = .empty;
    defer irrat_vars.deinit(allocator);

    for (poly.terms.items) |t| {
        for (t.powers) |mp| {
            if (mp.var_id >= vals.len) return null;
            if (vals[mp.var_id].isRational()) continue;
            var seen = false;
            for (irrat_vars.items) |iv| if (iv == mp.var_id) {
                seen = true;
                break;
            };
            if (!seen) try irrat_vars.append(allocator, mp.var_id);
        }
    }
    for (0..vals.len) |vid| {
        if (vals[vid].isRational() and reduced.degreeIn(@intCast(vid)) > 0) {
            const next = try reduced.substituteRat(allocator, @intCast(vid), &vals[vid].lo);
            reduced.deinit(allocator);
            reduced = next;
        }
    }

    if (reduced.isZero()) return 0;
    if (reduced.isConstant()) |c| return c.sign();

    // Recompute remaining active irrational variables in `reduced`:
    irrat_vars.clearRetainingCapacity();
    for (reduced.terms.items) |t| {
        for (t.powers) |mp| {
            var seen = false;
            for (irrat_vars.items) |iv| if (iv == mp.var_id) {
                seen = true;
                break;
            };
            if (!seen) try irrat_vars.append(allocator, mp.var_id);
        }
    }
    if (irrat_vars.items.len == 0) {
        return if (reduced.isConstant()) |c| c.sign() else 0;
    }

    // Step 2: Single remaining irrational variable -> exact univariate `AlgebraicReal.signOfPoly`!
    if (irrat_vars.items.len == 1) {
        const vid = irrat_vars.items[0];
        var rp = try reduced.toRatPoly(allocator, vid);
        defer rp.deinit(allocator);
        return try vals[vid].signOfPoly(allocator, &rp);
    }

    // Step 3: Multiple irrational variables -> fast exact `RatInterval` box separation first!
    const box = try allocator.alloc(RatInterval, vals.len);
    for (box) |*b| b.* = .{ .lo = BigRat.zero, .hi = BigRat.zero };
    defer {
        for (box) |*b| b.deinit();
        if (vals.len > 0) allocator.free(box);
    }

    for (0..4) |_| {
        for (irrat_vars.items) |vid| {
            box[vid].deinit();
            var lo_c = try vals[vid].lo.clone(allocator);
            errdefer lo_c.deinit();
            const hi_c = try vals[vid].hi.clone(allocator);
            box[vid] = .{ .lo = lo_c, .hi = hi_c };
        }
        var ev = try reduced.evalBox(allocator, box);
        defer ev.deinit();
        if (ev.lo.isPos()) return 1;
        if (ev.hi.isNeg()) return -1;
        for (irrat_vars.items) |vid| try vals[vid].refineOnce(allocator);
    }

    // Step 4: Exact zero vs nonzero separation via Iterated Subresultant Norm Polynomial!
    // Build `R(z, x) = z - reduced(x)` and eliminate every irrational `x_i` using its exact defining `min_poly`:
    const z_var: u32 = @intCast(vals.len);
    var z_poly = try ExactMultiPoly.fromVar(allocator, z_var);
    defer z_poly.deinit(allocator);
    var norm_r = try ExactMultiPoly.sub(allocator, &z_poly, &reduced);
    defer norm_r.deinit(allocator);

    for (irrat_vars.items) |vid| {
        if (norm_r.degreeIn(vid) == 0) continue;
        var mv = try ExactMultiPoly.fromRatPoly(allocator, &vals[vid].poly, vid);
        defer mv.deinit(allocator);
        const next_r = try ExactMultiPoly.subresultantInVar(allocator, &norm_r, &mv, vid);
        norm_r.deinit(allocator);
        norm_r = next_r;
        const prim = try norm_r.primitiveNormalize(allocator, true);
        norm_r.deinit(allocator);
        norm_r = prim;
        if (norm_r.terms.items.len > 512) return null;
    }

    // A zero elimination polynomial carries no information about the value.
    if (norm_r.isZero()) return null;
    var norm_uni = try norm_r.toRatPoly(allocator, z_var);
    defer norm_uni.deinit(allocator);
    if (norm_uni.isZero()) return null;

    // Factor `norm_uni(z) = z^e * M(z)` where `M(0) != 0`:
    var zero_mult: usize = 0;
    while (zero_mult < norm_uni.coeffs.len and norm_uni.coeffs[zero_mult].isZero()) : (zero_mult += 1) {}
    const m_len = norm_uni.coeffs.len - zero_mult;
    if (m_len == 0) return null;
    if (zero_mult > 0 and m_len == 1) {
        // `N(z) = c * z^e` -> `0` is the ONLY root -> `reduced(vals) == 0` with 100% certainty!
        return 0;
    }

    // Compute exact separation lower bound `sep_lo = 1 / cauchyBound(M_rev)` on ALL nonzero roots of `N(z)`:
    var sep_lo: ?BigRat = null;
    defer if (sep_lo) |*sl| sl.deinit();
    if (zero_mult > 0 and m_len >= 2) {
        const rev_raw = try allocator.alloc(BigRat, m_len);
        var built: usize = 0;
        var rev_owned = true;
        errdefer if (rev_owned) {
            for (rev_raw[0..built]) |*c| c.deinit();
            allocator.free(rev_raw);
        };
        for (0..m_len) |i| {
            rev_raw[i] = try norm_uni.coeffs[norm_uni.coeffs.len - 1 - i].clone(allocator);
            built = i + 1;
        }
        rev_owned = false;
        var m_rev = try RatPoly.fromOwnedTrimmed(allocator, rev_raw);
        defer m_rev.deinit(allocator);
        var b_rev = try m_rev.cauchyBound(allocator);
        defer b_rev.deinit();
        if (b_rev.isPos()) {
            sep_lo = try b_rev.inv(allocator);
        }
    }

    var neg_sep: ?BigRat = if (sep_lo) |*sl| try sl.neg(allocator) else null;
    defer if (neg_sep) |*ns| ns.deinit();

    // Refine isolating intervals of the irrational coordinates until certified `+1`, `-1`, or exact `0`!
    var step: u32 = 0;
    while (step < max_refine_steps) : (step += 1) {
        for (irrat_vars.items) |vid| {
            box[vid].deinit();
            var lo_c = try vals[vid].lo.clone(allocator);
            errdefer lo_c.deinit();
            const hi_c = try vals[vid].hi.clone(allocator);
            box[vid] = .{ .lo = lo_c, .hi = hi_c };
        }
        var ev = try reduced.evalBox(allocator, box);
        defer ev.deinit();
        if (ev.lo.isPos()) return 1;
        if (ev.hi.isNeg()) return -1;
        if (sep_lo) |*sl| {
            if ((try BigRat.order(allocator, &ev.hi, sl)) == .lt and
                (try BigRat.order(allocator, &ev.lo, &neg_sep.?)) == .gt)
            {
                // Strictly inside `(-sep_lo, +sep_lo)` while every nonzero root has `|z| >= sep_lo` => EXACT `0`!
                return 0;
            }
        }
        for (irrat_vars.items) |vid| try vals[vid].refineOnce(allocator);
    }
    return null;
}

/// Independently verifies that `witness` (exact `AlgebraicReal` per variable) satisfies EVERY constraint in `constraints`!
pub fn verifyExactMultiWitness(
    allocator: Allocator,
    constraints: []const MultiConstraint,
    witness: []AlgebraicReal,
    max_refine_steps: u32,
) Allocator.Error!bool {
    for (constraints) |*c| {
        const s = (try evalExactSignAlgebraic(allocator, &c.poly, witness, max_refine_steps)) orelse return false;
        if (!UnivariateConstraint.satisfiedBySign(c.kind, s)) return false;
    }
    return true;
}

/// Picks a simple exact rational strictly inside `(lo, hi)` (prefers an integer when available to keep denominators `1`!).
fn pickSimpleRationalBetween(allocator: Allocator, lo: *const BigRat, hi: *const BigRat) Allocator.Error!BigRat {
    var fl = try lo.floor(allocator);
    defer fl.deinit();
    var cand_int = try BigInt.add(allocator, &fl, &BigInt.one);
    defer cand_int.deinit();
    var cand_rat = BigRat{ .num = try cand_int.clone(allocator), .den = BigInt.one };
    errdefer cand_rat.deinit();
    if ((try BigRat.order(allocator, &cand_rat, hi)) == .lt) {
        return cand_rat;
    }
    cand_rat.deinit();
    var sum = try BigRat.add(allocator, lo, hi);
    defer sum.deinit();
    var two = BigRat.fromSmallInt(2);
    return BigRat.div(allocator, &sum, &two);
}

/// Deduplicates & sorts isolated `AlgebraicReal` roots, returning exact rational sector samples FIRST
/// followed by exact section roots (`AlgebraicReal`) for fast SAT witness discovery + complete UNSAT traversal!
fn buildCadSamplePoints(allocator: Allocator, raw_roots: *std.ArrayList(AlgebraicReal)) Allocator.Error![]AlgebraicReal {
    var unique: std.ArrayList(AlgebraicReal) = .empty;
    defer {
        for (unique.items) |*r| r.deinit(allocator);
        unique.deinit(allocator);
    }

    for (raw_roots.items) |*cand| {
        var insert_pos: usize = unique.items.len;
        var dup = false;
        for (unique.items, 0..) |*ex, idx| {
            const ord = try AlgebraicReal.compare(allocator, cand, ex);
            if (ord == .eq) {
                dup = true;
                break;
            }
            if (ord == .lt) {
                insert_pos = idx;
                break;
            }
        }
        if (!dup) {
            var cl = try cand.clone(allocator);
            errdefer cl.deinit(allocator);
            try unique.insert(allocator, insert_pos, cl);
        }
    }

    var samples: std.ArrayList(AlgebraicReal) = .empty;
    errdefer {
        for (samples.items) |*s| s.deinit(allocator);
        samples.deinit(allocator);
    }

    if (unique.items.len == 0) {
        {
            var zr = try AlgebraicReal.fromRat(allocator, &BigRat.zero);
            errdefer zr.deinit(allocator);
            try samples.append(allocator, zr);
        }
        return try samples.toOwnedSlice(allocator);
    }

    // 1. Rational sector sample points FIRST (prefer simple integers whenever possible!):
    {
        var lo_fl = try unique.items[0].lo.floor(allocator);
        defer lo_fl.deinit();
        var below_i = try BigInt.sub(allocator, &lo_fl, &BigInt.one);
        defer below_i.deinit();
        var below_r = BigRat{ .num = try below_i.clone(allocator), .den = BigInt.one };
        defer below_r.deinit();
        var br = try AlgebraicReal.fromRat(allocator, &below_r);
        errdefer br.deinit(allocator);
        try samples.append(allocator, br);
    }
    for (0..unique.items.len - 1) |i| {
        while ((try BigRat.order(allocator, &unique.items[i].hi, &unique.items[i + 1].lo)) != .lt) {
            if (!unique.items[i].isRational()) try unique.items[i].refineOnce(allocator);
            if (!unique.items[i + 1].isRational()) try unique.items[i + 1].refineOnce(allocator);
        }
        var mid = try pickSimpleRationalBetween(allocator, &unique.items[i].hi, &unique.items[i + 1].lo);
        defer mid.deinit();
        var mr = try AlgebraicReal.fromRat(allocator, &mid);
        errdefer mr.deinit(allocator);
        try samples.append(allocator, mr);
    }
    {
        var hi_cl = try unique.items[unique.items.len - 1].hi.ceil(allocator);
        defer hi_cl.deinit();
        var above_i = try BigInt.add(allocator, &hi_cl, &BigInt.one);
        defer above_i.deinit();
        var above_r = BigRat{ .num = try above_i.clone(allocator), .den = BigInt.one };
        defer above_r.deinit();
        var ar = try AlgebraicReal.fromRat(allocator, &above_r);
        errdefer ar.deinit(allocator);
        try samples.append(allocator, ar);
    }

    // 2. Exact rational section roots before irrational section roots:
    for (unique.items) |*r| {
        if (r.isRational()) {
            var cl = try r.clone(allocator);
            errdefer cl.deinit(allocator);
            try samples.append(allocator, cl);
        }
    }
    for (unique.items) |*r| {
        if (!r.isRational()) {
            var cl = try r.clone(allocator);
            errdefer cl.deinit(allocator);
            try samples.append(allocator, cl);
        }
    }

    return try samples.toOwnedSlice(allocator);
}

const CadLiftCtx = struct {
    allocator: Allocator,
    num_vars: usize,
    var_order: []const u32, // `var_order[0]` is base level; `var_order[k-1]` is top level (eliminated first)
    proj_levels: []const []ExactMultiPoly, // `proj_levels[l]` has polynomials in `var_order[0..=l]`
    level_cons: []const []const usize, // constraint indices whose max level == `l`
    constraints: []const MultiConstraint,
    cfg: CadConfig,
    assigned: []AlgebraicReal,
    assigned_mask: []bool,
    cells_visited: usize = 0,
    incomplete: bool = false,

    fn checkConstraintsAtLevel(self: *CadLiftCtx, level: usize) Allocator.Error!bool {
        for (self.level_cons[level]) |ci| {
            const c = &self.constraints[ci];
            const s = (try evalExactSignAlgebraic(self.allocator, &c.poly, self.assigned, self.cfg.max_refine_steps)) orelse {
                self.incomplete = true;
                return false;
            };
            if (!UnivariateConstraint.satisfiedBySign(c.kind, s)) return false;
        }
        return true;
    }

    fn lift(self: *CadLiftCtx, level: usize) Allocator.Error!bool {
        const cur_v = self.var_order[level];
        const polys = self.proj_levels[level];

        var raw_roots: std.ArrayList(AlgebraicReal) = .empty;
        defer {
            for (raw_roots.items) |*r| r.deinit(self.allocator);
            raw_roots.deinit(self.allocator);
        }

        // Check if all previously assigned coordinates `var_order[0..level]` are rational:
        var all_prev_rat = true;
        for (0..level) |pl| {
            if (!self.assigned[self.var_order[pl]].isRational()) {
                all_prev_rat = false;
                break;
            }
        }

        if (all_prev_rat) {
            for (polys) |*p| {
                if (p.degreeIn(cur_v) == 0) continue;
                var sub = try p.clone(self.allocator);
                defer sub.deinit(self.allocator);
                for (0..level) |pl| {
                    const pv = self.var_order[pl];
                    if (sub.degreeIn(pv) > 0) {
                        const nxt = try sub.substituteRat(self.allocator, pv, &self.assigned[pv].lo);
                        sub.deinit(self.allocator);
                        sub = nxt;
                    }
                }
                if (sub.isZero()) {
                    self.incomplete = true; // nullification: no delineability claim
                    continue;
                }
                if (sub.degreeIn(cur_v) == 0) continue;
                var rp = try sub.toRatPoly(self.allocator, cur_v);
                defer rp.deinit(self.allocator);
                const rts = try isolateRoots(self.allocator, &rp);
                defer {
                    for (rts) |*r| r.deinit(self.allocator);
                    if (rts.len > 0) self.allocator.free(rts);
                }
                for (rts) |*r| {
                    var cl = try r.clone(self.allocator);
                    errdefer cl.deinit(self.allocator);
                    try raw_roots.append(self.allocator, cl);
                }
            }
        } else {
            // Exact algebraic lifting over irrational coordinates via truncated Subresultant elimination!
            for (polys) |*p| {
                const max_d = p.degreeIn(cur_v);
                if (max_d == 0) continue;

                // First substitute all rational previous coordinates:
                var sub = try p.clone(self.allocator);
                defer sub.deinit(self.allocator);
                for (0..level) |pl| {
                    const pv = self.var_order[pl];
                    if (self.assigned[pv].isRational() and sub.degreeIn(pv) > 0) {
                        const nxt = try sub.substituteRat(self.allocator, pv, &self.assigned[pv].lo);
                        sub.deinit(self.allocator);
                        sub = nxt;
                    }
                }
                if (sub.isZero()) {
                    self.incomplete = true; // nullification: no delineability claim
                    continue;
                }
                if (sub.degreeIn(cur_v) == 0) continue;

                // Find exact highest degree `eff_d` in `cur_v` whose coefficient does NOT vanish at `assigned`:
                var eff_d: u32 = sub.degreeIn(cur_v);
                var found_nonzero = false;
                while (true) {
                    var cf = try sub.coeffInVar(self.allocator, cur_v, eff_d);
                    defer cf.deinit(self.allocator);
                    const cs = (try evalExactSignAlgebraic(self.allocator, &cf, self.assigned, self.cfg.max_refine_steps)) orelse {
                        self.incomplete = true;
                        return false;
                    };
                    if (cs != 0) {
                        found_nonzero = true;
                        break;
                    }
                    if (eff_d == 0) break;
                    eff_d -= 1;
                }
                if (!found_nonzero) {
                    self.incomplete = true; // nullification over an algebraic base cell
                    continue;
                }
                if (eff_d == 0) continue;

                // Build truncated polynomial containing only degrees `0..=eff_d` in `cur_v`:
                var trunc: ExactMultiPoly = .zero;
                defer trunc.deinit(self.allocator);
                for (sub.terms.items) |*t| {
                    var dv: u32 = 0;
                    for (t.powers) |mp| if (mp.var_id == cur_v) {
                        dv = mp.exp;
                        break;
                    };
                    if (dv <= eff_d) {
                        try trunc.addTerm(self.allocator, &t.coeff, t.powers);
                    }
                }

                // Eliminate each active irrational coordinate `pv` using its exact `min_poly`:
                var elim = try trunc.clone(self.allocator);
                defer elim.deinit(self.allocator);
                for (0..level) |pl| {
                    const pv = self.var_order[pl];
                    if (self.assigned[pv].isRational() or elim.degreeIn(pv) == 0) continue;
                    var mv = try ExactMultiPoly.fromRatPoly(self.allocator, &self.assigned[pv].poly, pv);
                    defer mv.deinit(self.allocator);
                    const nxt = try ExactMultiPoly.subresultantInVar(self.allocator, &elim, &mv, pv);
                    elim.deinit(self.allocator);
                    elim = nxt;
                    const prim = try elim.primitiveNormalize(self.allocator, true);
                    elim.deinit(self.allocator);
                    elim = prim;
                    if (elim.terms.items.len > self.cfg.max_proj_terms * 2) {
                        self.incomplete = true;
                        return false;
                    }
                }
                if (elim.isZero() or elim.degreeIn(cur_v) == 0) {
                    // Conjugate nullification when `eff_d >= 1`: mark incomplete so we NEVER falsely claim UNSAT!
                    self.incomplete = true;
                    continue;
                }
                var rp = try elim.toRatPoly(self.allocator, cur_v);
                defer rp.deinit(self.allocator);
                const rts = try isolateRoots(self.allocator, &rp);
                defer {
                    for (rts) |*r| r.deinit(self.allocator);
                    if (rts.len > 0) self.allocator.free(rts);
                }
                for (rts) |*r| {
                    var cl = try r.clone(self.allocator);
                    errdefer cl.deinit(self.allocator);
                    try raw_roots.append(self.allocator, cl);
                }
            }
        }

        const samples = try buildCadSamplePoints(self.allocator, &raw_roots);
        defer {
            for (samples) |*s| s.deinit(self.allocator);
            if (samples.len > 0) self.allocator.free(samples);
        }

        for (samples) |*samp| {
            self.cells_visited += 1;
            if (self.cells_visited > self.cfg.max_cells) {
                self.incomplete = true;
                return false;
            }
            self.assigned[cur_v].deinit(self.allocator);
            self.assigned[cur_v] = try samp.clone(self.allocator);
            self.assigned_mask[cur_v] = true;

            if (!(try self.checkConstraintsAtLevel(level))) continue;
            if (level + 1 == self.var_order.len) {
                return true;
            }
            if (try self.lift(level + 1)) return true;
        }
        self.assigned_mask[cur_v] = false;
        return false;
    }
};

/// Exact Multivariate Subresultant-PRS + Sturm CAD Decision Procedure (`QF_NRA`, 1D–4D)!
/// - Fast-paths 0D, 1D, and decoupled algebraic systems via `solveDecoupledAlgebraicSystem`.
/// - Eliminates linear equalities `a*v + b == 0` exactly in `Q[x]`.
/// - Computes exact Collins-Hong/McCallum Subresultant-PRS CAD projection pyramid.
/// - Lifts over rational sectors & exact `AlgebraicReal` sections with early constraint pruning.
/// - Independently verifies EVERY `.sat` witness via 100% exact `BigRat` / `AlgebraicReal` arithmetic
///   (`verifyExactMultiWitness` — ZERO `f64` certification!).
/// - Returns `.unsat` ONLY when the entire exact CAD decomposition is exhausted with zero budget bailout!
pub fn solveMultivariateAlgebraicSystem(
    allocator: Allocator,
    num_vars: usize,
    constraints_in: []const MultiConstraint,
    cfg: CadConfig,
) Allocator.Error!MultiSolveResult {
    // Tier 0: Fast path for 0D, 1D, and decoupled univariate-defining systems!
    {
        var dec = try solveDecoupledAlgebraicSystem(allocator, num_vars, constraints_in);
        errdefer dec.deinit(allocator);
        if (dec != .unknown) {
            if (dec == .sat) {
                if (!(try verifyExactMultiWitness(allocator, constraints_in, dec.sat, cfg.max_refine_steps))) {
                    dec.deinit(allocator);
                } else {
                    return dec;
                }
            } else {
                return dec;
            }
        }
    }

    var work: std.ArrayList(MultiConstraint) = .empty;
    defer {
        for (work.items) |*c| c.deinit(allocator);
        work.deinit(allocator);
    }
    for (constraints_in) |*c| {
        var norm_p = try c.poly.primitiveNormalize(allocator, false);
        errdefer norm_p.deinit(allocator);
        try work.append(allocator, .{ .poly = norm_p, .kind = c.kind });
    }

    // Phase 1: Exact univariate rational equality substitution (`a*v + b == 0`)!
    const pinned = try allocator.alloc(?BigRat, num_vars);
    defer {
        for (pinned) |*p| if (p.*) |*q| q.deinit();
        if (num_vars > 0) allocator.free(pinned);
    }
    @memset(pinned, null);

    var progress = true;
    while (progress) {
        progress = false;
        for (work.items) |*c| {
            if (c.poly.isZero()) {
                if (!UnivariateConstraint.satisfiedBySign(c.kind, 0)) return .unsat;
                continue;
            }
            if (c.poly.isConstant()) |cc| {
                if (!UnivariateConstraint.satisfiedBySign(c.kind, cc.sign())) return .unsat;
                continue;
            }
            if (c.kind != .eq) continue;
            const sv = c.poly.singleVarId() catch continue;
            if (sv) |vid| {
                var rp = try c.poly.toRatPoly(allocator, vid);
                defer rp.deinit(allocator);
                if (rp.degree() == 1) {
                    var neg_c0 = try rp.coeffs[0].neg(allocator);
                    defer neg_c0.deinit();
                    var root = try BigRat.div(allocator, &neg_c0, &rp.coeffs[1]);
                    if (pinned[vid]) |*prev| {
                        const same = BigRat.eql(prev, &root);
                        root.deinit();
                        if (!same) return .unsat;
                    } else {
                        pinned[vid] = root;
                        for (work.items) |*wc| {
                            const subbed = try wc.poly.substituteRat(allocator, vid, &pinned[vid].?);
                            wc.poly.deinit(allocator);
                            wc.poly = subbed;
                        }
                        progress = true;
                        break;
                    }
                }
            }
        }
    }

    // Collect active variables & compute `(max_deg, occurrences)` for smart CAD elimination ordering!
    var active_vars: std.ArrayList(u32) = .empty;
    defer active_vars.deinit(allocator);
    for (work.items) |*c| {
        if (c.poly.isZero()) {
            if (!UnivariateConstraint.satisfiedBySign(c.kind, 0)) return .unsat;
            continue;
        }
        if (c.poly.isConstant()) |cc| {
            if (!UnivariateConstraint.satisfiedBySign(c.kind, cc.sign())) return .unsat;
            continue;
        }
        for (c.poly.terms.items) |t| {
            for (t.powers) |mp| {
                var seen = false;
                for (active_vars.items) |av| if (av == mp.var_id) {
                    seen = true;
                    break;
                };
                if (!seen) try active_vars.append(allocator, mp.var_id);
            }
        }
    }

    const k = active_vars.items.len;
    if (k == 0) {
        const out = try allocator.alloc(AlgebraicReal, num_vars);
        var built: usize = 0;
        errdefer {
            for (out[0..built]) |*ar| ar.deinit(allocator);
            if (num_vars > 0) allocator.free(out);
        }
        for (0..num_vars) |v| {
            out[v] = if (pinned[v]) |*q| try AlgebraicReal.fromRat(allocator, q) else try AlgebraicReal.fromRat(allocator, &BigRat.zero);
            built = v + 1;
        }
        if (!(try verifyExactMultiWitness(allocator, constraints_in, out, cfg.max_refine_steps))) {
            for (out) |*ar| ar.deinit(allocator);
            if (num_vars > 0) allocator.free(out);
            return .unknown;
        }
        return .{ .sat = out };
    }
    if (k > cfg.max_vars) return .unknown;

    // Order `var_order[0..k]` so `var_order[k-1]` (eliminated FIRST) has the LOWEST max degree & fewest occurrences!
    const VarScore = struct { v: u32, max_deg: u32, occ: usize };
    const scores = try allocator.alloc(VarScore, k);
    defer allocator.free(scores);
    for (active_vars.items, 0..) |av, i| {
        var md: u32 = 0;
        var occ: usize = 0;
        for (work.items) |*c| {
            const d = c.poly.degreeIn(av);
            if (d > 0) {
                occ += 1;
                if (d > md) md = d;
            }
        }
        scores[i] = .{ .v = av, .max_deg = md, .occ = occ };
    }
    std.mem.sort(VarScore, scores, {}, struct {
        fn gt(_: void, a: VarScore, b: VarScore) bool {
            // Descending: highest degree at index 0 (base), lowest degree at index k-1 (eliminated first)!
            if (a.max_deg != b.max_deg) return a.max_deg > b.max_deg;
            if (a.occ != b.occ) return a.occ > b.occ;
            return a.v < b.v;
        }
    }.gt);

    const var_order = try allocator.alloc(u32, k);
    defer allocator.free(var_order);
    for (scores, 0..) |sc, i| var_order[i] = sc.v;

    // Build exact CAD projection pyramid `proj_levels[0..k]`!
    const proj_levels = try allocator.alloc([]ExactMultiPoly, k);
    for (proj_levels) |*pl| pl.* = &.{};
    defer {
        for (proj_levels) |pl| {
            for (pl) |*p| p.deinit(allocator);
            if (pl.len > 0) allocator.free(pl);
        }
        allocator.free(proj_levels);
    }

    // Top level `k - 1` starts with all unique non-constant normalized constraint polynomials:
    {
        var top_list: std.ArrayList(ExactMultiPoly) = .empty;
        errdefer {
            for (top_list.items) |*p| p.deinit(allocator);
            top_list.deinit(allocator);
        }
        for (work.items) |*c| {
            if (!(try appendUniqueProjPoly(allocator, &top_list, &c.poly, cfg.max_proj_terms, cfg.max_proj_polys))) {
                for (top_list.items) |*p| p.deinit(allocator);
                top_list.deinit(allocator);
                return .unknown;
            }
        }
        proj_levels[k - 1] = try top_list.toOwnedSlice(allocator);
    }

    // Project downward `k-1 -> k-2 -> ... -> 0` using exact Subresultant-PRS!
    var lvl: usize = k - 1;
    while (lvl > 0) : (lvl -= 1) {
        const next_lvl = (try projectExactCad(
            allocator,
            proj_levels[lvl],
            var_order[lvl],
            cfg.max_proj_terms,
            cfg.max_proj_polys,
        )) orelse return .unknown;
        proj_levels[lvl - 1] = next_lvl;
    }

    // Partition constraints by their highest level in `var_order` for early pruning during lifting!
    const lvl_lists = try allocator.alloc(std.ArrayList(usize), k);
    for (lvl_lists) |*ll| ll.* = .empty;
    defer {
        for (lvl_lists) |*ll| ll.deinit(allocator);
        allocator.free(lvl_lists);
    }
    for (work.items, 0..) |*c, ci| {
        if (c.poly.isZero() or c.poly.isConstant() != null) continue;
        var max_l: usize = 0;
        for (c.poly.terms.items) |t| {
            for (t.powers) |mp| {
                for (var_order, 0..) |ov, li| {
                    if (ov == mp.var_id and li > max_l) max_l = li;
                }
            }
        }
        try lvl_lists[max_l].append(allocator, ci);
    }
    const level_cons = try allocator.alloc([]const usize, k);
    defer allocator.free(level_cons);
    for (0..k) |li| level_cons[li] = lvl_lists[li].items;

    // Initialize full assignment array (pinned vars set, unpinned active vars initialized to 0):
    const assigned = try allocator.alloc(AlgebraicReal, num_vars);
    var a_built: usize = 0;
    var owns_assigned = true;
    defer if (owns_assigned) {
        for (assigned[0..a_built]) |*ar| ar.deinit(allocator);
        if (num_vars > 0) allocator.free(assigned);
    };
    for (0..num_vars) |v| {
        assigned[v] = if (pinned[v]) |*q|
            try AlgebraicReal.fromRat(allocator, q)
        else
            try AlgebraicReal.fromRat(allocator, &BigRat.zero);
        a_built = v + 1;
    }
    const assigned_mask = try allocator.alloc(bool, num_vars);
    defer if (num_vars > 0) allocator.free(assigned_mask);
    @memset(assigned_mask, false);

    var ctx: CadLiftCtx = .{
        .allocator = allocator,
        .num_vars = num_vars,
        .var_order = var_order,
        .proj_levels = proj_levels,
        .level_cons = level_cons,
        .constraints = work.items,
        .cfg = cfg,
        .assigned = assigned,
        .assigned_mask = assigned_mask,
    };

    const found = try ctx.lift(0);
    if (found) {
        // Mandatory independent 100% exact witness certification over ALL ORIGINAL constraints!
        if (try verifyExactMultiWitness(allocator, constraints_in, assigned, cfg.max_refine_steps)) {
            owns_assigned = false;
            return .{ .sat = assigned };
        }
        return .unknown;
    }
    if (ctx.incomplete) return .unknown;
    return .unsat;
}

// ===========================================================================
// Built-in Self-Tests (Sturm Isolation, Multiple/Tangent Roots, Sign & OOM)
// ===========================================================================

test "algebraic_real: Sturm root isolation, tangent roots, exact signOfPoly, decoupled multivariate & OOM" {
    const alloc = std.testing.allocator;

    // 1. Tangent/multiple root `(x^2 - 2)^2 == x^4 - 4*x^2 + 4 == 0` with `x > 0` and `x^3 - 3*x < 0`!
    // At `x = sqrt(2)`: `x^3 - 3x = 2*sqrt(2) - 3*sqrt(2) = -sqrt(2) < 0` => EXACT SAT!
    {
        var p_tan = try RatPoly.fromSmallInts(alloc, &.{ 4, 0, -4, 0, 1 });
        defer p_tan.deinit(alloc);
        var p_pos = try RatPoly.fromSmallInts(alloc, &.{ 0, 1 });
        defer p_pos.deinit(alloc);
        var p_cub = try RatPoly.fromSmallInts(alloc, &.{ 0, -3, 0, 1 });
        defer p_cub.deinit(alloc);

        const cons = [_]UnivariateConstraint{
            .{ .poly = p_tan, .kind = .eq },
            .{ .poly = p_pos, .kind = .gt },
            .{ .poly = p_cub, .kind = .lt },
        };
        var res = try solveUnivariateSystem(alloc, &cons);
        defer res.deinit(alloc);
        try std.testing.expect(res == .sat);
        var tol = try BigRat.fromRatio(alloc, 1, 1_000_000_000);
        defer tol.deinit();
        try res.sat.refineToWidth(alloc, &tol);
        const approx = res.sat.toF64Approx();
        try std.testing.expect(@abs(approx - std.math.sqrt(2.0)) < 1e-8);

        // Flip `x^3 - 3x > 0` with `x > 0` => EXACT UNSAT!
        const cons_unsat = [_]UnivariateConstraint{
            .{ .poly = p_tan, .kind = .eq },
            .{ .poly = p_pos, .kind = .gt },
            .{ .poly = p_cub, .kind = .gt },
        };
        var res_u = try solveUnivariateSystem(alloc, &cons_unsat);
        defer res_u.deinit(alloc);
        try std.testing.expect(res_u == .unsat);
    }

    // 2. Decoupled multivariate: `x^2 == 2 /\ y^2 == 3 /\ x > 0 /\ y > 0 /\ x + y < 3.15` (SAT: 1.4142 + 1.7320 = 3.14626 < 3.15)
    //    vs `x + y > 3.15` (UNSAT)!
    {
        var x = try ExactMultiPoly.fromVar(alloc, 0);
        defer x.deinit(alloc);
        var y = try ExactMultiPoly.fromVar(alloc, 1);
        defer y.deinit(alloc);
        var two_r = BigRat.fromSmallInt(2);
        var three_r = BigRat.fromSmallInt(3);
        var c_315 = try BigRat.parseDecimal(alloc, "3.15");
        defer c_315.deinit();
        var two_p = try ExactMultiPoly.fromRat(alloc, &two_r);
        defer two_p.deinit(alloc);
        var three_p = try ExactMultiPoly.fromRat(alloc, &three_r);
        defer three_p.deinit(alloc);
        var c315_p = try ExactMultiPoly.fromRat(alloc, &c_315);
        defer c315_p.deinit(alloc);

        var x2 = try ExactMultiPoly.mul(alloc, &x, &x);
        defer x2.deinit(alloc);
        var x2m2 = try ExactMultiPoly.sub(alloc, &x2, &two_p);
        defer x2m2.deinit(alloc);
        var y2 = try ExactMultiPoly.mul(alloc, &y, &y);
        defer y2.deinit(alloc);
        var y2m3 = try ExactMultiPoly.sub(alloc, &y2, &three_p);
        defer y2m3.deinit(alloc);
        var xpy = try ExactMultiPoly.add(alloc, &x, &y);
        defer xpy.deinit(alloc);
        var xpy_m = try ExactMultiPoly.sub(alloc, &xpy, &c315_p);
        defer xpy_m.deinit(alloc);

        const cons_sat = [_]MultiConstraint{
            .{ .poly = x2m2, .kind = .eq },
            .{ .poly = y2m3, .kind = .eq },
            .{ .poly = x, .kind = .gt },
            .{ .poly = y, .kind = .gt },
            .{ .poly = xpy_m, .kind = .lt },
        };
        var res_s = try solveDecoupledAlgebraicSystem(alloc, 2, &cons_sat);
        defer res_s.deinit(alloc);
        try std.testing.expect(res_s == .sat);

        const cons_unsat = [_]MultiConstraint{
            .{ .poly = x2m2, .kind = .eq },
            .{ .poly = y2m3, .kind = .eq },
            .{ .poly = x, .kind = .gt },
            .{ .poly = y, .kind = .gt },
            .{ .poly = xpy_m, .kind = .gt },
        };
        var res_u = try solveDecoupledAlgebraicSystem(alloc, 2, &cons_unsat);
        defer res_u.deinit(alloc);
        try std.testing.expect(res_u == .unsat);
    }

    // 3. Exhaustive OOM on Sturm root isolation + `signOfPoly` + `solveUnivariateSystem`!
    try std.testing.checkAllAllocationFailures(alloc, struct {
        fn run(a: Allocator) !void {
            var p1 = try RatPoly.fromSmallInts(a, &.{ -2, 0, 1 }); // x^2 - 2 == 0
            defer p1.deinit(a);
            var p2 = try RatPoly.fromSmallInts(a, &.{ 0, 1 }); // x > 0
            defer p2.deinit(a);
            var p3 = try RatPoly.fromSmallInts(a, &.{ -3, 2 }); // 2x - 3 < 0
            defer p3.deinit(a);
            const cons = [_]UnivariateConstraint{
                .{ .poly = p1, .kind = .eq },
                .{ .poly = p2, .kind = .gt },
                .{ .poly = p3, .kind = .lt },
            };
            var res = try solveUnivariateSystem(a, &cons);
            defer res.deinit(a);
            try std.testing.expect(res == .sat);
        }
    }.run, .{});

    // 4. Blocker 3: Exhaustive OOM on `AlgebraicReal.fromRat` with `.big` `BigRat` (`2^200`)
    //    AND `isolateRoots` rational-root deflation on `(2x - 1)(x^2 - 2) > 0 /\ x < 1` (0 UAF/double-free/leaks)!
    try std.testing.checkAllAllocationFailures(alloc, struct {
        fn run(a: Allocator) !void {
            var p200 = try BigInt.shiftLeft(a, &BigInt.one, 200);
            defer p200.deinit();
            var big_q = BigRat{ .num = try p200.clone(a), .den = BigInt{ .small = 3 } };
            defer big_q.deinit();
            var ar = try AlgebraicReal.fromRat(a, &big_q);
            defer ar.deinit(a);
            try std.testing.expect(ar.isRational());
            try std.testing.expect(BigRat.eql(&ar.lo, &big_q));
        }
    }.run, .{});

    try std.testing.checkAllAllocationFailures(alloc, struct {
        fn run(a: Allocator) !void {
            // `(2x - 1)(x^2 - 2) = 2x^3 - x^2 - 4x + 2 > 0 /\ x < 1` — exercises rational-root deflation at `x = 1/2`!
            var p_cub = try RatPoly.fromSmallInts(a, &.{ 2, -4, -1, 2 });
            defer p_cub.deinit(a);
            var p_lt1 = try RatPoly.fromSmallInts(a, &.{ -1, 1 }); // x - 1 < 0
            defer p_lt1.deinit(a);
            const cons = [_]UnivariateConstraint{
                .{ .poly = p_cub, .kind = .gt },
                .{ .poly = p_lt1, .kind = .lt },
            };
            var res = try solveUnivariateSystem(a, &cons);
            defer res.deinit(a);
            try std.testing.expect(res == .sat);

            // Also cover degree-1 fast path after `x == 0` deflation (`x * (2x - 1) == 0`):
            var p_zlin = try RatPoly.fromSmallInts(a, &.{ 0, -1, 2 });
            defer p_zlin.deinit(a);
            const zroots = try isolateRoots(a, &p_zlin);
            defer {
                for (zroots) |*r| r.deinit(a);
                if (zroots.len > 0) a.free(zroots);
            }
            try std.testing.expectEqual(@as(usize, 2), zroots.len);
        }
    }.run, .{});
}

test "algebraic_real v1.10: exact Subresultant-PRS, AlgebraicReal sign, 2D-4D CAD (cones/ellipses/barriers) & OOM" {
    const alloc = std.testing.allocator;

    // 1. Exact Subresultant PRS resultant & discriminant checks (normal & defective degrees 2..3):
    {
        // `p(x, y) = x^3 - y`, `dp/dx = 3x^2` (defective step deg 3 -> 2 -> 0!):
        // `Res_x(x^3 - y, 3x^2) = 27*y^2`, `disc_x(x^3 - y) = -27*y^2`!
        var x = try ExactMultiPoly.fromVar(alloc, 0);
        defer x.deinit(alloc);
        var y = try ExactMultiPoly.fromVar(alloc, 1);
        defer y.deinit(alloc);
        var x3 = try x.powU32(alloc, 3);
        defer x3.deinit(alloc);
        var p = try ExactMultiPoly.sub(alloc, &x3, &y);
        defer p.deinit(alloc);
        var disc = try ExactMultiPoly.discriminantInVar(alloc, &p, 0);
        defer disc.deinit(alloc);
        var y2 = try y.powU32(alloc, 2);
        defer y2.deinit(alloc);
        var m27 = BigRat.fromSmallInt(-27);
        var expected = try y2.scale(alloc, &m27);
        defer expected.deinit(alloc);
        try std.testing.expect(ExactMultiPoly.eql(&disc, &expected));
    }

    // 2. Exact `evalExactSignAlgebraic` on multi-irrational exact equality (`sqrt(2) + sqrt(2) == sqrt(8)`):
    {
        var px = try RatPoly.fromSmallInts(alloc, &.{ -2, 0, 1 }); // x^2 - 2
        defer px.deinit(alloc);
        var py = try RatPoly.fromSmallInts(alloc, &.{ -8, 0, 1 }); // y^2 - 8
        defer py.deinit(alloc);
        const rx = try isolateRoots(alloc, &px);
        defer {
            for (rx) |*r| r.deinit(alloc);
            alloc.free(rx);
        }
        const ry = try isolateRoots(alloc, &py);
        defer {
            for (ry) |*r| r.deinit(alloc);
            alloc.free(ry);
        }
        var pt = [_]AlgebraicReal{ try rx[1].clone(alloc), try ry[1].clone(alloc) };
        defer {
            pt[0].deinit(alloc);
            pt[1].deinit(alloc);
        }
        // `2*x - y == 0` at `(sqrt(2), sqrt(8))`:
        var vx = try ExactMultiPoly.fromVar(alloc, 0);
        defer vx.deinit(alloc);
        var vy = try ExactMultiPoly.fromVar(alloc, 1);
        defer vy.deinit(alloc);
        var two = BigRat.fromSmallInt(2);
        var two_x = try vx.scale(alloc, &two);
        defer two_x.deinit(alloc);
        var diff = try ExactMultiPoly.sub(alloc, &two_x, &vy);
        defer diff.deinit(alloc);
        const s0 = (try evalExactSignAlgebraic(alloc, &diff, &pt, 64)).?;
        try std.testing.expectEqual(@as(i2, 0), s0);

        // `2*x - y + 1/1000000 > 0`:
        var eps = try BigRat.fromRatio(alloc, 1, 1_000_000);
        defer eps.deinit();
        var eps_p = try ExactMultiPoly.fromRat(alloc, &eps);
        defer eps_p.deinit(alloc);
        var perturbed = try ExactMultiPoly.add(alloc, &diff, &eps_p);
        defer perturbed.deinit(alloc);
        const sp = (try evalExactSignAlgebraic(alloc, &perturbed, &pt, 64)).?;
        try std.testing.expectEqual(@as(i2, 1), sp);
    }

    // 3. 2D coupled circle-line tangency & irrational intersection (`x^2 + y^2 == 1 /\ x - y == 0 /\ x > 0` -> SAT at (sqrt(1/2), sqrt(1/2))!)
    //    AND `x^2 + y^2 <= 1 /\ x + y > 2` (UNSAT) AND AM-GM `x*y >= 1 /\ x > 0 /\ y > 0 /\ x + y < 2` (UNSAT)!
    {
        var x = try ExactMultiPoly.fromVar(alloc, 0);
        defer x.deinit(alloc);
        var y = try ExactMultiPoly.fromVar(alloc, 1);
        defer y.deinit(alloc);
        var x2 = try x.powU32(alloc, 2);
        defer x2.deinit(alloc);
        var y2 = try y.powU32(alloc, 2);
        defer y2.deinit(alloc);
        var x2py2 = try ExactMultiPoly.add(alloc, &x2, &y2);
        defer x2py2.deinit(alloc);
        var one_p = try ExactMultiPoly.fromRat(alloc, &BigRat.one);
        defer one_p.deinit(alloc);
        var circle = try ExactMultiPoly.sub(alloc, &x2py2, &one_p);
        defer circle.deinit(alloc);
        var xmy = try ExactMultiPoly.sub(alloc, &x, &y);
        defer xmy.deinit(alloc);

        const sat_cons = [_]MultiConstraint{
            .{ .poly = circle, .kind = .eq },
            .{ .poly = xmy, .kind = .eq },
            .{ .poly = x, .kind = .gt },
        };
        var res_sat = try solveMultivariateAlgebraicSystem(alloc, 2, &sat_cons, .{});
        defer res_sat.deinit(alloc);
        try std.testing.expect(res_sat == .sat);
        try std.testing.expect(try verifyExactMultiWitness(alloc, &sat_cons, res_sat.sat, 64));

        // 2D AM-GM UNSAT: `x*y - 1 >= 0 /\ x > 0 /\ y > 0 /\ x + y - 2 < 0`!
        var xy = try ExactMultiPoly.mul(alloc, &x, &y);
        defer xy.deinit(alloc);
        var xy_m1 = try ExactMultiPoly.sub(alloc, &xy, &one_p);
        defer xy_m1.deinit(alloc);
        var xpy = try ExactMultiPoly.add(alloc, &x, &y);
        defer xpy.deinit(alloc);
        var two_r = BigRat.fromSmallInt(2);
        var two_p = try ExactMultiPoly.fromRat(alloc, &two_r);
        defer two_p.deinit(alloc);
        var xpy_m2 = try ExactMultiPoly.sub(alloc, &xpy, &two_p);
        defer xpy_m2.deinit(alloc);

        const amgm_unsat = [_]MultiConstraint{
            .{ .poly = xy_m1, .kind = .ge },
            .{ .poly = x, .kind = .gt },
            .{ .poly = y, .kind = .gt },
            .{ .poly = xpy_m2, .kind = .lt },
        };
        var res_amgm = try solveMultivariateAlgebraicSystem(alloc, 2, &amgm_unsat, .{});
        defer res_amgm.deinit(alloc);
        try std.testing.expect(res_amgm == .unsat);

        // Tight boundary AM-GM SAT: `x*y >= 1 /\ x > 0 /\ y > 0 /\ x + y <= 2` -> witness `(1, 1)`!
        const amgm_sat = [_]MultiConstraint{
            .{ .poly = xy_m1, .kind = .ge },
            .{ .poly = x, .kind = .gt },
            .{ .poly = y, .kind = .gt },
            .{ .poly = xpy_m2, .kind = .le },
        };
        var res_amgm_sat = try solveMultivariateAlgebraicSystem(alloc, 2, &amgm_sat, .{});
        defer res_amgm_sat.deinit(alloc);
        try std.testing.expect(res_amgm_sat == .sat);
        try std.testing.expect(try verifyExactMultiWitness(alloc, &amgm_sat, res_amgm_sat.sat, 64));
    }

    // 4. 3D Cauchy-Schwarz sphere-plane barrier (`x^2 + y^2 + z^2 <= 3 /\ x + y + z > 3` UNSAT vs `>= 3` SAT at `(1, 1, 1)`)!
    {
        var x = try ExactMultiPoly.fromVar(alloc, 0);
        defer x.deinit(alloc);
        var y = try ExactMultiPoly.fromVar(alloc, 1);
        defer y.deinit(alloc);
        var z = try ExactMultiPoly.fromVar(alloc, 2);
        defer z.deinit(alloc);
        var x2 = try x.powU32(alloc, 2);
        defer x2.deinit(alloc);
        var y2 = try y.powU32(alloc, 2);
        defer y2.deinit(alloc);
        var z2 = try z.powU32(alloc, 2);
        defer z2.deinit(alloc);
        var s1 = try ExactMultiPoly.add(alloc, &x2, &y2);
        defer s1.deinit(alloc);
        var s2 = try ExactMultiPoly.add(alloc, &s1, &z2);
        defer s2.deinit(alloc);
        var three_r = BigRat.fromSmallInt(3);
        var three_p = try ExactMultiPoly.fromRat(alloc, &three_r);
        defer three_p.deinit(alloc);
        var sphere = try ExactMultiPoly.sub(alloc, &s2, &three_p);
        defer sphere.deinit(alloc);

        var l1 = try ExactMultiPoly.add(alloc, &x, &y);
        defer l1.deinit(alloc);
        var l2 = try ExactMultiPoly.add(alloc, &l1, &z);
        defer l2.deinit(alloc);
        var plane = try ExactMultiPoly.sub(alloc, &l2, &three_p);
        defer plane.deinit(alloc);

        const cs3_unsat = [_]MultiConstraint{
            .{ .poly = sphere, .kind = .le },
            .{ .poly = plane, .kind = .gt },
        };
        var ru = try solveMultivariateAlgebraicSystem(alloc, 3, &cs3_unsat, .{});
        defer ru.deinit(alloc);
        try std.testing.expect(ru == .unsat);

        const cs3_sat = [_]MultiConstraint{
            .{ .poly = sphere, .kind = .le },
            .{ .poly = plane, .kind = .ge },
        };
        var r_sat3 = try solveMultivariateAlgebraicSystem(alloc, 3, &cs3_sat, .{});
        defer r_sat3.deinit(alloc);
        try std.testing.expect(r_sat3 == .sat);
        try std.testing.expect(try verifyExactMultiWitness(alloc, &cs3_sat, r_sat3.sat, 64));
    }

    // 5. 4D hypersphere-hyperplane barrier (`x0^2+x1^2+x2^2+x3^2 <= 4 /\ x0+x1+x2+x3 > 4` UNSAT vs `>= 4` SAT)!
    {
        var vs: [4]ExactMultiPoly = undefined;
        var sqs: [4]ExactMultiPoly = undefined;
        for (0..4) |i| {
            vs[i] = try ExactMultiPoly.fromVar(alloc, @intCast(i));
            sqs[i] = try vs[i].powU32(alloc, 2);
        }
        defer for (0..4) |i| {
            vs[i].deinit(alloc);
            sqs[i].deinit(alloc);
        };
        var q01 = try ExactMultiPoly.add(alloc, &sqs[0], &sqs[1]);
        defer q01.deinit(alloc);
        var q23 = try ExactMultiPoly.add(alloc, &sqs[2], &sqs[3]);
        defer q23.deinit(alloc);
        var qall = try ExactMultiPoly.add(alloc, &q01, &q23);
        defer qall.deinit(alloc);
        var four_r = BigRat.fromSmallInt(4);
        var four_p = try ExactMultiPoly.fromRat(alloc, &four_r);
        defer four_p.deinit(alloc);
        var hsphere = try ExactMultiPoly.sub(alloc, &qall, &four_p);
        defer hsphere.deinit(alloc);

        var l01 = try ExactMultiPoly.add(alloc, &vs[0], &vs[1]);
        defer l01.deinit(alloc);
        var l23 = try ExactMultiPoly.add(alloc, &vs[2], &vs[3]);
        defer l23.deinit(alloc);
        var lall = try ExactMultiPoly.add(alloc, &l01, &l23);
        defer lall.deinit(alloc);
        var hplane = try ExactMultiPoly.sub(alloc, &lall, &four_p);
        defer hplane.deinit(alloc);

        const cs4_unsat = [_]MultiConstraint{
            .{ .poly = hsphere, .kind = .le },
            .{ .poly = hplane, .kind = .gt },
        };
        var ru = try solveMultivariateAlgebraicSystem(alloc, 4, &cs4_unsat, .{});
        defer ru.deinit(alloc);
        try std.testing.expect(ru == .unsat);

        const cs4_sat = [_]MultiConstraint{
            .{ .poly = hsphere, .kind = .le },
            .{ .poly = hplane, .kind = .ge },
        };
        var r_sat4 = try solveMultivariateAlgebraicSystem(alloc, 4, &cs4_sat, .{});
        defer r_sat4.deinit(alloc);
        try std.testing.expect(r_sat4 == .sat);
        try std.testing.expect(try verifyExactMultiWitness(alloc, &cs4_sat, r_sat4.sat, 64));
    }

    // 6. Exhaustive OOM safety sweep on 2D Subresultant-PRS CAD (`SAT` + `UNSAT`)!
    try std.testing.checkAllAllocationFailures(alloc, struct {
        fn run(a: Allocator) !void {
            var x = try ExactMultiPoly.fromVar(a, 0);
            defer x.deinit(a);
            var y = try ExactMultiPoly.fromVar(a, 1);
            defer y.deinit(a);
            var x2 = try x.powU32(a, 2);
            defer x2.deinit(a);
            var y2 = try y.powU32(a, 2);
            defer y2.deinit(a);
            var s = try ExactMultiPoly.add(a, &x2, &y2);
            defer s.deinit(a);
            var one_p = try ExactMultiPoly.fromRat(a, &BigRat.one);
            defer one_p.deinit(a);
            var disk = try ExactMultiPoly.sub(a, &s, &one_p);
            defer disk.deinit(a);
            var xpy = try ExactMultiPoly.add(a, &x, &y);
            defer xpy.deinit(a);
            var two_r = BigRat.fromSmallInt(2);
            var two_p = try ExactMultiPoly.fromRat(a, &two_r);
            defer two_p.deinit(a);
            var line = try ExactMultiPoly.sub(a, &xpy, &two_p);
            defer line.deinit(a);

            const cons_u = [_]MultiConstraint{
                .{ .poly = disk, .kind = .le },
                .{ .poly = line, .kind = .ge },
            };
            var ru = try solveMultivariateAlgebraicSystem(a, 2, &cons_u, .{});
            defer ru.deinit(a);
            try std.testing.expect(ru == .unsat);
        }
    }.run, .{});
}

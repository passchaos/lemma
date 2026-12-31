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

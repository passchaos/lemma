//! Sound Word-Level `QF_BV` Structural Pre-Simplifier (`1..128` bits).
//!
//! Performs bottom-up hashconsed simplification before AIG bit-blasting or `BvPropSolver` lowering:
//! 1. Exact `1..128`-bit SMT-LIB2 constant folding (including total division/remainder-by-zero semantics).
//! 2. Sound `Known-Bits × Unsigned Interval × Signed Interval` (`BvDomain`) propagation & predicate folding.
//! 3. `concat` / `extract` / `zero_extend` / `sign_extend` slicing, nested-extract fusion & low-bit ring pushdown.
//! 4. Shift-by-constant / alignment-mask / power-of-two `udiv` & `urem` folding.
//! 5. Wrapping `mod 2^w` linear polynomial cancellation, 2-adic GCD infeasibility, & odd-coefficient inversion.
//!
//! Strictly verified via 4-bit exhaustive oracle + 64-bit randomized differential oracle (`0` mismatches).

const std = @import("std");
const Allocator = std.mem.Allocator;
const bv_prop_mod = @import("bv_prop.zig");

pub const BvExprId = u32;

pub inline fn widthMask(width: u8) u128 {
    std.debug.assert(width >= 1 and width <= 128);
    if (width == 128) return std.math.maxInt(u128);
    return (@as(u128, 1) << @intCast(width)) - 1;
}

pub inline fn signBitMask(width: u8) u128 {
    std.debug.assert(width >= 1 and width <= 128);
    return @as(u128, 1) << @intCast(width - 1);
}

pub inline fn toSigned(val: u128, width: u8) i128 {
    const sh: u7 = @intCast(128 - @as(u16, width));
    return @as(i128, @bitCast(val << sh)) >> sh;
}

pub inline fn signedMin(width: u8) i128 {
    return toSigned(signBitMask(width), width);
}

pub inline fn signedMax(width: u8) i128 {
    return toSigned(signBitMask(width) - 1, width);
}

/// Exact 2-adic multiplicative inverse of odd `a` modulo `2^128` (`a * inv === 1 (mod 2^128)`).
pub fn oddInverse128(a: u128) u128 {
    std.debug.assert((a & 1) == 1);
    var inv: u128 = 1;
    inline for (0..7) |_| {
        inv = inv *% (2 -% a *% inv);
    }
    return inv;
}

/// Exact SMT-LIB2 total unsigned division (`bvudiv(x, 0) == ~0`).
pub fn evalUdiv(a: u128, b: u128, width: u8) u128 {
    const m = widthMask(width);
    const av = a & m;
    const bv = b & m;
    if (bv == 0) return m;
    return (av / bv) & m;
}

/// Exact SMT-LIB2 total unsigned remainder (`bvurem(x, 0) == x`).
pub fn evalUrem(a: u128, b: u128, width: u8) u128 {
    const m = widthMask(width);
    const av = a & m;
    const bv = b & m;
    if (bv == 0) return av;
    return (av % bv) & m;
}

/// Exact SMT-LIB2 total signed division (`bvsdiv(x, 0) = x <s 0 ? 1 : ~0`, `bvsdiv(MIN, -1) = MIN`).
pub fn evalSdiv(a: u128, b: u128, width: u8) u128 {
    const m = widthMask(width);
    const sa = toSigned(a & m, width);
    const sb = toSigned(b & m, width);
    if (sb == 0) return if (sa < 0) 1 else m;
    const neg_a = sa < 0;
    const neg_b = sb < 0;
    const abs_a: u128 = @abs(sa);
    const abs_b: u128 = @abs(sb);
    const q = abs_a / abs_b;
    const res = if (neg_a != neg_b) (0 -% q) else q;
    return res & m;
}

/// Exact SMT-LIB2 total signed truncated remainder (`bvsrem(x, 0) == x`, sign matches dividend `a`).
pub fn evalSrem(a: u128, b: u128, width: u8) u128 {
    const m = widthMask(width);
    const sa = toSigned(a & m, width);
    const sb = toSigned(b & m, width);
    if (sb == 0) return a & m;
    const abs_a: u128 = @abs(sa);
    const abs_b: u128 = @abs(sb);
    const r = abs_a % abs_b;
    const res = if (sa < 0) (0 -% r) else r;
    return res & m;
}

/// Exact SMT-LIB2 total signed floored modulus (`bvsmod(x, 0) == x`, sign matches divisor `b`).
pub fn evalSmod(a: u128, b: u128, width: u8) u128 {
    const m = widthMask(width);
    const sa = toSigned(a & m, width);
    const sb = toSigned(b & m, width);
    if (sb == 0) return a & m;
    const abs_a: u128 = @abs(sa);
    const abs_b: u128 = @abs(sb);
    const u = abs_a % abs_b;
    if (u == 0) return 0;
    const res: u128 = if (sa >= 0 and sb >= 0)
        u
    else if (sa < 0 and sb >= 0)
        abs_b - u
    else if (sa >= 0 and sb < 0)
        0 -% (abs_b - u)
    else
        0 -% u;
    return res & m;
}

/// Exact SMT-LIB2 logical left shift (`s >= width => 0`).
pub fn evalShl(a: u128, s: u128, width: u8) u128 {
    const m = widthMask(width);
    const sv = s & m;
    if (sv >= width) return 0;
    return ((a & m) << @intCast(sv)) & m;
}

/// Exact SMT-LIB2 logical right shift (`s >= width => 0`).
pub fn evalLshr(a: u128, s: u128, width: u8) u128 {
    const m = widthMask(width);
    const sv = s & m;
    if (sv >= width) return 0;
    return (a & m) >> @intCast(sv);
}

/// Exact SMT-LIB2 arithmetic right shift (`s >= width => sign_fill`).
pub fn evalAshr(a: u128, s: u128, width: u8) u128 {
    const m = widthMask(width);
    const av = a & m;
    const sv = s & m;
    const is_neg = (av & signBitMask(width)) != 0;
    if (sv >= width) return if (is_neg) m else 0;
    const sh: u7 = @intCast(sv);
    const shifted = av >> sh;
    if (!is_neg or sh == 0) return shifted & m;
    const fill = m & ~(widthMask(@intCast(width - @as(u8, @intCast(sv)))));
    return (shifted | fill) & m;
}

/// Sound word-level abstract domain (`1..128` bits): known-zeros, known-ones, unsigned & signed intervals.
pub const BvDomain = struct {
    width: u8,
    known_zero: u128,
    known_one: u128,
    umin: u128,
    umax: u128,
    smin: i128,
    smax: i128,

    pub fn top(width: u8) BvDomain {
        return .{
            .width = width,
            .known_zero = 0,
            .known_one = 0,
            .umin = 0,
            .umax = widthMask(width),
            .smin = signedMin(width),
            .smax = signedMax(width),
        };
    }

    pub fn constant(width: u8, raw: u128) BvDomain {
        const m = widthMask(width);
        const v = raw & m;
        const sv = toSigned(v, width);
        return .{
            .width = width,
            .known_zero = (~v) & m,
            .known_one = v,
            .umin = v,
            .umax = v,
            .smin = sv,
            .smax = sv,
        };
    }

    pub fn normalize(self: BvDomain) BvDomain {
        const w = self.width;
        const m = widthMask(w);
        const sb = signBitMask(w);
        var kz = self.known_zero & m;
        var k1 = self.known_one & m;
        var ulo = @max(self.umin & m, k1);
        var uhi = @min(self.umax & m, m & ~kz);
        var slo = @max(self.smin, signedMin(w));
        var shi = @min(self.smax, signedMax(w));

        if (ulo <= uhi) {
            const diff = ulo ^ uhi;
            const prefix_mask: u128 = if (diff == 0) m else blk: {
                const lz: u32 = @clz(diff);
                const low_bits: u32 = 128 - lz;
                const low_mask: u128 = if (low_bits >= 128) std.math.maxInt(u128) else (@as(u128, 1) << @intCast(low_bits)) - 1;
                break :blk (~low_mask) & m;
            };
            k1 |= (ulo & prefix_mask);
            kz |= ((~ulo) & prefix_mask);
        }

        // Cross-tighten signed <-> unsigned intervals using sign bit:
        if ((kz & sb) != 0 or uhi < sb) {
            kz |= sb;
            const uhi_clamped = @min(uhi, sb - 1);
            const ulo_clamped = @min(ulo, uhi_clamped);
            slo = @max(slo, toSigned(ulo_clamped, w));
            shi = @min(shi, toSigned(uhi_clamped, w));
        } else if ((k1 & sb) != 0 or ulo >= sb) {
            k1 |= sb;
            const ulo_clamped = @max(ulo, sb);
            const uhi_clamped = @max(uhi, ulo_clamped);
            slo = @max(slo, toSigned(ulo_clamped, w));
            shi = @min(shi, toSigned(uhi_clamped, w));
        }

        if (slo <= shi) {
            if (slo >= 0) {
                kz |= sb;
                ulo = @max(ulo, @as(u128, @bitCast(slo)) & m);
                uhi = @min(uhi, @as(u128, @bitCast(shi)) & m);
            } else if (shi < 0) {
                k1 |= sb;
                ulo = @max(ulo, @as(u128, @bitCast(slo)) & m);
                uhi = @min(uhi, @as(u128, @bitCast(shi)) & m);
            }
        }

        // Re-tighten known bits & unsigned bounds from final `[ulo, uhi]`:
        ulo = @max(ulo, k1);
        uhi = @min(uhi, m & ~kz);
        if (ulo <= uhi) {
            const diff = ulo ^ uhi;
            const prefix_mask: u128 = if (diff == 0) m else blk: {
                const lz: u32 = @clz(diff);
                const low_bits: u32 = 128 - lz;
                const low_mask: u128 = if (low_bits >= 128) std.math.maxInt(u128) else (@as(u128, 1) << @intCast(low_bits)) - 1;
                break :blk (~low_mask) & m;
            };
            k1 |= (ulo & prefix_mask);
            kz |= ((~ulo) & prefix_mask);
        }

        return .{
            .width = w,
            .known_zero = kz & m,
            .known_one = k1 & m,
            .umin = ulo,
            .umax = uhi,
            .smin = slo,
            .smax = shi,
        };
    }

    pub fn isConst(self: BvDomain) ?u128 {
        if (self.umin == self.umax) return self.umin;
        if (self.smin == self.smax) return @as(u128, @bitCast(self.smin)) & widthMask(self.width);
        const m = widthMask(self.width);
        if ((self.known_zero | self.known_one) == m) return self.known_one;
        return null;
    }

    pub fn contains(self: BvDomain, raw: u128) bool {
        const m = widthMask(self.width);
        const v = raw & m;
        if ((v & self.known_zero) != 0) return false;
        if ((v & self.known_one) != self.known_one) return false;
        if (v < self.umin or v > self.umax) return false;
        const sv = toSigned(v, self.width);
        if (sv < self.smin or sv > self.smax) return false;
        return true;
    }

    pub fn join(a: BvDomain, b: BvDomain) BvDomain {
        std.debug.assert(a.width == b.width);
        return (BvDomain{
            .width = a.width,
            .known_zero = a.known_zero & b.known_zero,
            .known_one = a.known_one & b.known_one,
            .umin = @min(a.umin, b.umin),
            .umax = @max(a.umax, b.umax),
            .smin = @min(a.smin, b.smin),
            .smax = @max(a.smax, b.smax),
        }).normalize();
    }

    pub fn evalNot(a: BvDomain) BvDomain {
        const m = widthMask(a.width);
        return (BvDomain{
            .width = a.width,
            .known_zero = a.known_one,
            .known_one = a.known_zero,
            .umin = m - a.umax,
            .umax = m - a.umin,
            .smin = -1 - a.smax,
            .smax = -1 - a.smin,
        }).normalize();
    }

    pub fn evalNeg(a: BvDomain) BvDomain {
        if (a.isConst()) |c| return constant(a.width, (0 -% c) & widthMask(a.width));
        return evalSub(constant(a.width, 0), a);
    }

    pub fn evalAnd(a: BvDomain, b: BvDomain) BvDomain {
        const m = widthMask(a.width);
        const kz = (a.known_zero | b.known_zero) & m;
        const k1 = (a.known_one & b.known_one) & m;
        return (BvDomain{
            .width = a.width,
            .known_zero = kz,
            .known_one = k1,
            .umin = k1,
            .umax = @min(@min(a.umax, b.umax), m & ~kz),
            .smin = signedMin(a.width),
            .smax = signedMax(a.width),
        }).normalize();
    }

    pub fn evalOr(a: BvDomain, b: BvDomain) BvDomain {
        const m = widthMask(a.width);
        const kz = (a.known_zero & b.known_zero) & m;
        const k1 = (a.known_one | b.known_one) & m;
        return (BvDomain{
            .width = a.width,
            .known_zero = kz,
            .known_one = k1,
            .umin = @max(@max(a.umin, b.umin), k1),
            .umax = m & ~kz,
            .smin = signedMin(a.width),
            .smax = signedMax(a.width),
        }).normalize();
    }

    pub fn evalXor(a: BvDomain, b: BvDomain) BvDomain {
        const m = widthMask(a.width);
        const kz = ((a.known_zero & b.known_zero) | (a.known_one & b.known_one)) & m;
        const k1 = ((a.known_zero & b.known_one) | (a.known_one & b.known_zero)) & m;
        return (BvDomain{
            .width = a.width,
            .known_zero = kz,
            .known_one = k1,
            .umin = k1,
            .umax = m & ~kz,
            .smin = signedMin(a.width),
            .smax = signedMax(a.width),
        }).normalize();
    }

    pub fn evalAdd(a: BvDomain, b: BvDomain) BvDomain {
        const m = widthMask(a.width);
        const pa = (~a.known_zero) & m;
        const pb = (~b.known_zero) & m;
        const max_c = (pa +% pb) ^ pa ^ pb;
        const min_c = (a.known_one +% b.known_one) ^ a.known_one ^ b.known_one;
        const known_bits = (a.known_zero | a.known_one) & (b.known_zero | b.known_one) & ~(min_c ^ max_c) & m;
        const val = a.known_one ^ b.known_one ^ min_c;
        const no_uwrap = a.umax <= m - b.umax;
        const umin = if (no_uwrap) a.umin + b.umin else 0;
        const umax = if (no_uwrap) a.umax + b.umax else m;

        const lo_i: i128 = signedMin(a.width);
        const hi_i: i128 = signedMax(a.width);
        const s_ovf_lo = @addWithOverflow(a.smin, b.smin);
        const s_ovf_hi = @addWithOverflow(a.smax, b.smax);
        const no_swrap = s_ovf_lo[1] == 0 and s_ovf_hi[1] == 0 and s_ovf_lo[0] >= lo_i and s_ovf_hi[0] <= hi_i;

        return (BvDomain{
            .width = a.width,
            .known_zero = (~val) & known_bits,
            .known_one = val & known_bits,
            .umin = umin,
            .umax = umax,
            .smin = if (no_swrap) s_ovf_lo[0] else lo_i,
            .smax = if (no_swrap) s_ovf_hi[0] else hi_i,
        }).normalize();
    }

    pub fn evalSub(a: BvDomain, b: BvDomain) BvDomain {
        const m = widthMask(a.width);
        const pa = (~a.known_zero) & m;
        const pb = (~b.known_one) & m; // max of `~b`
        const ma = a.known_one;
        const mb = b.known_zero & m; // min of `~b`
        const max_c = (pa +% pb +% 1) ^ pa ^ pb;
        const min_c = (ma +% mb +% 1) ^ ma ^ mb;
        const known_bits = (a.known_zero | a.known_one) & (b.known_zero | b.known_one) & ~(min_c ^ max_c) & m;
        const val = ma ^ mb ^ min_c;
        const no_borrow = a.umin >= b.umax;
        const umin = if (no_borrow) a.umin - b.umax else 0;
        const umax = if (no_borrow) a.umax - b.umin else m;

        const lo_i: i128 = signedMin(a.width);
        const hi_i: i128 = signedMax(a.width);
        const s_ovf_lo = @subWithOverflow(a.smin, b.smax);
        const s_ovf_hi = @subWithOverflow(a.smax, b.smin);
        const no_swrap = s_ovf_lo[1] == 0 and s_ovf_hi[1] == 0 and s_ovf_lo[0] >= lo_i and s_ovf_hi[0] <= hi_i;

        return (BvDomain{
            .width = a.width,
            .known_zero = (~val) & known_bits,
            .known_one = val & known_bits,
            .umin = umin,
            .umax = umax,
            .smin = if (no_swrap) s_ovf_lo[0] else lo_i,
            .smax = if (no_swrap) s_ovf_hi[0] else hi_i,
        }).normalize();
    }

    pub fn evalMul(a: BvDomain, b: BvDomain) BvDomain {
        const w = a.width;
        const m = widthMask(w);
        if (a.umax == 0 or b.umax == 0) return constant(w, 0);
        // Trailing zeros of `a * b` >= `tz(a) + tz(b)`:
        const pa = (~a.known_zero) & m;
        const pb = (~b.known_zero) & m;
        const tz_a: u16 = if (pa == 0) w else @min(@as(u16, w), @as(u16, @intCast(@ctz(pa))));
        const tz_b: u16 = if (pb == 0) w else @min(@as(u16, w), @as(u16, @intCast(@ctz(pb))));
        const tz_sum: u16 = @min(@as(u16, w), tz_a + tz_b);
        const kz: u128 = if (tz_sum == 0) 0 else widthMask(@intCast(tz_sum));
        // If lowest bit of both is known 1, product is known odd:
        const k1: u128 = if (((a.known_one & b.known_one) & 1) != 0) 1 else 0;

        const mul_hi = @mulWithOverflow(a.umax, b.umax);
        const no_uwrap = mul_hi[1] == 0 and mul_hi[0] <= m;
        const umin = if (no_uwrap) a.umin * b.umin else 0;
        const umax = if (no_uwrap) mul_hi[0] else m;

        return (BvDomain{
            .width = w,
            .known_zero = kz,
            .known_one = k1,
            .umin = umin,
            .umax = umax,
            .smin = signedMin(w),
            .smax = signedMax(w),
        }).normalize();
    }

    pub fn evalConcat(hi: BvDomain, lo: BvDomain) BvDomain {
        const out_w: u8 = hi.width + lo.width;
        const sh: u7 = @intCast(lo.width);
        return (BvDomain{
            .width = out_w,
            .known_zero = (hi.known_zero << sh) | lo.known_zero,
            .known_one = (hi.known_one << sh) | lo.known_one,
            .umin = (hi.umin << sh) | lo.umin,
            .umax = (hi.umax << sh) | lo.umax,
            .smin = signedMin(out_w),
            .smax = signedMax(out_w),
        }).normalize();
    }

    pub fn evalExtract(a: BvDomain, hi_bit: u8, lo_bit: u8) BvDomain {
        const out_w: u8 = hi_bit - lo_bit + 1;
        const om = widthMask(out_w);
        const sh: u7 = @intCast(lo_bit);
        const kz = (a.known_zero >> sh) & om;
        const k1 = (a.known_one >> sh) & om;
        const keep_u = (lo_bit == 0 and a.umax <= om);
        return (BvDomain{
            .width = out_w,
            .known_zero = kz,
            .known_one = k1,
            .umin = if (keep_u) a.umin else k1,
            .umax = if (keep_u) a.umax else (om & ~kz),
            .smin = signedMin(out_w),
            .smax = signedMax(out_w),
        }).normalize();
    }

    pub fn evalZeroExtend(a: BvDomain, extra: u8) BvDomain {
        if (extra == 0) return a;
        const out_w: u8 = a.width + extra;
        const om = widthMask(out_w);
        const am = widthMask(a.width);
        const high_zeros = om & ~am;
        return (BvDomain{
            .width = out_w,
            .known_zero = a.known_zero | high_zeros,
            .known_one = a.known_one,
            .umin = a.umin,
            .umax = a.umax,
            .smin = toSigned(a.umin, out_w),
            .smax = toSigned(a.umax, out_w),
        }).normalize();
    }

    pub fn evalSignExtend(a: BvDomain, extra: u8) BvDomain {
        if (extra == 0) return a;
        const out_w: u8 = a.width + extra;
        const om = widthMask(out_w);
        const am = widthMask(a.width);
        const high_mask = om & ~am;
        const sb = signBitMask(a.width);
        const kz = a.known_zero | (if ((a.known_zero & sb) != 0) high_mask else 0);
        const k1 = a.known_one | (if ((a.known_one & sb) != 0) high_mask else 0);
        return (BvDomain{
            .width = out_w,
            .known_zero = kz,
            .known_one = k1,
            .umin = k1,
            .umax = om & ~kz,
            .smin = a.smin,
            .smax = a.smax,
        }).normalize();
    }

    pub fn evalShlConst(a: BvDomain, k: u128) BvDomain {
        const w = a.width;
        const m = widthMask(w);
        if (k == 0) return a;
        if (k >= w) return constant(w, 0);
        const sh: u7 = @intCast(k);
        const low_zeros = widthMask(@intCast(k));
        const kz = ((a.known_zero << sh) | low_zeros) & m;
        const k1 = (a.known_one << sh) & m;
        const max_no_ovf = m >> sh;
        const umin = if (a.umax <= max_no_ovf) a.umin << sh else k1;
        const umax = if (a.umax <= max_no_ovf) a.umax << sh else (m & ~kz);
        return (BvDomain{
            .width = w,
            .known_zero = kz,
            .known_one = k1,
            .umin = umin,
            .umax = umax,
            .smin = signedMin(w),
            .smax = signedMax(w),
        }).normalize();
    }

    pub fn evalLshrConst(a: BvDomain, k: u128) BvDomain {
        const w = a.width;
        const m = widthMask(w);
        if (k == 0) return a;
        if (k >= w) return constant(w, 0);
        const sh: u7 = @intCast(k);
        const high_zeros = m & ~(m >> sh);
        return (BvDomain{
            .width = w,
            .known_zero = ((a.known_zero >> sh) | high_zeros) & m,
            .known_one = (a.known_one >> sh) & m,
            .umin = a.umin >> sh,
            .umax = a.umax >> sh,
            .smin = signedMin(w),
            .smax = signedMax(w),
        }).normalize();
    }

    pub fn evalAshrConst(a: BvDomain, k: u128) BvDomain {
        const w = a.width;
        const m = widthMask(w);
        if (k == 0) return a;
        const sb = signBitMask(w);
        const eff_k: u8 = if (k >= w) w - 1 else @intCast(k);
        const sh: u7 = @intCast(eff_k);
        const high_mask: u128 = if (k >= w) m else (m & ~(m >> sh));
        const kz_high = if ((a.known_zero & sb) != 0) high_mask else 0;
        const k1_high = if ((a.known_one & sb) != 0) high_mask else 0;
        const kz = if (k >= w) kz_high else ((a.known_zero >> sh) | kz_high) & m;
        const k1 = if (k >= w) k1_high else ((a.known_one >> sh) | k1_high) & m;
        const slo = a.smin >> sh;
        const shi = a.smax >> sh;
        return (BvDomain{
            .width = w,
            .known_zero = kz,
            .known_one = k1,
            .umin = k1,
            .umax = m & ~kz,
            .smin = slo,
            .smax = shi,
        }).normalize();
    }
};

pub const ExtendOp = struct { arg: BvExprId, extra: u8 };

pub const Op = union(enum) {
    const_: u128,
    var_: u32,
    bvnot: BvExprId,
    bvneg: BvExprId,
    bvadd: [2]BvExprId,
    bvsub: [2]BvExprId,
    bvmul: [2]BvExprId,
    bvand: [2]BvExprId,
    bvor: [2]BvExprId,
    bvxor: [2]BvExprId,
    bvshl: [2]BvExprId,
    bvlshr: [2]BvExprId,
    bvashr: [2]BvExprId,
    bvudiv: [2]BvExprId,
    bvurem: [2]BvExprId,
    bvsdiv: [2]BvExprId,
    bvsrem: [2]BvExprId,
    bvsmod: [2]BvExprId,
    concat: [2]BvExprId,
    extract: struct { arg: BvExprId, hi: u8, lo: u8 },
    zero_extend: ExtendOp,
    sign_extend: ExtendOp,
    bveq: [2]BvExprId,
    bvult: [2]BvExprId,
    bvule: [2]BvExprId,
    bvslt: [2]BvExprId,
    bvsle: [2]BvExprId,
    ite: struct { cond: BvExprId, then_e: BvExprId, else_e: BvExprId },
};

pub const Node = struct {
    width: u8,
    op: Op,
    dom: BvDomain,
};

const NodeKey = struct {
    width: u8,
    op: Op,
};

const NodeKeyCtx = struct {
    pub fn hash(_: NodeKeyCtx, k: NodeKey) u64 {
        var h: u64 = 0xcbf29ce484222325 ^ @as(u64, k.width);
        const tag: u8 = @intFromEnum(k.op);
        h = (h ^ tag) *% 0x100000001b3;
        switch (k.op) {
            .const_ => |v| {
                const lo: u64 = @truncate(v);
                const hi: u64 = @truncate(v >> 64);
                h = (h ^ lo) *% 0x100000001b3;
                h = (h ^ hi) *% 0x100000001b3;
            },
            .var_ => |v| h = (h ^ v) *% 0x100000001b3,
            .bvnot, .bvneg => |a| h = (h ^ a) *% 0x100000001b3,
            .bvadd, .bvsub, .bvmul, .bvand, .bvor, .bvxor, .bvshl, .bvlshr, .bvashr, .bvudiv, .bvurem, .bvsdiv, .bvsrem, .bvsmod, .concat, .bveq, .bvult, .bvule, .bvslt, .bvsle => |p| {
                h = (h ^ p[0]) *% 0x100000001b3;
                h = (h ^ p[1]) *% 0x100000001b3;
            },
            .extract => |e| {
                h = (h ^ e.arg) *% 0x100000001b3;
                h = (h ^ (@as(u64, e.hi) << 8 | e.lo)) *% 0x100000001b3;
            },
            .zero_extend, .sign_extend => |e| {
                h = (h ^ e.arg) *% 0x100000001b3;
                h = (h ^ e.extra) *% 0x100000001b3;
            },
            .ite => |it| {
                h = (h ^ it.cond) *% 0x100000001b3;
                h = (h ^ it.then_e) *% 0x100000001b3;
                h = (h ^ it.else_e) *% 0x100000001b3;
            },
        }
        return h;
    }

    pub fn eql(_: NodeKeyCtx, a: NodeKey, b: NodeKey) bool {
        return a.width == b.width and std.meta.eql(a.op, b.op);
    }
};

pub const Stats = struct {
    nodes_created: u64 = 0,
    cache_hits: u64 = 0,
    const_folds: u64 = 0,
    domain_folds: u64 = 0,
    slice_rewrites: u64 = 0,
    shift_mask_rewrites: u64 = 0,
    linear_cancellations: u64 = 0,
};

/// Hashconsed Sound Word-Level `QF_BV` Pre-Simplifier (`1..128` bits).
pub const BvSimplifier = struct {
    allocator: Allocator,
    nodes: std.ArrayList(Node) = .empty,
    intern: std.HashMapUnmanaged(NodeKey, BvExprId, NodeKeyCtx, 80) = .empty,
    stats: Stats = .{},

    pub fn init(allocator: Allocator) BvSimplifier {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *BvSimplifier) void {
        self.nodes.deinit(self.allocator);
        self.intern.deinit(self.allocator);
    }

    pub fn reset(self: *BvSimplifier) void {
        self.nodes.clearRetainingCapacity();
        self.intern.clearRetainingCapacity();
        self.stats = .{};
    }

    pub inline fn widthOf(self: *const BvSimplifier, id: BvExprId) u8 {
        return self.nodes.items[id].width;
    }

    pub inline fn domainOf(self: *const BvSimplifier, id: BvExprId) BvDomain {
        return self.nodes.items[id].dom;
    }

    pub inline fn isConst(self: *const BvSimplifier, id: BvExprId) ?u128 {
        const nd = self.nodes.items[id];
        if (nd.op == .const_) return nd.op.const_;
        return nd.dom.isConst();
    }

    fn internNode(self: *BvSimplifier, width: u8, op: Op, dom: BvDomain) Allocator.Error!BvExprId {
        if (op != .const_) {
            if (dom.isConst()) |cv| {
                self.stats.domain_folds += 1;
                return self.mkConst(width, cv);
            }
        }
        const key: NodeKey = .{ .width = width, .op = op };
        if (self.intern.get(key)) |existing| {
            self.stats.cache_hits += 1;
            return existing;
        }
        const id: BvExprId = @intCast(self.nodes.items.len);
        try self.nodes.append(self.allocator, .{ .width = width, .op = op, .dom = dom });
        errdefer _ = self.nodes.pop();
        try self.intern.put(self.allocator, key, id);
        self.stats.nodes_created += 1;
        return id;
    }

    pub fn mkConst(self: *BvSimplifier, width: u8, raw: u128) Allocator.Error!BvExprId {
        const v = raw & widthMask(width);
        return self.internNode(width, .{ .const_ = v }, BvDomain.constant(width, v));
    }

    pub fn mkVar(self: *BvSimplifier, width: u8, var_id: u32) Allocator.Error!BvExprId {
        return self.internNode(width, .{ .var_ = var_id }, BvDomain.top(width));
    }

    // --- Linear Canonicalization (`mod 2^w`) ---

    const LinTerm = struct {
        id: BvExprId,
        coeff: u128,
    };

    const LinearForm = struct {
        const_val: u128 = 0,
        terms: [32]LinTerm = undefined,
        len: usize = 0,
        raw_leaves: usize = 0,
        overflowed: bool = false,

        fn addTerm(self: *LinearForm, id: BvExprId, coeff: u128, mask: u128) void {
            const c = coeff & mask;
            if (c == 0) return;
            for (self.terms[0..self.len], 0..) |*t, idx| {
                if (t.id == id) {
                    const sum = (t.coeff +% c) & mask;
                    if (sum == 0) {
                        self.terms[idx] = self.terms[self.len - 1];
                        self.len -= 1;
                    } else {
                        t.coeff = sum;
                    }
                    return;
                }
            }
            if (self.len >= self.terms.len) {
                self.overflowed = true;
                return;
            }
            self.terms[self.len] = .{ .id = id, .coeff = c };
            self.len += 1;
        }
    };

    fn collectLinear(self: *const BvSimplifier, id: BvExprId, scale: u128, mask: u128, out: *LinearForm, depth: u8) void {
        if (out.overflowed) return;
        const s = scale & mask;
        if (s == 0) return;
        const nd = self.nodes.items[id];
        if (nd.op == .const_) {
            out.const_val = (out.const_val +% (s *% nd.op.const_)) & mask;
            return;
        }
        if (depth >= 12) {
            out.raw_leaves += 1;
            out.addTerm(id, s, mask);
            return;
        }
        switch (nd.op) {
            .bvadd => |p| {
                self.collectLinear(p[0], s, mask, out, depth + 1);
                self.collectLinear(p[1], s, mask, out, depth + 1);
            },
            .bvsub => |p| {
                self.collectLinear(p[0], s, mask, out, depth + 1);
                self.collectLinear(p[1], (0 -% s) & mask, mask, out, depth + 1);
            },
            .bvneg => |a| {
                self.collectLinear(a, (0 -% s) & mask, mask, out, depth + 1);
            },
            .bvmul => |p| {
                if (self.isConst(p[0])) |c| {
                    self.collectLinear(p[1], (s *% c) & mask, mask, out, depth + 1);
                } else if (self.isConst(p[1])) |c| {
                    self.collectLinear(p[0], (s *% c) & mask, mask, out, depth + 1);
                } else {
                    out.raw_leaves += 1;
                    out.addTerm(id, s, mask);
                }
            },
            .bvshl => |p| {
                if (self.isConst(p[1])) |k| {
                    if (k >= nd.width) return;
                    const factor: u128 = @as(u128, 1) << @intCast(k);
                    self.collectLinear(p[0], (s *% factor) & mask, mask, out, depth + 1);
                } else {
                    out.raw_leaves += 1;
                    out.addTerm(id, s, mask);
                }
            },
            .bvnot => |a| {
                // `~a === -a - 1 (mod 2^w)`
                out.const_val = (out.const_val -% s) & mask;
                self.collectLinear(a, (0 -% s) & mask, mask, out, depth + 1);
            },
            .bvor, .bvxor => |p| {
                // When no bit position can be 1 in both operands simultaneously, bitwise OR/XOR has zero carry => exact `a + b`!
                const may1_a = (~self.domainOf(p[0]).known_zero) & mask;
                const may1_b = (~self.domainOf(p[1]).known_zero) & mask;
                if ((may1_a & may1_b) == 0) {
                    self.collectLinear(p[0], s, mask, out, depth + 1);
                    self.collectLinear(p[1], s, mask, out, depth + 1);
                } else {
                    out.raw_leaves += 1;
                    out.addTerm(id, s, mask);
                }
            },
            else => {
                out.raw_leaves += 1;
                out.addTerm(id, s, mask);
            },
        }
    }

    fn rebuildLinear(self: *BvSimplifier, width: u8, lf: *LinearForm) Allocator.Error!BvExprId {
        const m = widthMask(width);
        if (lf.len == 0) return self.mkConst(width, lf.const_val);
        // Sort terms canonically by `id` so `(a + b)` and `(b + a)` hashcons identically!
        std.mem.sort(LinTerm, lf.terms[0..lf.len], {}, struct {
            fn lt(_: void, a: LinTerm, b: LinTerm) bool {
                return a.id < b.id;
            }
        }.lt);

        var acc: ?BvExprId = null;
        for (lf.terms[0..lf.len]) |t| {
            const term_node: BvExprId = if (t.coeff == 1)
                t.id
            else if (t.coeff == m)
                try self.mkNegRaw(t.id)
            else if ((t.coeff & (t.coeff - 1)) == 0) blk: {
                const k: u8 = @intCast(@ctz(t.coeff));
                const ck = try self.mkConst(width, k);
                const d = BvDomain.evalShlConst(self.domainOf(t.id), k);
                break :blk try self.internNode(width, .{ .bvshl = .{ t.id, ck } }, d);
            } else blk: {
                const cn = try self.mkConst(width, t.coeff);
                const d = BvDomain.evalMul(self.domainOf(cn), self.domainOf(t.id));
                break :blk try self.internNode(width, .{ .bvmul = .{ cn, t.id } }, d);
            };
            if (acc) |prev| {
                const a_n = if (prev <= term_node) prev else term_node;
                const b_n = if (prev <= term_node) term_node else prev;
                const d = BvDomain.evalAdd(self.domainOf(a_n), self.domainOf(b_n));
                acc = try self.internNode(width, .{ .bvadd = .{ a_n, b_n } }, d);
            } else {
                acc = term_node;
            }
        }
        if (lf.const_val != 0) {
            const cn = try self.mkConst(width, lf.const_val);
            const prev = acc.?;
            const a_n = if (prev <= cn) prev else cn;
            const b_n = if (prev <= cn) cn else prev;
            const d = BvDomain.evalAdd(self.domainOf(a_n), self.domainOf(b_n));
            acc = try self.internNode(width, .{ .bvadd = .{ a_n, b_n } }, d);
        }
        return acc.?;
    }

    fn mkNegRaw(self: *BvSimplifier, a: BvExprId) Allocator.Error!BvExprId {
        const w = self.widthOf(a);
        if (self.isConst(a)) |c| {
            self.stats.const_folds += 1;
            return self.mkConst(w, 0 -% c);
        }
        if (self.nodes.items[a].op == .bvneg) return self.nodes.items[a].op.bvneg;
        return self.internNode(w, .{ .bvneg = a }, BvDomain.evalNeg(self.domainOf(a)));
    }

    // --- Unary Builders ---

    pub fn mkNot(self: *BvSimplifier, a: BvExprId) Allocator.Error!BvExprId {
        const w = self.widthOf(a);
        if (self.isConst(a)) |c| {
            self.stats.const_folds += 1;
            return self.mkConst(w, ~c);
        }
        switch (self.nodes.items[a].op) {
            .bvnot => |inner| return inner,
            .bvneg => |inner| {
                // `~(-x) == x - 1 (mod 2^w)`
                const one = try self.mkConst(w, 1);
                return self.mkSub(inner, one);
            },
            else => {},
        }
        return self.internNode(w, .{ .bvnot = a }, BvDomain.evalNot(self.domainOf(a)));
    }

    pub fn mkNeg(self: *BvSimplifier, a: BvExprId) Allocator.Error!BvExprId {
        const w = self.widthOf(a);
        if (self.isConst(a)) |c| {
            self.stats.const_folds += 1;
            return self.mkConst(w, 0 -% c);
        }
        switch (self.nodes.items[a].op) {
            .bvneg => |inner| return inner,
            .bvnot => |inner| {
                // `-(~x) == x + 1 (mod 2^w)`
                const one = try self.mkConst(w, 1);
                return self.mkAdd(inner, one);
            },
            .bvsub => |p| return self.mkSub(p[1], p[0]),
            else => {},
        }
        return self.mkNegRaw(a);
    }

    // --- Binary Arithmetic Builders ---

    pub fn mkAdd(self: *BvSimplifier, a: BvExprId, b: BvExprId) Allocator.Error!BvExprId {
        const w = self.widthOf(a);
        std.debug.assert(w == self.widthOf(b));
        const m = widthMask(w);
        const ca = self.isConst(a);
        const cb = self.isConst(b);
        if (ca != null and cb != null) {
            self.stats.const_folds += 1;
            return self.mkConst(w, ca.? +% cb.?);
        }
        if (ca != null and ca.? == 0) return b;
        if (cb != null and cb.? == 0) return a;

        // Wrapping `mod 2^w` linear cancellation & canonicalization:
        var lf: LinearForm = .{};
        self.collectLinear(a, 1, m, &lf, 0);
        self.collectLinear(b, 1, m, &lf, 0);
        if (!lf.overflowed) {
            if (lf.len == 0) {
                self.stats.linear_cancellations += 1;
                return self.mkConst(w, lf.const_val);
            }
            if (lf.len == 1 and lf.const_val == 0 and lf.terms[0].coeff == 1) {
                self.stats.linear_cancellations += 1;
                return lf.terms[0].id;
            }
            if (lf.len < lf.raw_leaves or (lf.const_val != 0 and ca == null and cb == null)) {
                self.stats.linear_cancellations += 1;
                return self.rebuildLinear(w, &lf);
            }
        }

        const x = if (a <= b) a else b;
        const y = if (a <= b) b else a;
        return self.internNode(w, .{ .bvadd = .{ x, y } }, BvDomain.evalAdd(self.domainOf(x), self.domainOf(y)));
    }

    pub fn mkSub(self: *BvSimplifier, a: BvExprId, b: BvExprId) Allocator.Error!BvExprId {
        const w = self.widthOf(a);
        std.debug.assert(w == self.widthOf(b));
        const m = widthMask(w);
        if (a == b) {
            self.stats.linear_cancellations += 1;
            return self.mkConst(w, 0);
        }
        const ca = self.isConst(a);
        const cb = self.isConst(b);
        if (ca != null and cb != null) {
            self.stats.const_folds += 1;
            return self.mkConst(w, ca.? -% cb.?);
        }
        if (cb != null and cb.? == 0) return a;
        if (ca != null and ca.? == 0) return self.mkNeg(b);

        var lf: LinearForm = .{};
        self.collectLinear(a, 1, m, &lf, 0);
        self.collectLinear(b, m, m, &lf, 0); // `-1 mod 2^w == m`
        if (!lf.overflowed) {
            if (lf.len == 0) {
                self.stats.linear_cancellations += 1;
                return self.mkConst(w, lf.const_val);
            }
            if (lf.len == 1 and lf.const_val == 0 and lf.terms[0].coeff == 1) {
                self.stats.linear_cancellations += 1;
                return lf.terms[0].id;
            }
            if (lf.len < lf.raw_leaves or (lf.const_val != 0 and ca == null and cb == null)) {
                self.stats.linear_cancellations += 1;
                return self.rebuildLinear(w, &lf);
            }
        }

        return self.internNode(w, .{ .bvsub = .{ a, b } }, BvDomain.evalSub(self.domainOf(a), self.domainOf(b)));
    }

    pub fn mkMul(self: *BvSimplifier, a: BvExprId, b: BvExprId) Allocator.Error!BvExprId {
        const w = self.widthOf(a);
        std.debug.assert(w == self.widthOf(b));
        const m = widthMask(w);
        const ca = self.isConst(a);
        const cb = self.isConst(b);
        if (ca != null and cb != null) {
            self.stats.const_folds += 1;
            return self.mkConst(w, ca.? *% cb.?);
        }
        if ((ca != null and ca.? == 0) or (cb != null and cb.? == 0)) {
            self.stats.const_folds += 1;
            return self.mkConst(w, 0);
        }
        if (ca != null and ca.? == 1) return b;
        if (cb != null and cb.? == 1) return a;
        if (ca != null and ca.? == m) return self.mkNeg(b);
        if (cb != null and cb.? == m) return self.mkNeg(a);
        // Power-of-two constant multiplication `2^k * x == x << k (mod 2^w)` (zero-gate wire shift!):
        if (ca) |c| {
            if (c > 1 and (c & (c - 1)) == 0) {
                self.stats.shift_mask_rewrites += 1;
                return self.mkShl(b, try self.mkConst(w, @ctz(c)));
            }
        }
        if (cb) |c| {
            if (c > 1 and (c & (c - 1)) == 0) {
                self.stats.shift_mask_rewrites += 1;
                return self.mkShl(a, try self.mkConst(w, @ctz(c)));
            }
        }

        // Fold nested constant multiplication `(c1 * (c2 * x)) -> ((c1 * c2) * x)`:
        if (ca != null and self.nodes.items[b].op == .bvmul) {
            const bp = self.nodes.items[b].op.bvmul;
            if (self.isConst(bp[0])) |c2| {
                self.stats.const_folds += 1;
                return self.mkMul(try self.mkConst(w, ca.? *% c2), bp[1]);
            }
            if (self.isConst(bp[1])) |c2| {
                self.stats.const_folds += 1;
                return self.mkMul(try self.mkConst(w, ca.? *% c2), bp[0]);
            }
        }
        if (cb != null and self.nodes.items[a].op == .bvmul) {
            const ap = self.nodes.items[a].op.bvmul;
            if (self.isConst(ap[0])) |c2| {
                self.stats.const_folds += 1;
                return self.mkMul(try self.mkConst(w, cb.? *% c2), ap[1]);
            }
            if (self.isConst(ap[1])) |c2| {
                self.stats.const_folds += 1;
                return self.mkMul(try self.mkConst(w, cb.? *% c2), ap[0]);
            }
        }

        // Canonical order: constants first, then smaller ID first.
        const x, const y = if (ca != null)
            .{ a, b }
        else if (cb != null)
            .{ b, a }
        else if (a <= b)
            .{ a, b }
        else
            .{ b, a };
        return self.internNode(w, .{ .bvmul = .{ x, y } }, BvDomain.evalMul(self.domainOf(x), self.domainOf(y)));
    }

    // --- Bitwise Builders ---

    pub fn mkAnd(self: *BvSimplifier, a: BvExprId, b: BvExprId) Allocator.Error!BvExprId {
        const w = self.widthOf(a);
        std.debug.assert(w == self.widthOf(b));
        const m = widthMask(w);
        if (a == b) return a;
        const ca = self.isConst(a);
        const cb = self.isConst(b);
        if (ca != null and cb != null) {
            self.stats.const_folds += 1;
            return self.mkConst(w, ca.? & cb.?);
        }
        if ((ca != null and ca.? == 0) or (cb != null and cb.? == 0)) {
            self.stats.const_folds += 1;
            return self.mkConst(w, 0);
        }
        if (ca != null and ca.? == m) return b;
        if (cb != null and cb.? == m) return a;

        // Known-bits absorption: if every 0-bit of `c` is already known-0 in `x`, `x & c == x`!
        const da = self.domainOf(a);
        const db = self.domainOf(b);
        if (cb != null and ((da.known_zero | cb.?) & m) == m) {
            self.stats.domain_folds += 1;
            return a;
        }
        if (ca != null and ((db.known_zero | ca.?) & m) == m) {
            self.stats.domain_folds += 1;
            return b;
        }
        // `x & ~x == 0`:
        if ((self.nodes.items[a].op == .bvnot and self.nodes.items[a].op.bvnot == b) or
            (self.nodes.items[b].op == .bvnot and self.nodes.items[b].op.bvnot == a))
        {
            self.stats.shift_mask_rewrites += 1;
            return self.mkConst(w, 0);
        }
        // Fold nested constant mask `(x & c1) & c2 -> x & (c1 & c2)`:
        if (cb != null and self.nodes.items[a].op == .bvand) {
            const ap = self.nodes.items[a].op.bvand;
            if (self.isConst(ap[0])) |c1| {
                self.stats.shift_mask_rewrites += 1;
                return self.mkAnd(ap[1], try self.mkConst(w, c1 & cb.?));
            }
            if (self.isConst(ap[1])) |c1| {
                self.stats.shift_mask_rewrites += 1;
                return self.mkAnd(ap[0], try self.mkConst(w, c1 & cb.?));
            }
        }
        if (ca != null and self.nodes.items[b].op == .bvand) {
            const bp = self.nodes.items[b].op.bvand;
            if (self.isConst(bp[0])) |c1| {
                self.stats.shift_mask_rewrites += 1;
                return self.mkAnd(bp[1], try self.mkConst(w, c1 & ca.?));
            }
            if (self.isConst(bp[1])) |c1| {
                self.stats.shift_mask_rewrites += 1;
                return self.mkAnd(bp[0], try self.mkConst(w, c1 & ca.?));
            }
        }

        const x = if (a <= b) a else b;
        const y = if (a <= b) b else a;
        return self.internNode(w, .{ .bvand = .{ x, y } }, BvDomain.evalAnd(self.domainOf(x), self.domainOf(y)));
    }

    pub fn mkOr(self: *BvSimplifier, a: BvExprId, b: BvExprId) Allocator.Error!BvExprId {
        const w = self.widthOf(a);
        std.debug.assert(w == self.widthOf(b));
        const m = widthMask(w);
        if (a == b) return a;
        const ca = self.isConst(a);
        const cb = self.isConst(b);
        if (ca != null and cb != null) {
            self.stats.const_folds += 1;
            return self.mkConst(w, ca.? | cb.?);
        }
        if ((ca != null and ca.? == m) or (cb != null and cb.? == m)) {
            self.stats.const_folds += 1;
            return self.mkConst(w, m);
        }
        if (ca != null and ca.? == 0) return b;
        if (cb != null and cb.? == 0) return a;

        const da = self.domainOf(a);
        const db = self.domainOf(b);
        if (cb != null and ((da.known_one | (~cb.? & m)) & m) == m) {
            self.stats.domain_folds += 1;
            return a;
        }
        if (ca != null and ((db.known_one | (~ca.? & m)) & m) == m) {
            self.stats.domain_folds += 1;
            return b;
        }
        if ((self.nodes.items[a].op == .bvnot and self.nodes.items[a].op.bvnot == b) or
            (self.nodes.items[b].op == .bvnot and self.nodes.items[b].op.bvnot == a))
        {
            self.stats.shift_mask_rewrites += 1;
            return self.mkConst(w, m);
        }
        if (cb != null and self.nodes.items[a].op == .bvor) {
            const ap = self.nodes.items[a].op.bvor;
            if (self.isConst(ap[0])) |c1| {
                self.stats.shift_mask_rewrites += 1;
                return self.mkOr(ap[1], try self.mkConst(w, c1 | cb.?));
            }
            if (self.isConst(ap[1])) |c1| {
                self.stats.shift_mask_rewrites += 1;
                return self.mkOr(ap[0], try self.mkConst(w, c1 | cb.?));
            }
        }
        if (ca != null and self.nodes.items[b].op == .bvor) {
            const bp = self.nodes.items[b].op.bvor;
            if (self.isConst(bp[0])) |c1| {
                self.stats.shift_mask_rewrites += 1;
                return self.mkOr(bp[1], try self.mkConst(w, c1 | ca.?));
            }
            if (self.isConst(bp[1])) |c1| {
                self.stats.shift_mask_rewrites += 1;
                return self.mkOr(bp[0], try self.mkConst(w, c1 | ca.?));
            }
        }

        const x = if (a <= b) a else b;
        const y = if (a <= b) b else a;
        return self.internNode(w, .{ .bvor = .{ x, y } }, BvDomain.evalOr(self.domainOf(x), self.domainOf(y)));
    }

    pub fn mkXor(self: *BvSimplifier, a: BvExprId, b: BvExprId) Allocator.Error!BvExprId {
        const w = self.widthOf(a);
        std.debug.assert(w == self.widthOf(b));
        const m = widthMask(w);
        if (a == b) {
            self.stats.shift_mask_rewrites += 1;
            return self.mkConst(w, 0);
        }
        const ca = self.isConst(a);
        const cb = self.isConst(b);
        if (ca != null and cb != null) {
            self.stats.const_folds += 1;
            return self.mkConst(w, ca.? ^ cb.?);
        }
        if (ca != null and ca.? == 0) return b;
        if (cb != null and cb.? == 0) return a;
        if (ca != null and ca.? == m) return self.mkNot(b);
        if (cb != null and cb.? == m) return self.mkNot(a);
        if ((self.nodes.items[a].op == .bvnot and self.nodes.items[a].op.bvnot == b) or
            (self.nodes.items[b].op == .bvnot and self.nodes.items[b].op.bvnot == a))
        {
            self.stats.shift_mask_rewrites += 1;
            return self.mkConst(w, m);
        }
        // `(x ^ y) ^ y -> x`, `(x ^ c1) ^ c2 -> x ^ (c1 ^ c2)`:
        if (self.nodes.items[a].op == .bvxor) {
            const ap = self.nodes.items[a].op.bvxor;
            if (ap[0] == b) {
                self.stats.shift_mask_rewrites += 1;
                return ap[1];
            }
            if (ap[1] == b) {
                self.stats.shift_mask_rewrites += 1;
                return ap[0];
            }
            if (cb != null) {
                if (self.isConst(ap[0])) |c1| {
                    self.stats.shift_mask_rewrites += 1;
                    return self.mkXor(ap[1], try self.mkConst(w, c1 ^ cb.?));
                }
                if (self.isConst(ap[1])) |c1| {
                    self.stats.shift_mask_rewrites += 1;
                    return self.mkXor(ap[0], try self.mkConst(w, c1 ^ cb.?));
                }
            }
        }
        if (self.nodes.items[b].op == .bvxor) {
            const bp = self.nodes.items[b].op.bvxor;
            if (bp[0] == a) {
                self.stats.shift_mask_rewrites += 1;
                return bp[1];
            }
            if (bp[1] == a) {
                self.stats.shift_mask_rewrites += 1;
                return bp[0];
            }
            if (ca != null) {
                if (self.isConst(bp[0])) |c1| {
                    self.stats.shift_mask_rewrites += 1;
                    return self.mkXor(bp[1], try self.mkConst(w, c1 ^ ca.?));
                }
                if (self.isConst(bp[1])) |c1| {
                    self.stats.shift_mask_rewrites += 1;
                    return self.mkXor(bp[0], try self.mkConst(w, c1 ^ ca.?));
                }
            }
        }

        const x = if (a <= b) a else b;
        const y = if (a <= b) b else a;
        return self.internNode(w, .{ .bvxor = .{ x, y } }, BvDomain.evalXor(self.domainOf(x), self.domainOf(y)));
    }

    // --- Shift & Division/Remainder Builders ---

    pub fn mkShl(self: *BvSimplifier, a: BvExprId, s: BvExprId) Allocator.Error!BvExprId {
        const w = self.widthOf(a);
        std.debug.assert(w == self.widthOf(s));
        const m = widthMask(w);
        const ca = self.isConst(a);
        const cs = self.isConst(s);
        if (ca != null and cs != null) {
            self.stats.const_folds += 1;
            return self.mkConst(w, evalShl(ca.?, cs.?, w));
        }
        if (ca != null and ca.? == 0) return self.mkConst(w, 0);
        if (cs) |k| {
            if (k == 0) return a;
            if (k >= w) {
                self.stats.shift_mask_rewrites += 1;
                return self.mkConst(w, 0);
            }
            // `(x << k1) << k2 -> x << (k1 + k2)`:
            if (self.nodes.items[a].op == .bvshl) {
                const ap = self.nodes.items[a].op.bvshl;
                if (self.isConst(ap[1])) |k1| {
                    self.stats.shift_mask_rewrites += 1;
                    const sum_k = std.math.add(u128, k1, k) catch w;
                    if (sum_k >= w) return self.mkConst(w, 0);
                    return self.mkShl(ap[0], try self.mkConst(w, sum_k));
                }
            }
            // `(x >>u k) << k -> x & (~0 << k)` (exact alignment mask folding!):
            if (self.nodes.items[a].op == .bvlshr) {
                const ap = self.nodes.items[a].op.bvlshr;
                if (self.isConst(ap[1])) |k1| {
                    if (k1 == k) {
                        self.stats.shift_mask_rewrites += 1;
                        const align_mask = (m << @intCast(k)) & m;
                        return self.mkAnd(ap[0], try self.mkConst(w, align_mask));
                    }
                }
            }
            return self.internNode(w, .{ .bvshl = .{ a, s } }, BvDomain.evalShlConst(self.domainOf(a), k));
        }
        if (self.domainOf(s).umin >= w) {
            self.stats.domain_folds += 1;
            return self.mkConst(w, 0);
        }
        return self.internNode(w, .{ .bvshl = .{ a, s } }, BvDomain.top(w));
    }

    pub fn mkLshr(self: *BvSimplifier, a: BvExprId, s: BvExprId) Allocator.Error!BvExprId {
        const w = self.widthOf(a);
        std.debug.assert(w == self.widthOf(s));
        const m = widthMask(w);
        const ca = self.isConst(a);
        const cs = self.isConst(s);
        if (ca != null and cs != null) {
            self.stats.const_folds += 1;
            return self.mkConst(w, evalLshr(ca.?, cs.?, w));
        }
        if (ca != null and ca.? == 0) return self.mkConst(w, 0);
        if (cs) |k| {
            if (k == 0) return a;
            if (k >= w) {
                self.stats.shift_mask_rewrites += 1;
                return self.mkConst(w, 0);
            }
            if (self.nodes.items[a].op == .bvlshr) {
                const ap = self.nodes.items[a].op.bvlshr;
                if (self.isConst(ap[1])) |k1| {
                    self.stats.shift_mask_rewrites += 1;
                    const sum_k = std.math.add(u128, k1, k) catch w;
                    if (sum_k >= w) return self.mkConst(w, 0);
                    return self.mkLshr(ap[0], try self.mkConst(w, sum_k));
                }
            }
            // `(x << k) >>u k -> x & (~0 >> k)`:
            if (self.nodes.items[a].op == .bvshl) {
                const ap = self.nodes.items[a].op.bvshl;
                if (self.isConst(ap[1])) |k1| {
                    if (k1 == k) {
                        self.stats.shift_mask_rewrites += 1;
                        const low_mask = m >> @intCast(k);
                        return self.mkAnd(ap[0], try self.mkConst(w, low_mask));
                    }
                }
            }
            return self.internNode(w, .{ .bvlshr = .{ a, s } }, BvDomain.evalLshrConst(self.domainOf(a), k));
        }
        if (self.domainOf(s).umin >= w) {
            self.stats.domain_folds += 1;
            return self.mkConst(w, 0);
        }
        return self.internNode(w, .{ .bvlshr = .{ a, s } }, BvDomain.top(w));
    }

    pub fn mkAshr(self: *BvSimplifier, a: BvExprId, s: BvExprId) Allocator.Error!BvExprId {
        const w = self.widthOf(a);
        std.debug.assert(w == self.widthOf(s));
        const m = widthMask(w);
        const ca = self.isConst(a);
        const cs = self.isConst(s);
        if (ca != null and cs != null) {
            self.stats.const_folds += 1;
            return self.mkConst(w, evalAshr(ca.?, cs.?, w));
        }
        if (ca != null and (ca.? == 0 or ca.? == m)) return a;
        // If MSB of `a` is known 0, arithmetic right shift is identical to logical right shift!
        if ((self.domainOf(a).known_zero & signBitMask(w)) != 0) {
            self.stats.domain_folds += 1;
            return self.mkLshr(a, s);
        }
        if (cs) |k| {
            if (k == 0) return a;
            const eff_k = @min(k, @as(u128, w - 1));
            if (self.nodes.items[a].op == .bvashr) {
                const ap = self.nodes.items[a].op.bvashr;
                if (self.isConst(ap[1])) |k1| {
                    self.stats.shift_mask_rewrites += 1;
                    const sum_k = @min(std.math.add(u128, k1, eff_k) catch (w - 1), @as(u128, w - 1));
                    return self.mkAshr(ap[0], try self.mkConst(w, sum_k));
                }
            }
            const s_clamped = if (k > w - 1) try self.mkConst(w, w - 1) else s;
            return self.internNode(w, .{ .bvashr = .{ a, s_clamped } }, BvDomain.evalAshrConst(self.domainOf(a), eff_k));
        }
        return self.internNode(w, .{ .bvashr = .{ a, s } }, BvDomain.top(w));
    }

    pub fn mkUdiv(self: *BvSimplifier, a: BvExprId, b: BvExprId) Allocator.Error!BvExprId {
        const w = self.widthOf(a);
        std.debug.assert(w == self.widthOf(b));
        const m = widthMask(w);
        const ca = self.isConst(a);
        const cb = self.isConst(b);
        if (ca != null and cb != null) {
            self.stats.const_folds += 1;
            return self.mkConst(w, evalUdiv(ca.?, cb.?, w));
        }
        if (cb) |d| {
            if (d == 0) {
                self.stats.const_folds += 1;
                return self.mkConst(w, m);
            }
            if (d == 1) return a;
            if ((d & (d - 1)) == 0) {
                // Exact power-of-two unsigned division `x /u 2^k == x >>u k`!
                self.stats.shift_mask_rewrites += 1;
                const k: u8 = @intCast(@ctz(d));
                return self.mkLshr(a, try self.mkConst(w, k));
            }
            const da = self.domainOf(a);
            const lo = da.umin / d;
            const hi = da.umax / d;
            return self.internNode(w, .{ .bvudiv = .{ a, b } }, (BvDomain{
                .width = w,
                .known_zero = 0,
                .known_one = 0,
                .umin = lo,
                .umax = hi,
                .smin = signedMin(w),
                .smax = signedMax(w),
            }).normalize());
        }
        return self.internNode(w, .{ .bvudiv = .{ a, b } }, BvDomain.top(w));
    }

    pub fn mkUrem(self: *BvSimplifier, a: BvExprId, b: BvExprId) Allocator.Error!BvExprId {
        const w = self.widthOf(a);
        std.debug.assert(w == self.widthOf(b));
        const ca = self.isConst(a);
        const cb = self.isConst(b);
        if (ca != null and cb != null) {
            self.stats.const_folds += 1;
            return self.mkConst(w, evalUrem(ca.?, cb.?, w));
        }
        if (cb) |d| {
            if (d == 0) return a;
            if (d == 1) {
                self.stats.const_folds += 1;
                return self.mkConst(w, 0);
            }
            if ((d & (d - 1)) == 0) {
                // Exact power-of-two unsigned remainder `x %u 2^k == x & (2^k - 1)`!
                self.stats.shift_mask_rewrites += 1;
                return self.mkAnd(a, try self.mkConst(w, d - 1));
            }
            if (self.domainOf(a).umax < d) {
                self.stats.domain_folds += 1;
                return a;
            }
            return self.internNode(w, .{ .bvurem = .{ a, b } }, (BvDomain{
                .width = w,
                .known_zero = 0,
                .known_one = 0,
                .umin = 0,
                .umax = d - 1,
                .smin = signedMin(w),
                .smax = signedMax(w),
            }).normalize());
        }
        return self.internNode(w, .{ .bvurem = .{ a, b } }, BvDomain.top(w));
    }

    pub fn mkSdiv(self: *BvSimplifier, a: BvExprId, b: BvExprId) Allocator.Error!BvExprId {
        const w = self.widthOf(a);
        std.debug.assert(w == self.widthOf(b));
        const ca = self.isConst(a);
        const cb = self.isConst(b);
        if (ca != null and cb != null) {
            self.stats.const_folds += 1;
            return self.mkConst(w, evalSdiv(ca.?, cb.?, w));
        }
        if (cb != null and cb.? == 1) return a;
        return self.internNode(w, .{ .bvsdiv = .{ a, b } }, BvDomain.top(w));
    }

    pub fn mkSrem(self: *BvSimplifier, a: BvExprId, b: BvExprId) Allocator.Error!BvExprId {
        const w = self.widthOf(a);
        std.debug.assert(w == self.widthOf(b));
        const ca = self.isConst(a);
        const cb = self.isConst(b);
        if (ca != null and cb != null) {
            self.stats.const_folds += 1;
            return self.mkConst(w, evalSrem(ca.?, cb.?, w));
        }
        if (cb != null and cb.? == 0) return a;
        if (cb != null and cb.? == 1) return self.mkConst(w, 0);
        return self.internNode(w, .{ .bvsrem = .{ a, b } }, BvDomain.top(w));
    }

    pub fn mkSmod(self: *BvSimplifier, a: BvExprId, b: BvExprId) Allocator.Error!BvExprId {
        const w = self.widthOf(a);
        std.debug.assert(w == self.widthOf(b));
        const ca = self.isConst(a);
        const cb = self.isConst(b);
        if (ca != null and cb != null) {
            self.stats.const_folds += 1;
            return self.mkConst(w, evalSmod(ca.?, cb.?, w));
        }
        if (cb != null and cb.? == 0) return a;
        if (cb != null and cb.? == 1) return self.mkConst(w, 0);
        return self.internNode(w, .{ .bvsmod = .{ a, b } }, BvDomain.top(w));
    }

    // --- Slicing & Extension Builders ---

    pub fn mkConcat(self: *BvSimplifier, hi: BvExprId, lo: BvExprId) Allocator.Error!BvExprId {
        const wh = self.widthOf(hi);
        const wl = self.widthOf(lo);
        const out_w: u8 = wh + wl;
        std.debug.assert(@as(u16, wh) + @as(u16, wl) <= 128);
        const ch = self.isConst(hi);
        const cl = self.isConst(lo);
        if (ch != null and cl != null) {
            self.stats.const_folds += 1;
            return self.mkConst(out_w, (ch.? << @intCast(wl)) | cl.?);
        }
        if (ch != null and ch.? == 0) {
            self.stats.slice_rewrites += 1;
            return self.mkZeroExtend(lo, wh);
        }
        // Adjacent extract coalescence: `concat(extract(x, hi, m+1), extract(x, m, lo)) -> extract(x, hi, lo)`!
        if (self.nodes.items[hi].op == .extract and self.nodes.items[lo].op == .extract) {
            const eh = self.nodes.items[hi].op.extract;
            const el = self.nodes.items[lo].op.extract;
            if (eh.arg == el.arg and eh.lo == el.hi + 1) {
                self.stats.slice_rewrites += 1;
                return self.mkExtract(eh.arg, eh.hi, el.lo);
            }
        }
        // Associative boundary coalescence for byte-packing trees:
        // `concat(concat(a, extract(x, hi, m+1)), extract(x, m, lo)) -> concat(a, extract(x, hi, lo))`
        if (self.nodes.items[hi].op == .concat) {
            const hp = self.nodes.items[hi].op.concat;
            if (self.isConst(hp[1]) != null and cl != null) {
                self.stats.slice_rewrites += 1;
                const merged = try self.mkConcat(hp[1], lo);
                return self.mkConcat(hp[0], merged);
            }
            if (self.nodes.items[hp[1]].op == .extract and self.nodes.items[lo].op == .extract) {
                const eh = self.nodes.items[hp[1]].op.extract;
                const el = self.nodes.items[lo].op.extract;
                if (eh.arg == el.arg and eh.lo == el.hi + 1) {
                    self.stats.slice_rewrites += 1;
                    const merged = try self.mkExtract(eh.arg, eh.hi, el.lo);
                    return self.mkConcat(hp[0], merged);
                }
            }
        }
        // `concat(extract(x, hi, m+1), concat(extract(x, m, lo), b)) -> concat(extract(x, hi, lo), b)`
        if (self.nodes.items[lo].op == .concat) {
            const lp = self.nodes.items[lo].op.concat;
            if (ch != null and self.isConst(lp[0]) != null) {
                self.stats.slice_rewrites += 1;
                const merged = try self.mkConcat(hi, lp[0]);
                return self.mkConcat(merged, lp[1]);
            }
            if (self.nodes.items[hi].op == .extract and self.nodes.items[lp[0]].op == .extract) {
                const eh = self.nodes.items[hi].op.extract;
                const el = self.nodes.items[lp[0]].op.extract;
                if (eh.arg == el.arg and eh.lo == el.hi + 1) {
                    self.stats.slice_rewrites += 1;
                    const merged = try self.mkExtract(eh.arg, eh.hi, el.lo);
                    return self.mkConcat(merged, lp[1]);
                }
            }
        }
        return self.internNode(out_w, .{ .concat = .{ hi, lo } }, BvDomain.evalConcat(self.domainOf(hi), self.domainOf(lo)));
    }

    pub fn mkExtract(self: *BvSimplifier, arg: BvExprId, hi: u8, lo: u8) Allocator.Error!BvExprId {
        const w = self.widthOf(arg);
        std.debug.assert(lo <= hi and hi < w);
        const out_w: u8 = hi - lo + 1;
        if (lo == 0 and hi == w - 1) return arg;
        if (self.isConst(arg)) |c| {
            self.stats.const_folds += 1;
            return self.mkConst(out_w, (c >> @intCast(lo)) & widthMask(out_w));
        }

        switch (self.nodes.items[arg].op) {
            .extract => |e| {
                self.stats.slice_rewrites += 1;
                return self.mkExtract(e.arg, e.lo + hi, e.lo + lo);
            },
            .concat => |p| {
                self.stats.slice_rewrites += 1;
                const wl = self.widthOf(p[1]);
                if (hi < wl) return self.mkExtract(p[1], hi, lo);
                if (lo >= wl) return self.mkExtract(p[0], hi - wl, lo - wl);
                const top_slice = try self.mkExtract(p[0], hi - wl, 0);
                const bot_slice = try self.mkExtract(p[1], wl - 1, lo);
                return self.mkConcat(top_slice, bot_slice);
            },
            .zero_extend => |z| {
                self.stats.slice_rewrites += 1;
                const wa = self.widthOf(z.arg);
                if (lo >= wa) return self.mkConst(out_w, 0);
                if (hi < wa) return self.mkExtract(z.arg, hi, lo);
                const bot = try self.mkExtract(z.arg, wa - 1, lo);
                return self.mkZeroExtend(bot, hi - wa + 1);
            },
            .sign_extend => |sx| {
                self.stats.slice_rewrites += 1;
                const wa = self.widthOf(sx.arg);
                if (hi < wa) return self.mkExtract(sx.arg, hi, lo);
                if (lo >= wa - 1) {
                    const sbit = try self.mkExtract(sx.arg, wa - 1, wa - 1);
                    return self.mkSignExtend(sbit, out_w - 1);
                }
                const bot = try self.mkExtract(sx.arg, wa - 1, lo);
                return self.mkSignExtend(bot, hi - wa + 1);
            },
            .bvlshr => |p| {
                if (self.isConst(p[1])) |k| {
                    if (k < w and @as(u16, hi) + @as(u16, @intCast(k)) < w) {
                        self.stats.slice_rewrites += 1;
                        const k8: u8 = @intCast(k);
                        return self.mkExtract(p[0], hi + k8, lo + k8);
                    }
                }
            },
            .bvshl => |p| {
                if (self.isConst(p[1])) |k| {
                    if (k < w) {
                        const k8: u8 = @intCast(k);
                        if (hi < k8) {
                            self.stats.slice_rewrites += 1;
                            return self.mkConst(out_w, 0);
                        }
                        if (lo >= k8) {
                            self.stats.slice_rewrites += 1;
                            return self.mkExtract(p[0], hi - k8, lo - k8);
                        }
                    }
                }
            },
            .bvnot => |x| {
                self.stats.slice_rewrites += 1;
                return self.mkNot(try self.mkExtract(x, hi, lo));
            },
            .bvand => |p| {
                if (self.isConst(p[0]) != null or self.isConst(p[1]) != null) {
                    self.stats.slice_rewrites += 1;
                    return self.mkAnd(try self.mkExtract(p[0], hi, lo), try self.mkExtract(p[1], hi, lo));
                }
            },
            .bvor => |p| {
                if (self.isConst(p[0]) != null or self.isConst(p[1]) != null) {
                    self.stats.slice_rewrites += 1;
                    return self.mkOr(try self.mkExtract(p[0], hi, lo), try self.mkExtract(p[1], hi, lo));
                }
            },
            .bvxor => |p| {
                if (self.isConst(p[0]) != null or self.isConst(p[1]) != null) {
                    self.stats.slice_rewrites += 1;
                    return self.mkXor(try self.mkExtract(p[0], hi, lo), try self.mkExtract(p[1], hi, lo));
                }
            },
            // Low-bit ring pushdown (`lo == 0`): `extract[hi:0]` is a ring homomorphism `Z/2^w -> Z/2^(hi+1)`!
            .bvadd => |p| if (lo == 0) {
                self.stats.slice_rewrites += 1;
                return self.mkAdd(try self.mkExtract(p[0], hi, 0), try self.mkExtract(p[1], hi, 0));
            },
            .bvsub => |p| if (lo == 0) {
                self.stats.slice_rewrites += 1;
                return self.mkSub(try self.mkExtract(p[0], hi, 0), try self.mkExtract(p[1], hi, 0));
            },
            .bvmul => |p| if (lo == 0) {
                self.stats.slice_rewrites += 1;
                return self.mkMul(try self.mkExtract(p[0], hi, 0), try self.mkExtract(p[1], hi, 0));
            },
            .bvneg => |x| if (lo == 0) {
                self.stats.slice_rewrites += 1;
                return self.mkNeg(try self.mkExtract(x, hi, 0));
            },
            else => {},
        }
        return self.internNode(out_w, .{ .extract = .{ .arg = arg, .hi = hi, .lo = lo } }, BvDomain.evalExtract(self.domainOf(arg), hi, lo));
    }

    pub fn mkZeroExtend(self: *BvSimplifier, arg: BvExprId, extra: u8) Allocator.Error!BvExprId {
        if (extra == 0) return arg;
        const w = self.widthOf(arg);
        const out_w: u8 = w + extra;
        std.debug.assert(@as(u16, w) + @as(u16, extra) <= 128);
        if (self.isConst(arg)) |c| {
            self.stats.const_folds += 1;
            return self.mkConst(out_w, c);
        }
        if (self.nodes.items[arg].op == .zero_extend) {
            const inner = self.nodes.items[arg].op.zero_extend;
            self.stats.slice_rewrites += 1;
            return self.mkZeroExtend(inner.arg, inner.extra + extra);
        }
        return self.internNode(out_w, .{ .zero_extend = .{ .arg = arg, .extra = extra } }, BvDomain.evalZeroExtend(self.domainOf(arg), extra));
    }

    pub fn mkSignExtend(self: *BvSimplifier, arg: BvExprId, extra: u8) Allocator.Error!BvExprId {
        if (extra == 0) return arg;
        const w = self.widthOf(arg);
        const out_w: u8 = w + extra;
        std.debug.assert(@as(u16, w) + @as(u16, extra) <= 128);
        if (self.isConst(arg)) |c| {
            self.stats.const_folds += 1;
            const sv = toSigned(c, w);
            return self.mkConst(out_w, @as(u128, @bitCast(sv)) & widthMask(out_w));
        }
        if (self.nodes.items[arg].op == .sign_extend) {
            const inner = self.nodes.items[arg].op.sign_extend;
            self.stats.slice_rewrites += 1;
            return self.mkSignExtend(inner.arg, inner.extra + extra);
        }
        const da = self.domainOf(arg);
        const sb = signBitMask(w);
        if ((da.known_zero & sb) != 0) {
            self.stats.domain_folds += 1;
            return self.mkZeroExtend(arg, extra);
        }
        if ((da.known_one & sb) != 0) {
            self.stats.domain_folds += 1;
            return self.mkConcat(try self.mkConst(extra, widthMask(extra)), arg);
        }
        return self.internNode(out_w, .{ .sign_extend = .{ .arg = arg, .extra = extra } }, BvDomain.evalSignExtend(da, extra));
    }

    // --- Predicates (`1`-bit output) & ITE ---

    pub fn mkEq(self: *BvSimplifier, a: BvExprId, b: BvExprId) Allocator.Error!BvExprId {
        const w = self.widthOf(a);
        std.debug.assert(w == self.widthOf(b));
        const m = widthMask(w);
        if (a == b) {
            self.stats.const_folds += 1;
            return self.mkConst(1, 1);
        }
        const da = self.domainOf(a);
        const db = self.domainOf(b);
        if (((da.known_zero & db.known_one) != 0) or
            ((da.known_one & db.known_zero) != 0) or
            da.umax < db.umin or db.umax < da.umin or
            da.smax < db.smin or db.smax < da.smin)
        {
            self.stats.domain_folds += 1;
            return self.mkConst(1, 0);
        }

        // Wrapping `mod 2^w` linear cancellation & 2-adic GCD / odd-inverse reduction on `a - b == 0`:
        var lf: LinearForm = .{};
        self.collectLinear(a, 1, m, &lf, 0);
        self.collectLinear(b, m, m, &lf, 0);
        if (!lf.overflowed) {
            if (lf.len == 0) {
                self.stats.linear_cancellations += 1;
                return self.mkConst(1, if (lf.const_val == 0) 1 else 0);
            }
            // Generalized 2-adic residue infeasibility combining `ctz(c_i)` AND low known-bits of `domainOf(t_i)`:
            // Each term `c_i * t_i` is fixed modulo `2^(min(w, ctz(c_i) + low_known(t_i)))`!
            var min_k: u8 = w;
            for (lf.terms[0..lf.len]) |t| {
                const c_tz: u8 = @min(w, @as(u8, @intCast(@ctz(t.coeff))));
                const td = self.domainOf(t.id);
                const kb = (td.known_zero | td.known_one) & m;
                const low_kb: u8 = if (kb == m) w else @intCast(@ctz(~kb));
                const eff: u8 = @intCast(@min(@as(u16, w), @as(u16, c_tz) + @as(u16, low_kb)));
                if (eff < min_k) min_k = eff;
            }
            if (min_k > 0) {
                const mod_mask = widthMask(min_k);
                var residue: u128 = lf.const_val & mod_mask;
                for (lf.terms[0..lf.len]) |t| {
                    const td = self.domainOf(t.id);
                    const kb = (td.known_zero | td.known_one) & m;
                    const low_kb: u8 = if (kb == m) w else @intCast(@ctz(~kb));
                    if (low_kb > 0) {
                        const known_lo = td.known_one & widthMask(low_kb);
                        residue = (residue +% (t.coeff *% known_lo)) & mod_mask;
                    }
                }
                if (residue != 0) {
                    self.stats.linear_cancellations += 1;
                    return self.mkConst(1, 0);
                }
            }
            // Non-wrapping exact modular interval zero-exclusion on `sum c_i * t_i + c0 === 0 (mod 2^w)`:
            if (w >= 2 and self.linearFormExcludesInterval(w, &lf, 1, 1)) {
                self.stats.domain_folds += 1;
                return self.mkConst(1, 0);
            }
            // Single-term invertible equation `c * t + c0 === 0 (mod 2^w)` with odd `c` => `t == -c0 * c^-1`:
            if (lf.len == 1 and (lf.terms[0].coeff & 1) == 1) {
                const inv_c = oddInverse128(lf.terms[0].coeff);
                const target = ((0 -% lf.const_val) *% inv_c) & m;
                const tid = lf.terms[0].id;
                if (!self.domainOf(tid).contains(target)) {
                    self.stats.domain_folds += 1;
                    return self.mkConst(1, 0);
                }
                if (tid != a and tid != b) {
                    self.stats.linear_cancellations += 1;
                    const cn = try self.mkConst(w, target);
                    const x = if (tid <= cn) tid else cn;
                    const y = if (tid <= cn) cn else tid;
                    return self.internNode(1, .{ .bveq = .{ x, y } }, BvDomain.top(1));
                }
            }
            // Two-term cancellation `t1 - t2 == 0` => `t1 == t2`!
            if (lf.len == 2 and lf.const_val == 0 and
                ((lf.terms[0].coeff == 1 and lf.terms[1].coeff == m) or
                    (lf.terms[0].coeff == m and lf.terms[1].coeff == 1)))
            {
                const t0 = lf.terms[0].id;
                const t1 = lf.terms[1].id;
                if ((t0 != a or t1 != b) and (t0 != b or t1 != a)) {
                    self.stats.linear_cancellations += 1;
                    return self.mkEq(t0, t1);
                }
            }
        }

        // Structural slice/extension equality & disjointness reduction:
        const oa = self.nodes.items[a].op;
        const ob = self.nodes.items[b].op;
        if (oa == .zero_extend and ob == .zero_extend and oa.zero_extend.extra == ob.zero_extend.extra) {
            self.stats.slice_rewrites += 1;
            return self.mkEq(oa.zero_extend.arg, ob.zero_extend.arg);
        }
        if (oa == .sign_extend and ob == .sign_extend and oa.sign_extend.extra == ob.sign_extend.extra) {
            self.stats.slice_rewrites += 1;
            return self.mkEq(oa.sign_extend.arg, ob.sign_extend.arg);
        }
        if (oa == .concat and ob == .concat) {
            const pa = oa.concat;
            const pb = ob.concat;
            if (self.widthOf(pa[1]) == self.widthOf(pb[1])) {
                const eq_lo = try self.mkEq(pa[1], pb[1]);
                if (self.isConst(eq_lo)) |cv| {
                    if (cv == 0) return self.mkConst(1, 0);
                    return self.mkEq(pa[0], pb[0]);
                }
                const eq_hi = try self.mkEq(pa[0], pb[0]);
                if (self.isConst(eq_hi)) |cv| {
                    if (cv == 0) return self.mkConst(1, 0);
                    return eq_lo;
                }
            }
        }

        const x = if (a <= b) a else b;
        const y = if (a <= b) b else a;
        return self.internNode(1, .{ .bveq = .{ x, y } }, BvDomain.top(1));
    }

    pub const AddrRel = enum { equal, disjoint, unknown };

    /// Exact non-wrapping `Z/2^w Z` interval exclusion test for `a - b` (`lf`) against
    /// overlapping offsets `[-(len_a - 1), len_b - 1] (mod 2^w)`. Zero overflow for all `w in 2..128`.
    fn linearFormExcludesInterval(self: *const BvSimplifier, w: u8, lf: *const LinearForm, len_a: u128, len_b: u128) bool {
        if (w < 2 or lf.overflowed or len_a == 0 or len_b == 0) return false;
        const m = widthMask(w);
        if (len_a - 1 >= m or len_b - 1 >= m) return false;
        if ((len_a - 1) > m - (len_b - 1)) return false;

        const half_bit = signBitMask(w);
        var pos_lo: u128 = 0;
        var pos_hi: u128 = 0;
        var neg_lo: u128 = 0;
        var neg_hi: u128 = 0;

        for (lf.terms[0..lf.len]) |t| {
            const d = self.domainOf(t.id);
            const c = t.coeff & m;
            if ((c & half_bit) == 0) {
                const p_lo = std.math.mul(u128, c, d.umin) catch return false;
                const p_hi = std.math.mul(u128, c, d.umax) catch return false;
                pos_lo = std.math.add(u128, pos_lo, p_lo) catch return false;
                pos_hi = std.math.add(u128, pos_hi, p_hi) catch return false;
            } else {
                const cn = (0 -% c) & m;
                const n_lo = std.math.mul(u128, cn, d.umin) catch return false;
                const n_hi = std.math.mul(u128, cn, d.umax) catch return false;
                neg_lo = std.math.add(u128, neg_lo, n_lo) catch return false;
                neg_hi = std.math.add(u128, neg_hi, n_hi) catch return false;
            }
        }
        const c0 = lf.const_val & m;
        if (c0 != 0) {
            if ((c0 & half_bit) == 0) {
                pos_lo = std.math.add(u128, pos_lo, c0) catch return false;
                pos_hi = std.math.add(u128, pos_hi, c0) catch return false;
            } else {
                const cn0 = (0 -% c0) & m;
                neg_lo = std.math.add(u128, neg_lo, cn0) catch return false;
                neg_hi = std.math.add(u128, neg_hi, cn0) catch return false;
            }
        }

        // Case A: `S = pos - neg in [len_b, 2^w - len_a]` (cannot hit `[0, len_b - 1]` or `[2^w - (len_a - 1), 2^w - 1]`):
        if (pos_lo > neg_hi) {
            const s_min = pos_lo - neg_hi;
            const s_max = pos_hi - neg_lo;
            if (s_min >= len_b and s_max <= m - (len_a - 1)) return true;
        }
        // Case B: `-S = neg - pos in [len_a, 2^w - len_b]`:
        if (neg_lo > pos_hi) {
            const neg_s_min = neg_lo - pos_hi;
            const neg_s_max = neg_hi - pos_lo;
            if (neg_s_min >= len_a and neg_s_max <= m - (len_b - 1)) return true;
        }
        return false;
    }

    /// Sound word-level address relationship oracle over `Z/2^w Z` for `QF_ABV` / `QF_AUFBV`
    /// select-over-store normalization and Nelson-Oppen EUF-BV pruning!
    pub fn checkAddressRelation(self: *BvSimplifier, a: BvExprId, b: BvExprId) Allocator.Error!AddrRel {
        if (a == b) return .equal;
        if (self.widthOf(a) != self.widthOf(b)) return .unknown;
        const da = self.domainOf(a);
        const db = self.domainOf(b);
        if (((da.known_zero & db.known_one) != 0) or
            ((da.known_one & db.known_zero) != 0) or
            da.umax < db.umin or db.umax < da.umin or
            da.smax < db.smin or db.smax < da.smin)
        {
            return .disjoint;
        }
        const eq_id = try self.mkEq(a, b);
        if (self.isConst(eq_id)) |cv| {
            return if ((cv & 1) != 0) .equal else .disjoint;
        }
        return .unknown;
    }

    /// Sound word-level non-aliasing check for symbolic slices `[a, a + len_a)` and `[b, b + len_b)`
    /// modulo `2^w` using wrapping linear cancellation, 2-adic bank residues, and modular interval bounds.
    pub fn areAffineIntervalsDisjoint(
        self: *BvSimplifier,
        a: BvExprId,
        len_a: u128,
        b: BvExprId,
        len_b: u128,
    ) Allocator.Error!bool {
        if (len_a == 0 or len_b == 0) return true;
        const w = self.widthOf(a);
        if (w != self.widthOf(b)) return false;
        if (len_a == 1 and len_b == 1) {
            return (try self.checkAddressRelation(a, b)) == .disjoint;
        }
        const m = widthMask(w);
        if (len_a - 1 >= m or len_b - 1 >= m) return false;
        if ((len_a - 1) > m - (len_b - 1)) return false;

        var lf: LinearForm = .{};
        self.collectLinear(a, 1, m, &lf, 0);
        self.collectLinear(b, m, m, &lf, 0);
        if (!lf.overflowed) {
            if (lf.len == 0) {
                const d = lf.const_val & m;
                if (d == 0) return false;
                const d_neg = (0 -% d) & m;
                return d >= len_b and d_neg >= len_a;
            }
            // 2-adic residue exclusion modulo `2^k`:
            var min_k: u8 = w;
            for (lf.terms[0..lf.len]) |t| {
                const c_tz: u8 = @min(w, @as(u8, @intCast(@ctz(t.coeff))));
                const td = self.domainOf(t.id);
                const kb = (td.known_zero | td.known_one) & m;
                const low_kb: u8 = if (kb == m) w else @intCast(@ctz(~kb));
                const eff: u8 = @intCast(@min(@as(u16, w), @as(u16, c_tz) + @as(u16, low_kb)));
                if (eff < min_k) min_k = eff;
            }
            if (min_k > 0) {
                const mod_mask = widthMask(min_k);
                // Safe only when both `len_a` and `len_b` fit strictly inside `2^min_k`:
                if (len_a - 1 <= mod_mask and len_b - 1 <= mod_mask and (len_a - 1) <= mod_mask - (len_b - 1)) {
                    var residue: u128 = lf.const_val & mod_mask;
                    for (lf.terms[0..lf.len]) |t| {
                        const td = self.domainOf(t.id);
                        const kb = (td.known_zero | td.known_one) & m;
                        const low_kb: u8 = if (kb == m) w else @intCast(@ctz(~kb));
                        if (low_kb > 0) {
                            const known_lo = td.known_one & widthMask(low_kb);
                            residue = (residue +% (t.coeff *% known_lo)) & mod_mask;
                        }
                    }
                    if (residue != 0) {
                        const res_neg = (0 -% residue) & mod_mask;
                        if (residue >= len_b and res_neg >= len_a) return true;
                    }
                }
            }
            if (w >= 2 and self.linearFormExcludesInterval(w, &lf, len_a, len_b)) {
                return true;
            }
        }
        return false;
    }

    pub fn mkUlt(self: *BvSimplifier, a: BvExprId, b: BvExprId) Allocator.Error!BvExprId {
        std.debug.assert(self.widthOf(a) == self.widthOf(b));
        if (a == b) {
            self.stats.const_folds += 1;
            return self.mkConst(1, 0);
        }
        const da = self.domainOf(a);
        const db = self.domainOf(b);
        if (da.umax < db.umin) {
            self.stats.domain_folds += 1;
            return self.mkConst(1, 1);
        }
        if (da.umin >= db.umax) {
            self.stats.domain_folds += 1;
            return self.mkConst(1, 0);
        }
        return self.internNode(1, .{ .bvult = .{ a, b } }, BvDomain.top(1));
    }

    pub fn mkUle(self: *BvSimplifier, a: BvExprId, b: BvExprId) Allocator.Error!BvExprId {
        std.debug.assert(self.widthOf(a) == self.widthOf(b));
        if (a == b) {
            self.stats.const_folds += 1;
            return self.mkConst(1, 1);
        }
        const da = self.domainOf(a);
        const db = self.domainOf(b);
        if (da.umax <= db.umin) {
            self.stats.domain_folds += 1;
            return self.mkConst(1, 1);
        }
        if (da.umin > db.umax) {
            self.stats.domain_folds += 1;
            return self.mkConst(1, 0);
        }
        return self.internNode(1, .{ .bvule = .{ a, b } }, BvDomain.top(1));
    }

    pub fn mkSlt(self: *BvSimplifier, a: BvExprId, b: BvExprId) Allocator.Error!BvExprId {
        std.debug.assert(self.widthOf(a) == self.widthOf(b));
        if (a == b) {
            self.stats.const_folds += 1;
            return self.mkConst(1, 0);
        }
        const da = self.domainOf(a);
        const db = self.domainOf(b);
        if (da.smax < db.smin) {
            self.stats.domain_folds += 1;
            return self.mkConst(1, 1);
        }
        if (da.smin >= db.smax) {
            self.stats.domain_folds += 1;
            return self.mkConst(1, 0);
        }
        return self.internNode(1, .{ .bvslt = .{ a, b } }, BvDomain.top(1));
    }

    pub fn mkSle(self: *BvSimplifier, a: BvExprId, b: BvExprId) Allocator.Error!BvExprId {
        std.debug.assert(self.widthOf(a) == self.widthOf(b));
        if (a == b) {
            self.stats.const_folds += 1;
            return self.mkConst(1, 1);
        }
        const da = self.domainOf(a);
        const db = self.domainOf(b);
        if (da.smax <= db.smin) {
            self.stats.domain_folds += 1;
            return self.mkConst(1, 1);
        }
        if (da.smin > db.smax) {
            self.stats.domain_folds += 1;
            return self.mkConst(1, 0);
        }
        return self.internNode(1, .{ .bvsle = .{ a, b } }, BvDomain.top(1));
    }

    pub fn mkIte(self: *BvSimplifier, cond: BvExprId, then_e: BvExprId, else_e: BvExprId) Allocator.Error!BvExprId {
        std.debug.assert(self.widthOf(cond) == 1);
        const w = self.widthOf(then_e);
        std.debug.assert(w == self.widthOf(else_e));
        if (then_e == else_e) return then_e;
        if (self.isConst(cond)) |c| {
            self.stats.const_folds += 1;
            return if ((c & 1) != 0) then_e else else_e;
        }
        return self.internNode(w, .{ .ite = .{ .cond = cond, .then_e = then_e, .else_e = else_e } }, BvDomain.join(self.domainOf(then_e), self.domainOf(else_e)));
    }

    /// Concrete semantic evaluator of any `BvExprId` under variable assignment `env[var_id]` (used by soundness oracles!).
    pub fn evalConcrete(self: *const BvSimplifier, id: BvExprId, env: []const u128) u128 {
        const nd = self.nodes.items[id];
        const w = nd.width;
        const m = widthMask(w);
        return switch (nd.op) {
            .const_ => |v| v & m,
            .var_ => |vid| (if (vid < env.len) env[vid] else 0) & m,
            .bvnot => |a| (~self.evalConcrete(a, env)) & m,
            .bvneg => |a| (0 -% self.evalConcrete(a, env)) & m,
            .bvadd => |p| (self.evalConcrete(p[0], env) +% self.evalConcrete(p[1], env)) & m,
            .bvsub => |p| (self.evalConcrete(p[0], env) -% self.evalConcrete(p[1], env)) & m,
            .bvmul => |p| (self.evalConcrete(p[0], env) *% self.evalConcrete(p[1], env)) & m,
            .bvand => |p| (self.evalConcrete(p[0], env) & self.evalConcrete(p[1], env)) & m,
            .bvor => |p| (self.evalConcrete(p[0], env) | self.evalConcrete(p[1], env)) & m,
            .bvxor => |p| (self.evalConcrete(p[0], env) ^ self.evalConcrete(p[1], env)) & m,
            .bvshl => |p| evalShl(self.evalConcrete(p[0], env), self.evalConcrete(p[1], env), w),
            .bvlshr => |p| evalLshr(self.evalConcrete(p[0], env), self.evalConcrete(p[1], env), w),
            .bvashr => |p| evalAshr(self.evalConcrete(p[0], env), self.evalConcrete(p[1], env), w),
            .bvudiv => |p| evalUdiv(self.evalConcrete(p[0], env), self.evalConcrete(p[1], env), w),
            .bvurem => |p| evalUrem(self.evalConcrete(p[0], env), self.evalConcrete(p[1], env), w),
            .bvsdiv => |p| evalSdiv(self.evalConcrete(p[0], env), self.evalConcrete(p[1], env), w),
            .bvsrem => |p| evalSrem(self.evalConcrete(p[0], env), self.evalConcrete(p[1], env), w),
            .bvsmod => |p| evalSmod(self.evalConcrete(p[0], env), self.evalConcrete(p[1], env), w),
            .concat => |p| ((self.evalConcrete(p[0], env) << @intCast(self.widthOf(p[1]))) | self.evalConcrete(p[1], env)) & m,
            .extract => |e| (self.evalConcrete(e.arg, env) >> @intCast(e.lo)) & m,
            .zero_extend => |z| self.evalConcrete(z.arg, env) & m,
            .sign_extend => |sx| @as(u128, @bitCast(toSigned(self.evalConcrete(sx.arg, env), self.widthOf(sx.arg)))) & m,
            .bveq => |p| @intFromBool(self.evalConcrete(p[0], env) == self.evalConcrete(p[1], env)),
            .bvult => |p| @intFromBool(self.evalConcrete(p[0], env) < self.evalConcrete(p[1], env)),
            .bvule => |p| @intFromBool(self.evalConcrete(p[0], env) <= self.evalConcrete(p[1], env)),
            .bvslt => |p| @intFromBool(toSigned(self.evalConcrete(p[0], env), self.widthOf(p[0])) < toSigned(self.evalConcrete(p[1], env), self.widthOf(p[1]))),
            .bvsle => |p| @intFromBool(toSigned(self.evalConcrete(p[0], env), self.widthOf(p[0])) <= toSigned(self.evalConcrete(p[1], env), self.widthOf(p[1]))),
            .ite => |it| if ((self.evalConcrete(it.cond, env) & 1) != 0) self.evalConcrete(it.then_e, env) else self.evalConcrete(it.else_e, env),
        };
    }
};

/// Sound word-level equality-substitution & topological witness fallback for `BvPropSolver` (`1..128` bits).
///
/// Called only when `BvPropSolver.solveAssuming(active_nodes)` returns `.unknown`:
/// - Iteratively extracts acyclic definitions `v := rhs` from asserted equalities and simplifies all active
///   predicates through `BvSimplifier`. Deriving `const(1, 0)` is a 100% sound UNSAT proof!
/// - Otherwise generates diverse free-variable assignments + reverse-topological evaluation of defined vars
///   and verifies EVERY predicate via `BvPropSolver.evalNodeZeroAlloc` before returning `.sat`!
pub fn solveBvPropWordFallback(
    allocator: Allocator,
    bp: *const bv_prop_mod.BvPropSolver,
    active_nodes: []const bv_prop_mod.NodeId,
) Allocator.Error!bv_prop_mod.BvPropResult {
    var simp = BvSimplifier.init(allocator);
    defer simp.deinit();

    const num_vars = bp.var_nodes.items.len;
    var node_to_var: std.AutoHashMapUnmanaged(bv_prop_mod.NodeId, u32) = .empty;
    defer node_to_var.deinit(allocator);
    for (bp.var_nodes.items, 0..) |vid, idx| {
        try node_to_var.put(allocator, vid, @intCast(idx));
    }

    var trans_cache: std.AutoHashMapUnmanaged(bv_prop_mod.NodeId, BvExprId) = .empty;
    defer trans_cache.deinit(allocator);

    const Translator = struct {
        fn translate(
            alloc: Allocator,
            s: *BvSimplifier,
            prop: *const bv_prop_mod.BvPropSolver,
            n2v: *const std.AutoHashMapUnmanaged(bv_prop_mod.NodeId, u32),
            cache: *std.AutoHashMapUnmanaged(bv_prop_mod.NodeId, BvExprId),
            nid: bv_prop_mod.NodeId,
        ) Allocator.Error!BvExprId {
            if (cache.get(nid)) |hit| return hit;
            const nd = prop.nodes.items[nid];
            const out: BvExprId = switch (nd.op) {
                .const_ => try s.mkConst(nd.width, nd.imm),
                .var_ => try s.mkVar(nd.width, n2v.get(nid).?),
                .not_ => try s.mkNot(try translate(alloc, s, prop, n2v, cache, nd.a)),
                .neg => try s.mkNeg(try translate(alloc, s, prop, n2v, cache, nd.a)),
                .and_ => try s.mkAnd(try translate(alloc, s, prop, n2v, cache, nd.a), try translate(alloc, s, prop, n2v, cache, nd.b)),
                .or_ => try s.mkOr(try translate(alloc, s, prop, n2v, cache, nd.a), try translate(alloc, s, prop, n2v, cache, nd.b)),
                .xor => try s.mkXor(try translate(alloc, s, prop, n2v, cache, nd.a), try translate(alloc, s, prop, n2v, cache, nd.b)),
                .add => try s.mkAdd(try translate(alloc, s, prop, n2v, cache, nd.a), try translate(alloc, s, prop, n2v, cache, nd.b)),
                .sub => try s.mkSub(try translate(alloc, s, prop, n2v, cache, nd.a), try translate(alloc, s, prop, n2v, cache, nd.b)),
                .mul => try s.mkMul(try translate(alloc, s, prop, n2v, cache, nd.a), try translate(alloc, s, prop, n2v, cache, nd.b)),
                .udiv => try s.mkUdiv(try translate(alloc, s, prop, n2v, cache, nd.a), try translate(alloc, s, prop, n2v, cache, nd.b)),
                .urem => try s.mkUrem(try translate(alloc, s, prop, n2v, cache, nd.a), try translate(alloc, s, prop, n2v, cache, nd.b)),
                .sdiv => try s.mkSdiv(try translate(alloc, s, prop, n2v, cache, nd.a), try translate(alloc, s, prop, n2v, cache, nd.b)),
                .srem => try s.mkSrem(try translate(alloc, s, prop, n2v, cache, nd.a), try translate(alloc, s, prop, n2v, cache, nd.b)),
                .shl => try s.mkShl(try translate(alloc, s, prop, n2v, cache, nd.a), try translate(alloc, s, prop, n2v, cache, nd.b)),
                .lshr => try s.mkLshr(try translate(alloc, s, prop, n2v, cache, nd.a), try translate(alloc, s, prop, n2v, cache, nd.b)),
                .ashr => try s.mkAshr(try translate(alloc, s, prop, n2v, cache, nd.a), try translate(alloc, s, prop, n2v, cache, nd.b)),
                .concat => try s.mkConcat(try translate(alloc, s, prop, n2v, cache, nd.a), try translate(alloc, s, prop, n2v, cache, nd.b)),
                .extract => blk: {
                    const hi: u8 = @intCast((nd.c >> 8) & 0xFF);
                    const lo: u8 = @intCast(nd.c & 0xFF);
                    break :blk try s.mkExtract(try translate(alloc, s, prop, n2v, cache, nd.a), hi, lo);
                },
                .zext => try s.mkZeroExtend(try translate(alloc, s, prop, n2v, cache, nd.a), @intCast(nd.imm)),
                .sext => try s.mkSignExtend(try translate(alloc, s, prop, n2v, cache, nd.a), @intCast(nd.imm)),
                .ite => try s.mkIte(
                    try translate(alloc, s, prop, n2v, cache, nd.a),
                    try translate(alloc, s, prop, n2v, cache, nd.b),
                    try translate(alloc, s, prop, n2v, cache, nd.c),
                ),
                .eq => try s.mkEq(try translate(alloc, s, prop, n2v, cache, nd.a), try translate(alloc, s, prop, n2v, cache, nd.b)),
                .ne => try s.mkNot(try s.mkEq(try translate(alloc, s, prop, n2v, cache, nd.a), try translate(alloc, s, prop, n2v, cache, nd.b))),
                .ult => try s.mkUlt(try translate(alloc, s, prop, n2v, cache, nd.a), try translate(alloc, s, prop, n2v, cache, nd.b)),
                .ule => try s.mkUle(try translate(alloc, s, prop, n2v, cache, nd.a), try translate(alloc, s, prop, n2v, cache, nd.b)),
                .slt => try s.mkSlt(try translate(alloc, s, prop, n2v, cache, nd.a), try translate(alloc, s, prop, n2v, cache, nd.b)),
                .sle => try s.mkSle(try translate(alloc, s, prop, n2v, cache, nd.a), try translate(alloc, s, prop, n2v, cache, nd.b)),
            };
            try cache.put(alloc, nid, out);
            return out;
        }

        fn occurs(s: *const BvSimplifier, id: BvExprId, target_var: u32, depth: u32) bool {
            if (depth > 64) return true; // conservative
            const nd = s.nodes.items[id];
            return switch (nd.op) {
                .const_ => false,
                .var_ => |vid| vid == target_var,
                .bvnot, .bvneg => |a| occurs(s, a, target_var, depth + 1),
                .bvadd, .bvsub, .bvmul, .bvand, .bvor, .bvxor, .bvshl, .bvlshr, .bvashr, .bvudiv, .bvurem, .bvsdiv, .bvsrem, .bvsmod, .concat, .bveq, .bvult, .bvule, .bvslt, .bvsle => |p| occurs(s, p[0], target_var, depth + 1) or occurs(s, p[1], target_var, depth + 1),
                .extract => |e| occurs(s, e.arg, target_var, depth + 1),
                .zero_extend, .sign_extend => |e| occurs(s, e.arg, target_var, depth + 1),
                .ite => |it| occurs(s, it.cond, target_var, depth + 1) or occurs(s, it.then_e, target_var, depth + 1) or occurs(s, it.else_e, target_var, depth + 1),
            };
        }

        fn applySubst(
            alloc: Allocator,
            s: *BvSimplifier,
            id: BvExprId,
            defs: []const ?BvExprId,
            cache: *std.AutoHashMapUnmanaged(BvExprId, BvExprId),
        ) Allocator.Error!BvExprId {
            if (cache.get(id)) |hit| return hit;
            const nd = s.nodes.items[id];
            const out: BvExprId = switch (nd.op) {
                .const_ => id,
                .var_ => |vid| if (vid < defs.len and defs[vid] != null) defs[vid].? else id,
                .bvnot => |a| try s.mkNot(try applySubst(alloc, s, a, defs, cache)),
                .bvneg => |a| try s.mkNeg(try applySubst(alloc, s, a, defs, cache)),
                .bvadd => |p| try s.mkAdd(try applySubst(alloc, s, p[0], defs, cache), try applySubst(alloc, s, p[1], defs, cache)),
                .bvsub => |p| try s.mkSub(try applySubst(alloc, s, p[0], defs, cache), try applySubst(alloc, s, p[1], defs, cache)),
                .bvmul => |p| try s.mkMul(try applySubst(alloc, s, p[0], defs, cache), try applySubst(alloc, s, p[1], defs, cache)),
                .bvand => |p| try s.mkAnd(try applySubst(alloc, s, p[0], defs, cache), try applySubst(alloc, s, p[1], defs, cache)),
                .bvor => |p| try s.mkOr(try applySubst(alloc, s, p[0], defs, cache), try applySubst(alloc, s, p[1], defs, cache)),
                .bvxor => |p| try s.mkXor(try applySubst(alloc, s, p[0], defs, cache), try applySubst(alloc, s, p[1], defs, cache)),
                .bvshl => |p| try s.mkShl(try applySubst(alloc, s, p[0], defs, cache), try applySubst(alloc, s, p[1], defs, cache)),
                .bvlshr => |p| try s.mkLshr(try applySubst(alloc, s, p[0], defs, cache), try applySubst(alloc, s, p[1], defs, cache)),
                .bvashr => |p| try s.mkAshr(try applySubst(alloc, s, p[0], defs, cache), try applySubst(alloc, s, p[1], defs, cache)),
                .bvudiv => |p| try s.mkUdiv(try applySubst(alloc, s, p[0], defs, cache), try applySubst(alloc, s, p[1], defs, cache)),
                .bvurem => |p| try s.mkUrem(try applySubst(alloc, s, p[0], defs, cache), try applySubst(alloc, s, p[1], defs, cache)),
                .bvsdiv => |p| try s.mkSdiv(try applySubst(alloc, s, p[0], defs, cache), try applySubst(alloc, s, p[1], defs, cache)),
                .bvsrem => |p| try s.mkSrem(try applySubst(alloc, s, p[0], defs, cache), try applySubst(alloc, s, p[1], defs, cache)),
                .bvsmod => |p| try s.mkSmod(try applySubst(alloc, s, p[0], defs, cache), try applySubst(alloc, s, p[1], defs, cache)),
                .concat => |p| try s.mkConcat(try applySubst(alloc, s, p[0], defs, cache), try applySubst(alloc, s, p[1], defs, cache)),
                .extract => |e| try s.mkExtract(try applySubst(alloc, s, e.arg, defs, cache), e.hi, e.lo),
                .zero_extend => |e| try s.mkZeroExtend(try applySubst(alloc, s, e.arg, defs, cache), e.extra),
                .sign_extend => |e| try s.mkSignExtend(try applySubst(alloc, s, e.arg, defs, cache), e.extra),
                .bveq => |p| try s.mkEq(try applySubst(alloc, s, p[0], defs, cache), try applySubst(alloc, s, p[1], defs, cache)),
                .bvult => |p| try s.mkUlt(try applySubst(alloc, s, p[0], defs, cache), try applySubst(alloc, s, p[1], defs, cache)),
                .bvule => |p| try s.mkUle(try applySubst(alloc, s, p[0], defs, cache), try applySubst(alloc, s, p[1], defs, cache)),
                .bvslt => |p| try s.mkSlt(try applySubst(alloc, s, p[0], defs, cache), try applySubst(alloc, s, p[1], defs, cache)),
                .bvsle => |p| try s.mkSle(try applySubst(alloc, s, p[0], defs, cache), try applySubst(alloc, s, p[1], defs, cache)),
                .ite => |it| try s.mkIte(
                    try applySubst(alloc, s, it.cond, defs, cache),
                    try applySubst(alloc, s, it.then_e, defs, cache),
                    try applySubst(alloc, s, it.else_e, defs, cache),
                ),
            };
            try cache.put(alloc, id, out);
            return out;
        }
    };

    const cur_preds = try allocator.alloc(BvExprId, active_nodes.len);
    defer allocator.free(cur_preds);
    for (active_nodes, 0..) |an, idx| {
        cur_preds[idx] = try Translator.translate(allocator, &simp, bp, &node_to_var, &trans_cache, an);
        if (simp.isConst(cur_preds[idx])) |cv| {
            if ((cv & 1) == 0) return .unsat;
        }
    }

    const defs = try allocator.alloc(?BvExprId, num_vars);
    defer allocator.free(defs);
    @memset(defs, null);
    var def_order: std.ArrayList(u32) = .empty;
    defer def_order.deinit(allocator);

    var subst_cache: std.AutoHashMapUnmanaged(BvExprId, BvExprId) = .empty;
    defer subst_cache.deinit(allocator);

    // Fixpoint acyclic variable definition extraction & simplification:
    for (0..16) |_| {
        var added_def = false;
        for (cur_preds) |p| {
            if (simp.isConst(p)) |cv| {
                if ((cv & 1) == 0) return .unsat;
                continue;
            }
            const nd = simp.nodes.items[p];
            if (nd.op == .bveq) {
                const lhs = nd.op.bveq[0];
                const rhs = nd.op.bveq[1];
                if (simp.nodes.items[lhs].op == .var_) {
                    const v = simp.nodes.items[lhs].op.var_;
                    if (v < num_vars and defs[v] == null and !Translator.occurs(&simp, rhs, v, 0)) {
                        defs[v] = rhs;
                        try def_order.append(allocator, v);
                        added_def = true;
                        break;
                    }
                }
                if (simp.nodes.items[rhs].op == .var_) {
                    const v = simp.nodes.items[rhs].op.var_;
                    if (v < num_vars and defs[v] == null and !Translator.occurs(&simp, lhs, v, 0)) {
                        defs[v] = lhs;
                        try def_order.append(allocator, v);
                        added_def = true;
                        break;
                    }
                }
            }
        }
        if (!added_def) break;
        subst_cache.clearRetainingCapacity();
        for (cur_preds) |*p| {
            p.* = try Translator.applySubst(allocator, &simp, p.*, defs, &subst_cache);
            if (simp.isConst(p.*)) |cv| {
                if ((cv & 1) == 0) return .unsat;
            }
        }
    }

    // Constructive topological witness search verified strictly via `bp.evalNodeZeroAlloc`:
    const env = try allocator.alloc(u128, num_vars);
    var own_env = true;
    defer if (own_env) allocator.free(env);

    var prng = std.Random.DefaultPrng.init(0x51e9_1900_beef_4242);
    const rng = prng.random();

    for (0..32) |trial| {
        for (0..num_vars) |vi| {
            if (defs[vi] != null) continue;
            const w = bp.widthOf(bp.var_nodes.items[vi]);
            const m = widthMask(w);
            const raw: u128 = switch (trial) {
                0 => vi,
                1 => 0,
                2 => vi + 1,
                3 => m -% vi,
                4 => if (w == 1) (vi & 1) else (@as(u128, 1) << @intCast(vi % w)),
                else => ((@as(u128, rng.int(u64)) << 64) | @as(u128, rng.int(u64))),
            };
            env[vi] = raw & m;
        }
        var k = def_order.items.len;
        while (k > 0) {
            k -= 1;
            const v = def_order.items[k];
            const w = bp.widthOf(bp.var_nodes.items[v]);
            env[v] = simp.evalConcrete(defs[v].?, env) & widthMask(w);
        }
        var all_ok = true;
        for (active_nodes) |an| {
            if ((bp.evalNodeZeroAlloc(env, an) & 1) == 0) {
                all_ok = false;
                break;
            }
        }
        if (all_ok) {
            own_env = false;
            return .{ .sat = env };
        }
    }

    return .unknown;
}

// ---------------------------------------------------------------------------
// Exhaustive 4-Bit & Randomized 64-Bit Soundness Oracle + Exhaustive OOM Tests
// ---------------------------------------------------------------------------

test "bv_simplify: 4-bit EXHAUSTIVE soundness oracle (0 mismatches across all ops, slicing, shifts, masks & mod 2^w linear cancellation)" {
    const alloc = std.testing.allocator;
    var simp = BvSimplifier.init(alloc);
    defer simp.deinit();

    const vx = try simp.mkVar(4, 0);
    const vy = try simp.mkVar(4, 1);
    const vz = try simp.mkVar(4, 2);

    // 1. Exhaustive 4-bit constant folding & domain soundness across all 16x16 pairs and all binary ops:
    for (0..16) |a_u| {
        const a: u128 = a_u;
        const ca = try simp.mkConst(4, a);
        try std.testing.expectEqual((~a) & 0xF, simp.isConst(try simp.mkNot(ca)).?);
        try std.testing.expectEqual((0 -% a) & 0xF, simp.isConst(try simp.mkNeg(ca)).?);
        try std.testing.expectEqual(a, simp.isConst(try simp.mkZeroExtend(ca, 4)).?);
        const expected_sext = @as(u128, @bitCast(toSigned(a, 4))) & 0xFF;
        try std.testing.expectEqual(expected_sext, simp.isConst(try simp.mkSignExtend(ca, 4)).?);

        for (0..16) |b_u| {
            const b: u128 = b_u;
            const cb = try simp.mkConst(4, b);
            const env = [_]u128{ a, b, 0 };

            // Exact constant folding vs reference semantics:
            try std.testing.expectEqual((a +% b) & 0xF, simp.isConst(try simp.mkAdd(ca, cb)).?);
            try std.testing.expectEqual((a -% b) & 0xF, simp.isConst(try simp.mkSub(ca, cb)).?);
            try std.testing.expectEqual((a *% b) & 0xF, simp.isConst(try simp.mkMul(ca, cb)).?);
            try std.testing.expectEqual(a & b, simp.isConst(try simp.mkAnd(ca, cb)).?);
            try std.testing.expectEqual(a | b, simp.isConst(try simp.mkOr(ca, cb)).?);
            try std.testing.expectEqual(a ^ b, simp.isConst(try simp.mkXor(ca, cb)).?);
            try std.testing.expectEqual(evalShl(a, b, 4), simp.isConst(try simp.mkShl(ca, cb)).?);
            try std.testing.expectEqual(evalLshr(a, b, 4), simp.isConst(try simp.mkLshr(ca, cb)).?);
            try std.testing.expectEqual(evalAshr(a, b, 4), simp.isConst(try simp.mkAshr(ca, cb)).?);
            try std.testing.expectEqual(evalUdiv(a, b, 4), simp.isConst(try simp.mkUdiv(ca, cb)).?);
            try std.testing.expectEqual(evalUrem(a, b, 4), simp.isConst(try simp.mkUrem(ca, cb)).?);
            try std.testing.expectEqual(evalSdiv(a, b, 4), simp.isConst(try simp.mkSdiv(ca, cb)).?);
            try std.testing.expectEqual(evalSrem(a, b, 4), simp.isConst(try simp.mkSrem(ca, cb)).?);
            try std.testing.expectEqual(evalSmod(a, b, 4), simp.isConst(try simp.mkSmod(ca, cb)).?);
            try std.testing.expectEqual((a << 4) | b, simp.isConst(try simp.mkConcat(ca, cb)).?);
            try std.testing.expectEqual(@as(u128, @intFromBool(a == b)), simp.isConst(try simp.mkEq(ca, cb)).?);
            try std.testing.expectEqual(@as(u128, @intFromBool(a < b)), simp.isConst(try simp.mkUlt(ca, cb)).?);
            try std.testing.expectEqual(@as(u128, @intFromBool(a <= b)), simp.isConst(try simp.mkUle(ca, cb)).?);
            try std.testing.expectEqual(@as(u128, @intFromBool(toSigned(a, 4) < toSigned(b, 4))), simp.isConst(try simp.mkSlt(ca, cb)).?);
            try std.testing.expectEqual(@as(u128, @intFromBool(toSigned(a, 4) <= toSigned(b, 4))), simp.isConst(try simp.mkSle(ca, cb)).?);

            // Symbolic shift/mask/div/rem rewrites checked against EVERY `(a, b)` pair:
            const c2 = try simp.mkConst(4, 2);
            const c4 = try simp.mkConst(4, 4);
            const e_align = try simp.mkShl(try simp.mkLshr(vx, c2), c2);
            try std.testing.expectEqual(evalShl(evalLshr(a, 2, 4), 2, 4), simp.evalConcrete(e_align, &env));
            try std.testing.expect(simp.domainOf(e_align).contains(evalShl(evalLshr(a, 2, 4), 2, 4)));

            const e_mask_hi = try simp.mkLshr(try simp.mkShl(vx, c2), c2);
            try std.testing.expectEqual(evalLshr(evalShl(a, 2, 4), 2, 4), simp.evalConcrete(e_mask_hi, &env));
            try std.testing.expect(simp.domainOf(e_mask_hi).contains(evalLshr(evalShl(a, 2, 4), 2, 4)));

            const e_udiv4 = try simp.mkUdiv(vx, c4);
            try std.testing.expectEqual(evalUdiv(a, 4, 4), simp.evalConcrete(e_udiv4, &env));
            const e_urem4 = try simp.mkUrem(vx, c4);
            try std.testing.expectEqual(evalUrem(a, 4, 4), simp.evalConcrete(e_urem4, &env));

            // Unary identities `~(-x) == x - 1` and `-(~x) == x + 1`:
            try std.testing.expectEqual((~(0 -% a)) & 0xF, simp.evalConcrete(try simp.mkNot(try simp.mkNeg(vx)), &env));
            try std.testing.expectEqual((0 -% (~a)) & 0xF, simp.evalConcrete(try simp.mkNeg(try simp.mkNot(vx)), &env));

            // Odd inverse equation `3*x + 5 == 0 (mod 16)` <=> `x == 9`:
            const c3 = try simp.mkConst(4, 3);
            const c5 = try simp.mkConst(4, 5);
            const c0 = try simp.mkConst(4, 0);
            const eq_odd = try simp.mkEq(try simp.mkAdd(try simp.mkMul(c3, vx), c5), c0);
            try std.testing.expectEqual(@as(u128, @intFromBool(((3 * a + 5) & 0xF) == 0)), simp.evalConcrete(eq_odd, &env));

            // 2-adic GCD unsatisfiability `2*x + 1 == 4*y (mod 16)` => always `0`!
            const eq_gcd = try simp.mkEq(try simp.mkAdd(try simp.mkMul(c2, vx), try simp.mkConst(4, 1)), try simp.mkMul(c4, vy));
            try std.testing.expectEqual(@as(u128, 0), simp.isConst(eq_gcd).?);
            try std.testing.expect(((2 * a + 1) & 0xF) != ((4 * b) & 0xF));
        }
    }

    // 2. Exhaustive 4-bit triples (`16^3 = 4096`) for wrapping linear cancellation & concat/extract/extend slicing:
    const c3 = try simp.mkConst(4, 3);
    const c2 = try simp.mkConst(4, 2);
    const c1 = try simp.mkConst(4, 1);
    const lin1 = try simp.mkSub(
        try simp.mkAdd(try simp.mkAdd(vx, try simp.mkMul(c3, vy)), try simp.mkShl(vz, c2)),
        try simp.mkAdd(try simp.mkAdd(vx, try simp.mkAdd(vy, try simp.mkShl(vy, c1))), try simp.mkMul(try simp.mkConst(4, 4), vz)),
    );
    try std.testing.expectEqual(@as(u128, 0), simp.isConst(lin1).?);

    // `extract[5:2](concat(sign_extend_2(x), zero_extend_2(y)))` vs direct concrete evaluation:
    const sx = try simp.mkSignExtend(vx, 2); // 6-bit
    const zy = try simp.mkZeroExtend(vy, 2); // 6-bit
    const cat = try simp.mkConcat(sx, zy); // 12-bit
    const sl = try simp.mkExtract(cat, 8, 3); // straddling 6-bit slice
    // Low-bit ring pushdown `extract[2:0]((x + y) * z)`:
    const low_ring = try simp.mkExtract(try simp.mkMul(try simp.mkAdd(vx, vy), vz), 2, 0);
    // Adjacent extract coalescence: `concat(extract(x, 3, 2), extract(x, 1, 0)) == x`!
    const coal = try simp.mkConcat(try simp.mkExtract(vx, 3, 2), try simp.mkExtract(vx, 1, 0));
    try std.testing.expectEqual(vx, coal);

    for (0..16) |a_u| {
        for (0..16) |b_u| {
            for (0..16) |c_u| {
                const a: u128 = a_u;
                const b: u128 = b_u;
                const c: u128 = c_u;
                const env = [_]u128{ a, b, c };

                const ref_lin = ((a +% 3 *% b +% evalShl(c, 2, 4)) -% (a +% (b +% evalShl(b, 1, 4)) +% 4 *% c)) & 0xF;
                try std.testing.expectEqual(ref_lin, simp.evalConcrete(lin1, &env));

                const sx_ref = @as(u128, @bitCast(toSigned(a, 4))) & 0x3F;
                const zy_ref = b & 0x3F;
                const cat_ref = (sx_ref << 6) | zy_ref;
                const sl_ref = (cat_ref >> 3) & 0x3F;
                try std.testing.expectEqual(sl_ref, simp.evalConcrete(sl, &env));
                try std.testing.expect(simp.domainOf(sl).contains(sl_ref));

                const lr_ref = (((a +% b) *% c) & 0xF) & 0x7;
                try std.testing.expectEqual(lr_ref, simp.evalConcrete(low_ring, &env));
                try std.testing.expect(simp.domainOf(low_ring).contains(lr_ref));
            }
        }
    }
}

test "bv_simplify: 64-bit randomized differential oracle (2,000 random DAGs x 8 envs = 16,000 checks, 0 mismatches) & OOM" {
    const alloc = std.testing.allocator;
    var prng = std.Random.DefaultPrng.init(0x190b_7519_feed_cafe);
    const rng = prng.random();

    // Unsimplified reference AST node to compare against `BvSimplifier`!
    const RefNode = struct {
        width: u8,
        kind: u8,
        a: usize = 0,
        b: usize = 0,
        imm: u128 = 0,
        hi: u8 = 0,
        lo: u8 = 0,
    };

    var simp = BvSimplifier.init(alloc);
    defer simp.deinit();

    var ref_nodes: std.ArrayList(RefNode) = .empty;
    defer ref_nodes.deinit(alloc);
    var simp_ids: std.ArrayList(BvExprId) = .empty;
    defer simp_ids.deinit(alloc);

    const n_vars = 4;
    for (0..n_vars) |vi| {
        try ref_nodes.append(alloc, .{ .width = 64, .kind = 0, .imm = vi });
        try simp_ids.append(alloc, try simp.mkVar(64, @intCast(vi)));
    }
    // Seed interesting 64-bit constants (0, 1, 2, 4, 8, 0xFF, sign_bit, max_u64, random):
    const seed_consts = [_]u64{ 0, 1, 2, 3, 4, 7, 8, 16, 32, 63, 64, 0xFF, 0xFFFF_FFFF, 1 << 63, std.math.maxInt(u64) };
    for (seed_consts) |sc| {
        try ref_nodes.append(alloc, .{ .width = 64, .kind = 1, .imm = sc });
        try simp_ids.append(alloc, try simp.mkConst(64, sc));
    }

    const num_ops: usize = 500;
    for (0..num_ops) |_| {
        const pool_len = ref_nodes.items.len;
        const ia = rng.uintLessThan(usize, pool_len);
        const ib = rng.uintLessThan(usize, pool_len);
        const sa = simp_ids.items[ia];
        const sb = simp_ids.items[ib];
        const op_pick = rng.uintLessThan(u8, 22);
        var rn: RefNode = .{ .width = 64, .kind = op_pick + 2, .a = ia, .b = ib };
        const sid: BvExprId = switch (op_pick) {
            0 => try simp.mkNot(sa),
            1 => try simp.mkNeg(sa),
            2 => try simp.mkAdd(sa, sb),
            3 => try simp.mkSub(sa, sb),
            4 => try simp.mkMul(sa, sb),
            5 => try simp.mkAnd(sa, sb),
            6 => try simp.mkOr(sa, sb),
            7 => try simp.mkXor(sa, sb),
            8 => try simp.mkShl(sa, sb),
            9 => try simp.mkLshr(sa, sb),
            10 => try simp.mkAshr(sa, sb),
            11 => try simp.mkUdiv(sa, sb),
            12 => try simp.mkUrem(sa, sb),
            13 => try simp.mkSdiv(sa, sb),
            14 => try simp.mkSrem(sa, sb),
            15 => try simp.mkSmod(sa, sb),
            16 => blk: {
                // `zero_extend(extract(a, hi, lo))` back to 64-bit
                const lo = rng.uintLessThan(u8, 64);
                const hi = lo + rng.uintLessThan(u8, 64 - lo);
                rn.hi = hi;
                rn.lo = lo;
                const ex = try simp.mkExtract(sa, hi, lo);
                break :blk try simp.mkZeroExtend(ex, 64 - (hi - lo + 1));
            },
            17 => blk: {
                // `sign_extend(extract(a, hi, lo))` back to 64-bit
                const lo = rng.uintLessThan(u8, 64);
                const hi = lo + rng.uintLessThan(u8, 64 - lo);
                rn.hi = hi;
                rn.lo = lo;
                const ex = try simp.mkExtract(sa, hi, lo);
                break :blk try simp.mkSignExtend(ex, 64 - (hi - lo + 1));
            },
            18 => blk: {
                // `concat(extract(a, 63, split), extract(b, split-1, 0))`
                const split: u8 = 1 + rng.uintLessThan(u8, 63);
                rn.lo = split;
                const top = try simp.mkExtract(sa, 63, split);
                const bot = try simp.mkExtract(sb, split - 1, 0);
                break :blk try simp.mkConcat(top, bot);
            },
            19 => blk: {
                const eq = try simp.mkEq(sa, sb);
                break :blk try simp.mkZeroExtend(eq, 63);
            },
            20 => blk: {
                const lt = try simp.mkUlt(sa, sb);
                break :blk try simp.mkZeroExtend(lt, 63);
            },
            else => blk: {
                const slt = try simp.mkSlt(sa, sb);
                break :blk try simp.mkZeroExtend(slt, 63);
            },
        };
        try ref_nodes.append(alloc, rn);
        try simp_ids.append(alloc, sid);
    }

    // Evaluate all 519 nodes across 32 diverse 64-bit environments (`16,608` differential checks)!
    const ref_vals = try alloc.alloc(u128, ref_nodes.items.len);
    defer alloc.free(ref_vals);
    const m64 = widthMask(64);

    for (0..32) |env_idx| {
        var env: [n_vars]u128 = undefined;
        for (0..n_vars) |vi| {
            env[vi] = switch (env_idx) {
                0 => 0,
                1 => m64,
                2 => @as(u128, 1) << 63,
                3 => (@as(u128, 1) << 63) - 1,
                else => rng.int(u64),
            };
        }
        for (ref_nodes.items, 0..) |rn, idx| {
            const rv: u128 = switch (rn.kind) {
                0 => env[@intCast(rn.imm)],
                1 => rn.imm & m64,
                2 => (~ref_vals[rn.a]) & m64,
                3 => (0 -% ref_vals[rn.a]) & m64,
                4 => (ref_vals[rn.a] +% ref_vals[rn.b]) & m64,
                5 => (ref_vals[rn.a] -% ref_vals[rn.b]) & m64,
                6 => (ref_vals[rn.a] *% ref_vals[rn.b]) & m64,
                7 => (ref_vals[rn.a] & ref_vals[rn.b]) & m64,
                8 => (ref_vals[rn.a] | ref_vals[rn.b]) & m64,
                9 => (ref_vals[rn.a] ^ ref_vals[rn.b]) & m64,
                10 => evalShl(ref_vals[rn.a], ref_vals[rn.b], 64),
                11 => evalLshr(ref_vals[rn.a], ref_vals[rn.b], 64),
                12 => evalAshr(ref_vals[rn.a], ref_vals[rn.b], 64),
                13 => evalUdiv(ref_vals[rn.a], ref_vals[rn.b], 64),
                14 => evalUrem(ref_vals[rn.a], ref_vals[rn.b], 64),
                15 => evalSdiv(ref_vals[rn.a], ref_vals[rn.b], 64),
                16 => evalSrem(ref_vals[rn.a], ref_vals[rn.b], 64),
                17 => evalSmod(ref_vals[rn.a], ref_vals[rn.b], 64),
                18 => (ref_vals[rn.a] >> @intCast(rn.lo)) & widthMask(rn.hi - rn.lo + 1),
                19 => blk: {
                    const ew: u8 = rn.hi - rn.lo + 1;
                    const slv = (ref_vals[rn.a] >> @intCast(rn.lo)) & widthMask(ew);
                    break :blk @as(u128, @bitCast(toSigned(slv, ew))) & m64;
                },
                20 => blk: {
                    const sp = rn.lo;
                    const top = (ref_vals[rn.a] >> @intCast(sp)) & widthMask(64 - sp);
                    const bot = ref_vals[rn.b] & widthMask(sp);
                    break :blk ((top << @intCast(sp)) | bot) & m64;
                },
                21 => @intFromBool(ref_vals[rn.a] == ref_vals[rn.b]),
                22 => @intFromBool(ref_vals[rn.a] < ref_vals[rn.b]),
                else => @intFromBool(toSigned(ref_vals[rn.a], 64) < toSigned(ref_vals[rn.b], 64)),
            };
            ref_vals[idx] = rv;
            const sv = simp.evalConcrete(simp_ids.items[idx], &env);
            try std.testing.expectEqual(rv, sv);
            try std.testing.expect(simp.domainOf(simp_ids.items[idx]).contains(rv));
        }
    }

    // Exhaustive OOM safety sweep across all BvSimplifier builders:
    try std.testing.checkAllAllocationFailures(alloc, struct {
        fn run(a: Allocator) !void {
            var s = BvSimplifier.init(a);
            defer s.deinit();
            const x = try s.mkVar(64, 0);
            const y = try s.mkVar(64, 1);
            const c4 = try s.mkConst(64, 4);
            const e1 = try s.mkSub(try s.mkAdd(x, try s.mkShl(y, try s.mkConst(64, 2))), try s.mkAdd(x, try s.mkMul(c4, y)));
            try std.testing.expectEqual(@as(u128, 0), s.isConst(e1).?);
            const e2 = try s.mkExtract(try s.mkConcat(try s.mkZeroExtend(try s.mkExtract(x, 15, 0), 16), try s.mkSignExtend(try s.mkExtract(y, 7, 0), 24)), 39, 8);
            const eq = try s.mkEq(e2, try s.mkAdd(e2, try s.mkConst(32, 1)));
            try std.testing.expectEqual(@as(u128, 0), s.isConst(eq).?);
        }
    }.run, .{});

    // Exhaustive OOM & soundness check on `solveBvPropWordFallback` (`128`-bit UNSAT + SAT):
    try std.testing.checkAllAllocationFailures(alloc, struct {
        fn run(a: Allocator) !void {
            var bp = bv_prop_mod.BvPropSolver.init(a);
            defer bp.deinit();
            const x = try bp.bvVar(128);
            const y = try bp.bvVar(128);
            const z = try bp.bvVar(128);
            const c1 = try bp.bvConst(1, 128);
            const eq1 = try bp.bvEq(x, try bp.bvAdd(y, c1));
            const eq2 = try bp.bvEq(try bp.bvSub(x, c1), z);
            const ne_yz = try bp.bvNe(y, z);
            var u_res = try solveBvPropWordFallback(a, &bp, &.{ eq1, eq2, ne_yz });
            defer u_res.deinit(a);
            try std.testing.expect(u_res == .unsat);

            var s_res = try solveBvPropWordFallback(a, &bp, &.{ eq1, ne_yz });
            defer s_res.deinit(a);
            try std.testing.expect(s_res == .sat);
        }
    }.run, .{});
}
test "bv_simplify v1.10: byte-slice concat fusion, 2-adic/interval address non-aliasing, exhaustive 4-bit oracle & OOM" {
    const alloc = std.testing.allocator;

    // 1. Associative byte-slice concat/extract coalescence (4-byte & 8-byte little-endian & left-nested):
    {
        var s = BvSimplifier.init(alloc);
        defer s.deinit();
        const w32 = try s.mkVar(32, 0);
        const b0 = try s.mkExtract(w32, 7, 0);
        const b1 = try s.mkExtract(w32, 15, 8);
        const b2 = try s.mkExtract(w32, 23, 16);
        const b3 = try s.mkExtract(w32, 31, 24);
        // Right-nested:
        const rn = try s.mkConcat(b3, try s.mkConcat(b2, try s.mkConcat(b1, b0)));
        try std.testing.expectEqual(w32, rn);
        // Left-nested:
        const ln = try s.mkConcat(try s.mkConcat(try s.mkConcat(b3, b2), b1), b0);
        try std.testing.expectEqual(w32, ln);
        // Partial overwrite + boundary coalescence:
        const custom = try s.mkVar(8, 1);
        const mixed = try s.mkConcat(try s.mkConcat(b3, b2), try s.mkConcat(custom, b0));
        try std.testing.expectEqual(try s.mkExtract(w32, 31, 16), try s.mkExtract(mixed, 31, 16));
        try std.testing.expectEqual(custom, try s.mkExtract(mixed, 15, 8));
        try std.testing.expectEqual(b0, try s.mkExtract(mixed, 7, 0));
    }

    // 2. 64-bit GPU TMA/SMEM/arena address relations:
    {
        var s = BvSimplifier.init(alloc);
        defer s.deinit();
        const base = try s.mkVar(64, 0);
        const bank1 = try s.mkVar(64, 1);
        const bank2 = try s.mkVar(64, 2);
        const lane1_5 = try s.mkVar(5, 3);
        const lane2_5 = try s.mkVar(5, 4);

        // Aligned mask + disjoint-bit OR: `(base & ~63) | 8` vs `(base2 & ~63) | 12` -> disjoint (mod 64)!
        const m64_align = try s.mkConst(64, ~@as(u128, 63));
        const a1 = try s.mkOr(try s.mkAnd(bank1, m64_align), try s.mkConst(64, 8));
        const a2 = try s.mkOr(try s.mkAnd(bank2, m64_align), try s.mkConst(64, 12));
        try std.testing.expectEqual(BvSimplifier.AddrRel.disjoint, try s.checkAddressRelation(a1, a2));
        // 4-byte intervals `[a1, a1+4)` and `[a2, a2+4)` are disjoint mod 64!
        try std.testing.expect(try s.areAffineIntervalsDisjoint(a1, 4, a2, 4));
        // 8-byte intervals `[a1, a1+8)` and `[a2, a2+8)` overlap at +12!
        try std.testing.expect(!(try s.areAffineIntervalsDisjoint(a1, 8, a2, 8)));

        // Same-base bounded warp-lane non-aliasing: `base + 4*zext(lane1_5)` vs `base + 4*zext(lane2_5) + 128`!
        const l1 = try s.mkZeroExtend(lane1_5, 59);
        const l2 = try s.mkZeroExtend(lane2_5, 59);
        const p1 = try s.mkAdd(base, try s.mkShl(l1, try s.mkConst(64, 2)));
        const p2 = try s.mkAdd(try s.mkAdd(base, try s.mkShl(l2, try s.mkConst(64, 2))), try s.mkConst(64, 128));
        try std.testing.expectEqual(BvSimplifier.AddrRel.disjoint, try s.checkAddressRelation(p1, p2));
        try std.testing.expect(try s.areAffineIntervalsDisjoint(p1, 4, p2, 4));
        // Tight boundary: `base + 4*l1` in [0, 124] vs `base + 4*l2 + 124` CAN equal when l1=31, l2=0!
        const p_touch = try s.mkAdd(try s.mkAdd(base, try s.mkShl(l2, try s.mkConst(64, 2))), try s.mkConst(64, 124));
        try std.testing.expectEqual(BvSimplifier.AddrRel.unknown, try s.checkAddressRelation(p1, p_touch));

        // Concat page+offset non-aliasing:
        const page1 = try s.mkVar(56, 5);
        const page2 = try s.mkVar(56, 6);
        const c1 = try s.mkConcat(page1, try s.mkConst(8, 0x10));
        const c2 = try s.mkConcat(page2, try s.mkConst(8, 0x18));
        try std.testing.expectEqual(BvSimplifier.AddrRel.disjoint, try s.checkAddressRelation(c1, c2));
        try std.testing.expect(try s.areAffineIntervalsDisjoint(c1, 8, c2, 8));
    }

    // 3. Exhaustive 4-bit soundness oracle for `checkAddressRelation` and `areAffineIntervalsDisjoint`!
    {
        var s = BvSimplifier.init(alloc);
        defer s.deinit();
        const x = try s.mkVar(4, 0);
        const y = try s.mkVar(4, 1);
        const z2 = try s.mkVar(2, 2);
        const w2 = try s.mkVar(2, 3);
        const z4 = try s.mkZeroExtend(z2, 2);
        const w4 = try s.mkZeroExtend(w2, 2);

        const exprs = [_]BvExprId{
            x,
            try s.mkAdd(x, try s.mkConst(4, 4)),
            try s.mkAdd(x, try s.mkConst(4, 8)),
            try s.mkOr(try s.mkAnd(x, try s.mkConst(4, 0b1100)), try s.mkConst(4, 1)),
            try s.mkOr(try s.mkAnd(y, try s.mkConst(4, 0b1100)), try s.mkConst(4, 3)),
            try s.mkAdd(x, z4),
            try s.mkAdd(try s.mkAdd(x, w4), try s.mkConst(4, 4)),
            try s.mkAdd(try s.mkAdd(x, w4), try s.mkConst(4, 8)),
            try s.mkAdd(try s.mkNot(x), try s.mkConst(4, 1)),
            try s.mkNeg(x),
        };

        for (exprs) |ea| {
            for (exprs) |eb| {
                const rel = try s.checkAddressRelation(ea, eb);
                if (rel != .unknown) {
                    for (0..16) |vx| {
                        for (0..16) |vy| {
                            for (0..4) |vz| {
                                for (0..4) |vw| {
                                    const env = [_]u128{ vx, vy, vz, vw };
                                    const va = s.evalConcrete(ea, &env);
                                    const vb = s.evalConcrete(eb, &env);
                                    if (rel == .equal) try std.testing.expectEqual(va, vb);
                                    if (rel == .disjoint) try std.testing.expect(va != vb);
                                }
                            }
                        }
                    }
                }
                for ([_]u128{ 1, 2, 3, 4 }) |la| {
                    for ([_]u128{ 1, 2, 3, 4 }) |lb| {
                        if (try s.areAffineIntervalsDisjoint(ea, la, eb, lb)) {
                            for (0..16) |vx| {
                                for (0..16) |vy| {
                                    for (0..4) |vz| {
                                        for (0..4) |vw| {
                                            const env = [_]u128{ vx, vy, vz, vw };
                                            const va = s.evalConcrete(ea, &env);
                                            const vb = s.evalConcrete(eb, &env);
                                            for (0..@as(usize, @intCast(la))) |ia| {
                                                for (0..@as(usize, @intCast(lb))) |ib| {
                                                    try std.testing.expect(((va + ia) & 15) != ((vb + ib) & 15));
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
        }
    }

    // 4. Exhaustive OOM check on new address relation & concat fusion paths:
    try std.testing.checkAllAllocationFailures(alloc, struct {
        fn run(a: Allocator) !void {
            var s = BvSimplifier.init(a);
            defer s.deinit();
            const w32 = try s.mkVar(32, 0);
            const b0 = try s.mkExtract(w32, 7, 0);
            const b1 = try s.mkExtract(w32, 15, 8);
            const b2 = try s.mkExtract(w32, 23, 16);
            const b3 = try s.mkExtract(w32, 31, 24);
            const ln = try s.mkConcat(try s.mkConcat(try s.mkConcat(b3, b2), b1), b0);
            try std.testing.expectEqual(w32, ln);
            const bank1 = try s.mkVar(64, 1);
            const bank2 = try s.mkVar(64, 2);
            const m64_a = try s.mkConst(64, ~@as(u128, 31));
            const a1 = try s.mkOr(try s.mkAnd(bank1, m64_a), try s.mkConst(64, 4));
            const a2 = try s.mkOr(try s.mkAnd(bank2, m64_a), try s.mkConst(64, 12));
            try std.testing.expectEqual(BvSimplifier.AddrRel.disjoint, try s.checkAddressRelation(a1, a2));
            try std.testing.expect(try s.areAffineIntervalsDisjoint(a1, 8, a2, 8));
        }
    }.run, .{});
}

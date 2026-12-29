const std = @import("std");
const Allocator = std.mem.Allocator;
const word_bv_opt = @import("word_bv_opt.zig");
const proof_io = @import("proof_io.zig");
pub const ModResidue = word_bv_opt.ModResidue;

pub const NodeId = u32;

pub const BvPropError = Allocator.Error || error{
    InvalidWidth,
    WidthMismatch,
    InvalidExtractRange,
};

pub inline fn widthMask128(width: u8) u128 {
    std.debug.assert(width >= 1 and width <= 128);
    if (width >= 128) return std.math.maxInt(u128);
    return (@as(u128, 1) << @intCast(width)) - 1;
}

pub inline fn signBitMask128(width: u8) u128 {
    std.debug.assert(width >= 1 and width <= 128);
    return @as(u128, 1) << @intCast(width - 1);
}

pub inline fn signMin128(width: u8) i128 {
    std.debug.assert(width >= 1 and width <= 128);
    if (width >= 128) return std.math.minInt(i128);
    return -(@as(i128, 1) << @intCast(width - 1));
}

pub inline fn signMax128(width: u8) i128 {
    std.debug.assert(width >= 1 and width <= 128);
    if (width >= 128) return std.math.maxInt(i128);
    return (@as(i128, 1) << @intCast(width - 1)) - 1;
}

pub inline fn sext128(val: u128, width: u8) i128 {
    std.debug.assert(width >= 1 and width <= 128);
    if (width >= 128) return @bitCast(val);
    const sh: u7 = @intCast(128 - @as(u16, width));
    const shifted = (val & widthMask128(width)) << sh;
    return @as(i128, @bitCast(shifted)) >> sh;
}

pub inline fn fromSigned128(sval: i128, width: u8) u128 {
    return @as(u128, @bitCast(sval)) & widthMask128(width);
}

/// Overflow-free `|sval|` in `u128` (handles `minInt(i128)` -> `1 << 127` cleanly).
pub inline fn signedAbs128(sval: i128) u128 {
    const raw: u128 = @bitCast(sval);
    return if (sval < 0) (0 -% raw) else raw;
}

/// Exact SMT-LIB2 `bvsdiv` on `1..128`-bit words (`bvsdiv(s, 0) = (s <s 0) ? 1 : ~0`, `bvsdiv(INT_MIN, -1) = INT_MIN`).
pub fn sdivConst128(width: u8, va_raw: u128, vb_raw: u128) u128 {
    const m = widthMask128(width);
    const sbit = signBitMask128(width);
    const va = va_raw & m;
    const vb = vb_raw & m;
    const sa_neg = (va & sbit) != 0;
    if (vb == 0) return if (sa_neg) 1 else m;
    const sb_neg = (vb & sbit) != 0;
    const abs_a: u128 = if (sa_neg) (0 -% va) & m else va;
    const abs_b: u128 = if (sb_neg) (0 -% vb) & m else vb;
    const uq = abs_a / abs_b;
    return if (sa_neg != sb_neg) (0 -% uq) & m else uq & m;
}

/// Exact SMT-LIB2 `bvsrem` on `1..128`-bit words (sign follows dividend `va`; `bvsrem(va, 0) == va`).
pub fn sremConst128(width: u8, va_raw: u128, vb_raw: u128) u128 {
    const m = widthMask128(width);
    const sbit = signBitMask128(width);
    const va = va_raw & m;
    const vb = vb_raw & m;
    if (vb == 0) return va;
    const sa_neg = (va & sbit) != 0;
    const sb_neg = (vb & sbit) != 0;
    const abs_a: u128 = if (sa_neg) (0 -% va) & m else va;
    const abs_b: u128 = if (sb_neg) (0 -% vb) & m else vb;
    const ur = abs_a % abs_b;
    return if (sa_neg) (0 -% ur) & m else ur & m;
}

/// Exact SMT-LIB2 `bvsmod` on `1..128`-bit words (sign follows divisor `vb`; `bvsmod(va, 0) == va`).
pub fn smodConst128(width: u8, va_raw: u128, vb_raw: u128) u128 {
    const m = widthMask128(width);
    const sbit = signBitMask128(width);
    const va = va_raw & m;
    const vb = vb_raw & m;
    if (vb == 0) return va;
    const sa_neg = (va & sbit) != 0;
    const sb_neg = (vb & sbit) != 0;
    const abs_a: u128 = if (sa_neg) (0 -% va) & m else va;
    const abs_b: u128 = if (sb_neg) (0 -% vb) & m else vb;
    const ur = abs_a % abs_b;
    if (ur == 0) return 0;
    if (!sa_neg and !sb_neg) return ur & m;
    if (sa_neg and !sb_neg) return ((0 -% ur) +% vb) & m;
    if (!sa_neg and sb_neg) return (ur +% vb) & m;
    return (0 -% ur) & m;
}

/// Exact Hacker's Delight (Ch. 4-3) minimum of `x | y` for `x in [a_in, b_in]`, `y in [c_in, d_in]`.
pub fn minOrRange128(a_in: u128, b_in: u128, c_in: u128, d_in: u128, width: u8) u128 {
    const mask = widthMask128(width);
    var a = a_in & mask;
    const b = b_in & mask;
    var c = c_in & mask;
    const d = d_in & mask;
    var m: u128 = signBitMask128(width);
    while (m != 0) : (m >>= 1) {
        if ((~a & c & m) != 0) {
            const temp = ((a | m) & (0 -% m)) & mask;
            if (temp <= b) {
                a = temp;
                break;
            }
        } else if ((a & ~c & m) != 0) {
            const temp = ((c | m) & (0 -% m)) & mask;
            if (temp <= d) {
                c = temp;
                break;
            }
        }
    }
    return (a | c) & mask;
}

/// Exact Hacker's Delight (Ch. 4-3) maximum of `x | y` for `x in [a_in, b_in]`, `y in [c_in, d_in]`.
pub fn maxOrRange128(a_in: u128, b_in: u128, c_in: u128, d_in: u128, width: u8) u128 {
    const mask = widthMask128(width);
    const a = a_in & mask;
    var b = b_in & mask;
    const c = c_in & mask;
    var d = d_in & mask;
    var m: u128 = signBitMask128(width);
    while (m != 0) : (m >>= 1) {
        if ((b & d & m) != 0) {
            const t1 = (b - m) | (m - 1);
            if (t1 >= a) {
                b = t1;
                break;
            }
            const t2 = (d - m) | (m - 1);
            if (t2 >= c) {
                d = t2;
                break;
            }
        }
    }
    return (b | d) & mask;
}

/// Exact minimum of `x & y` for `x in [a, b]`, `y in [c, d]`.
pub inline fn minAndRange128(a: u128, b: u128, c: u128, d: u128, width: u8) u128 {
    const mask = widthMask128(width);
    return (~maxOrRange128((~b) & mask, (~a) & mask, (~d) & mask, (~c) & mask, width)) & mask;
}

/// Exact maximum of `x & y` for `x in [a, b]`, `y in [c, d]`.
pub inline fn maxAndRange128(a: u128, b: u128, c: u128, d: u128, width: u8) u128 {
    const mask = widthMask128(width);
    return (~minOrRange128((~b) & mask, (~a) & mask, (~d) & mask, (~c) & mask, width)) & mask;
}

/// Exact minimum of `x ^ y` for `x in [a, b]`, `y in [c, d]`.
pub inline fn minXorRange128(a: u128, b: u128, c: u128, d: u128, width: u8) u128 {
    const mask = widthMask128(width);
    return minAndRange128(a, b, (~d) & mask, (~c) & mask, width) |
        minAndRange128((~b) & mask, (~a) & mask, c, d, width);
}

/// Exact maximum of `x ^ y` for `x in [a, b]`, `y in [c, d]`.
pub inline fn maxXorRange128(a: u128, b: u128, c: u128, d: u128, width: u8) u128 {
    const mask = widthMask128(width);
    return (~minXorRange128(a, b, (~d) & mask, (~c) & mask, width)) & mask;
}

/// Computes the exact multiplicative inverse of an ODD integer `odd` modulo `2^128`
/// using 6 iterations of quadratic Newton-Raphson (`x_{k+1} = x_k * (2 - odd * x_k)`).
pub inline fn modInverseOdd128(odd: u128) u128 {
    std.debug.assert((odd & 1) == 1);
    var inv: u128 = odd;
    inline for (0..6) |_| {
        inv *%= 2 -% (odd *% inv);
    }
    std.debug.assert(odd *% inv == 1);
    return inv;
}

inline fn lowMaskBelow(bit_idx: u8) u128 {
    if (bit_idx == 0) return 0;
    if (bit_idx >= 128) return std.math.maxInt(u128);
    return (@as(u128, 1) << @intCast(bit_idx)) - 1;
}

/// Returns the smallest `v >= lo` (`v <= widthMask128(width)`) satisfying `(v & kz) == 0` and `(v & k1) == k1`,
/// or `null` if no such `width`-bit value exists!
pub fn minCompatibleAbove(lo_in: u128, kz: u128, k1: u128, width: u8) ?u128 {
    const m = widthMask128(width);
    if ((kz & k1) != 0) return null;
    const lo = lo_in & m;
    if ((lo & kz) == 0 and (lo & k1) == k1) return lo;
    const max_possible = m & ~kz;
    if (lo > max_possible) return null;

    const v = lo;
    var b: u8 = width;
    while (b > 0) {
        b -= 1;
        const bit = @as(u128, 1) << @intCast(b);
        if ((v & bit) == 0 and (k1 & bit) != 0) {
            const below = lowMaskBelow(b);
            return ((v | bit) & ~below) | (k1 & below);
        }
        if ((v & bit) != 0 and (kz & bit) != 0) {
            var j: u8 = b + 1;
            while (j < width) : (j += 1) {
                const jbit = @as(u128, 1) << @intCast(j);
                if ((v & jbit) == 0 and (kz & jbit) == 0) {
                    const below_j = lowMaskBelow(j);
                    return ((v | jbit) & ~below_j) | (k1 & below_j);
                }
            }
            return null;
        }
    }
    return v;
}

/// Returns the largest `v <= hi` (`v <= widthMask128(width)`) satisfying `(v & kz) == 0` and `(v & k1) == k1`,
/// or `null` if no such `width`-bit value exists!
pub fn maxCompatibleBelow(hi_in: u128, kz: u128, k1: u128, width: u8) ?u128 {
    const m = widthMask128(width);
    if ((kz & k1) != 0) return null;
    const hi = hi_in & m;
    if ((hi & kz) == 0 and (hi & k1) == k1) return hi;
    if (hi < k1) return null;

    const v = hi;
    var b: u8 = width;
    while (b > 0) {
        b -= 1;
        const bit = @as(u128, 1) << @intCast(b);
        if ((v & bit) != 0 and (kz & bit) != 0) {
            const below = lowMaskBelow(b);
            return ((v & ~bit) & ~below) | ((~kz) & below);
        }
        if ((v & bit) == 0 and (k1 & bit) != 0) {
            var j: u8 = b + 1;
            while (j < width) : (j += 1) {
                const jbit = @as(u128, 1) << @intCast(j);
                if ((v & jbit) != 0 and (k1 & jbit) == 0) {
                    const below_j = lowMaskBelow(j);
                    return ((v & ~jbit) & ~below_j) | ((~kz) & below_j);
                }
            }
            return null;
        }
    }
    return v;
}

/// 128-bit Word-Level Abstract Domain (`BvAbsVal`):
/// Simultaneously tracks 3-valued known bits (`known_zero`, `known_one`), exact unsigned bounds `[umin, umax]`,
/// and exact two's-complement signed bounds `[smin, smax]` with mutual fixpoint normalization.
pub const BvAbsVal = struct {
    width: u8,
    empty: bool = false,
    known_zero: u128,
    known_one: u128,
    umin: u128,
    umax: u128,
    smin: i128,
    smax: i128,

    pub fn top(width: u8) BvAbsVal {
        const m = widthMask128(width);
        return .{
            .width = width,
            .empty = false,
            .known_zero = 0,
            .known_one = 0,
            .umin = 0,
            .umax = m,
            .smin = signMin128(width),
            .smax = signMax128(width),
        };
    }

    pub fn bottom(width: u8) BvAbsVal {
        var r = top(width);
        r.empty = true;
        return r;
    }

    pub fn constant(width: u8, raw_val: u128) BvAbsVal {
        const m = widthMask128(width);
        const v = raw_val & m;
        const sv = sext128(v, width);
        return .{
            .width = width,
            .empty = false,
            .known_zero = (~v) & m,
            .known_one = v,
            .umin = v,
            .umax = v,
            .smin = sv,
            .smax = sv,
        };
    }

    pub fn fromUnsignedRange(width: u8, lo: u128, hi: u128) BvAbsVal {
        const m = widthMask128(width);
        if ((lo & m) > (hi & m)) return bottom(width);
        var r = top(width);
        r.umin = lo & m;
        r.umax = hi & m;
        return r.normalize();
    }

    pub fn fromSignedRange(width: u8, slo: i128, shi: i128) BvAbsVal {
        if (slo > shi) return bottom(width);
        var r = top(width);
        r.smin = @max(slo, signMin128(width));
        r.smax = @min(shi, signMax128(width));
        if (r.smin > r.smax) return bottom(width);
        return r.normalize();
    }

    pub const NatBridgeBounds = struct {
        lo: i128,
        hi: i128,
        /// Exact power-of-two low-bit modulus `2^k` (`k <= 62`, or `0` if bit 0 is unknown).
        low_mod: i128,
        /// Exact remainder `0 <= low_rem < low_mod`.
        low_rem: i128,
    };

    /// Extracts exact unsigned integer interval `[lo, hi]` and low-bit power-of-two congruence
    /// `low_mod | (nat - low_rem)` for bridging `BvPropSolver` into `LiaSolver` (`width <= 127`).
    pub fn toNatBridgeBounds(self: BvAbsVal) ?NatBridgeBounds {
        if (self.empty or self.width > 127) return null;
        const max_i128_u: u128 = @intCast(std.math.maxInt(i128));
        if (self.umin > max_i128_u) return null;
        const lo_i: i128 = @intCast(self.umin);
        const hi_i: i128 = @intCast(@min(self.umax, max_i128_u));
        const known_mask = (self.known_zero | self.known_one) & widthMask128(self.width);
        const k_low: u8 = @min(@as(u8, @intCast(@ctz(~known_mask))), @min(self.width, @as(u8, 62)));
        if (k_low == 0) {
            return .{ .lo = lo_i, .hi = hi_i, .low_mod = 0, .low_rem = 0 };
        }
        const mod_i: i128 = @as(i128, 1) << @intCast(k_low);
        const rem_mask: u128 = (@as(u128, 1) << @intCast(k_low)) - 1;
        const rem_i: i128 = @intCast(self.known_one & rem_mask);
        return .{ .lo = lo_i, .hi = hi_i, .low_mod = mod_i, .low_rem = rem_i };
    }

    /// Converts integer bounds `[lo_in, hi_in]` on `bv2nat(x)` into an unsigned `BvAbsVal` refinement.
    pub fn fromNatBounds(width: u8, lo_in: i128, hi_in: i128) BvAbsVal {
        if (width == 0 or width > 128 or lo_in > hi_in or hi_in < 0) return bottom(width);
        const m = widthMask128(width);
        const lo_u: u128 = if (lo_in <= 0) 0 else @intCast(lo_in);
        if (lo_u > m) return bottom(width);
        const hi_u: u128 = @min(m, @as(u128, @intCast(hi_in)));
        if (lo_u > hi_u) return bottom(width);
        return fromUnsignedRange(width, lo_u, hi_u);
    }

    pub fn isEmpty(self: BvAbsVal) bool {
        return self.empty;
    }

    pub fn isConst(self: BvAbsVal) ?u128 {
        if (self.empty) return null;
        if (self.umin == self.umax) return self.umin;
        const m = widthMask128(self.width);
        if ((self.known_zero | self.known_one) == m) return self.known_one;
        return null;
    }

    pub fn eql(a: BvAbsVal, b: BvAbsVal) bool {
        if (a.empty and b.empty) return a.width == b.width;
        return a.width == b.width and
            a.empty == b.empty and
            a.known_zero == b.known_zero and
            a.known_one == b.known_one and
            a.umin == b.umin and
            a.umax == b.umax and
            a.smin == b.smin and
            a.smax == b.smax;
    }

    pub fn contains(self: BvAbsVal, raw_val: u128) bool {
        if (self.empty) return false;
        const v = raw_val & widthMask128(self.width);
        if ((v & self.known_zero) != 0) return false;
        if ((v & self.known_one) != self.known_one) return false;
        if (v < self.umin or v > self.umax) return false;
        const sv = sext128(v, self.width);
        return sv >= self.smin and sv <= self.smax;
    }

    const UnsignedSeg = struct { lo: u128, hi: u128 };
    const SegPair = struct { len: u8, items: [2]UnsignedSeg };

    /// Decomposes `self` into its 1 or 2 contiguous unsigned intervals (`[0, smax]` and `[2^w + smin, umax]` when straddling 0).
    pub inline fn unsignedSegments(self: BvAbsVal) SegPair {
        const w = self.width;
        const sbit = signBitMask128(w);
        if (self.smin < 0 and self.smax >= 0 and self.umin < sbit and self.umax >= sbit) {
            const pos_hi = @min(self.umax, @as(u128, @intCast(self.smax)));
            const neg_lo = @max(self.umin, fromSigned128(self.smin, w));
            if (self.umin <= pos_hi and neg_lo <= self.umax) {
                return .{
                    .len = 2,
                    .items = .{
                        .{ .lo = self.umin, .hi = pos_hi },
                        .{ .lo = neg_lo, .hi = self.umax },
                    },
                };
            }
        }
        return .{ .len = 1, .items = .{ .{ .lo = self.umin, .hi = self.umax }, .{ .lo = 0, .hi = 0 } } };
    }

    inline fn rangePrefixKnownBits(lo: u128, hi: u128, m: u128) struct { kz: u128, k1: u128 } {
        const diff = lo ^ hi;
        const prefix_mask: u128 = if (diff == 0)
            m
        else blk: {
            const lz: u32 = @clz(diff);
            const diff_width: u8 = @intCast(128 - lz);
            break :blk (~lowMaskBelow(diff_width)) & m;
        };
        return .{
            .kz = (~lo) & prefix_mask,
            .k1 = lo & prefix_mask,
        };
    }

    /// Exact Galois reduced product of `KnownBits(w) × UnsignedInterval(w) × SignedInterval(w)`.
    pub fn normalize(self: BvAbsVal) BvAbsVal {
        if (self.empty) return bottom(self.width);
        const w = self.width;
        const m = widthMask128(w);
        const sbit = signBitMask128(w);
        const s_lo_lim = signMin128(w);
        const s_hi_lim = signMax128(w);

        var kz = self.known_zero & m;
        var k1 = self.known_one & m;
        var u_lo = self.umin & m;
        var u_hi = self.umax & m;
        var s_lo = @max(self.smin, s_lo_lim);
        var s_hi = @min(self.smax, s_hi_lim);

        var iter: usize = 0;
        while (iter < 4) : (iter += 1) {
            if ((kz & k1) != 0 or u_lo > u_hi or s_lo > s_hi) return bottom(w);
            const prev_kz = kz;
            const prev_k1 = k1;
            const prev_ulo = u_lo;
            const prev_uhi = u_hi;
            const prev_slo = s_lo;
            const prev_shi = s_hi;

            if ((kz & sbit) != 0) s_lo = @max(s_lo, 0);
            if ((k1 & sbit) != 0) s_hi = @min(s_hi, -1);
            if (s_lo > s_hi) return bottom(w);

            if (s_lo >= 0) {
                kz |= sbit;
                u_lo = @max(u_lo, @as(u128, @intCast(s_lo)));
                u_hi = @min(u_hi, @as(u128, @intCast(s_hi)));
                if (u_lo > u_hi) return bottom(w);
                u_lo = minCompatibleAbove(u_lo, kz, k1, w) orelse return bottom(w);
                u_hi = maxCompatibleBelow(u_hi, kz, k1, w) orelse return bottom(w);
                if (u_lo > u_hi) return bottom(w);
                const pk = rangePrefixKnownBits(u_lo, u_hi, m);
                kz |= pk.kz;
                k1 |= pk.k1;
                s_lo = @intCast(u_lo);
                s_hi = @intCast(u_hi);
            } else if (s_hi < 0) {
                k1 |= sbit;
                u_lo = @max(u_lo, fromSigned128(s_lo, w));
                u_hi = @min(u_hi, fromSigned128(s_hi, w));
                if (u_lo > u_hi) return bottom(w);
                u_lo = minCompatibleAbove(u_lo, kz, k1, w) orelse return bottom(w);
                u_hi = maxCompatibleBelow(u_hi, kz, k1, w) orelse return bottom(w);
                if (u_lo > u_hi) return bottom(w);
                const pk = rangePrefixKnownBits(u_lo, u_hi, m);
                kz |= pk.kz;
                k1 |= pk.k1;
                s_lo = sext128(u_lo, w);
                s_hi = sext128(u_hi, w);
            } else {
                // Signed range straddles zero (`s_lo < 0 <= s_hi`): intersect both two's-complement halves with `(kz, k1)`!
                const pos_floor = u_lo;
                const pos_cap = @min(u_hi, @as(u128, @intCast(s_hi)));
                const neg_floor = @max(u_lo, fromSigned128(s_lo, w));
                const neg_cap = u_hi;

                const pos_min = if (pos_floor <= pos_cap) minCompatibleAbove(pos_floor, kz | sbit, k1, w) else null;
                const pos_max = if (pos_floor <= pos_cap) maxCompatibleBelow(pos_cap, kz | sbit, k1, w) else null;
                const pos_ok = pos_min != null and pos_max != null and pos_min.? <= pos_max.?;

                const neg_min = if (neg_floor <= neg_cap) minCompatibleAbove(neg_floor, kz, k1 | sbit, w) else null;
                const neg_max = if (neg_floor <= neg_cap) maxCompatibleBelow(neg_cap, kz, k1 | sbit, w) else null;
                const neg_ok = neg_min != null and neg_max != null and neg_min.? <= neg_max.?;

                if (!pos_ok and !neg_ok) return bottom(w);
                if (pos_ok and !neg_ok) {
                    kz |= sbit;
                    u_lo = pos_min.?;
                    u_hi = pos_max.?;
                    const pk = rangePrefixKnownBits(u_lo, u_hi, m);
                    kz |= pk.kz;
                    k1 |= pk.k1;
                    s_lo = @intCast(u_lo);
                    s_hi = @intCast(u_hi);
                } else if (!pos_ok and neg_ok) {
                    k1 |= sbit;
                    u_lo = neg_min.?;
                    u_hi = neg_max.?;
                    const pk = rangePrefixKnownBits(u_lo, u_hi, m);
                    kz |= pk.kz;
                    k1 |= pk.k1;
                    s_lo = sext128(u_lo, w);
                    s_hi = sext128(u_hi, w);
                } else {
                    u_lo = pos_min.?;
                    u_hi = neg_max.?;
                    s_lo = sext128(neg_min.?, w);
                    s_hi = @intCast(pos_max.?);
                    const pk_pos = rangePrefixKnownBits(pos_min.?, pos_max.?, m);
                    const pk_neg = rangePrefixKnownBits(neg_min.?, neg_max.?, m);
                    kz |= (pk_pos.kz & pk_neg.kz);
                    k1 |= (pk_pos.k1 & pk_neg.k1);
                }
            }

            if (kz == prev_kz and k1 == prev_k1 and u_lo == prev_ulo and u_hi == prev_uhi and s_lo == prev_slo and s_hi == prev_shi) break;
        }

        if ((kz & k1) != 0 or u_lo > u_hi or s_lo > s_hi) return bottom(w);
        return .{
            .width = w,
            .empty = false,
            .known_zero = kz,
            .known_one = k1,
            .umin = u_lo,
            .umax = u_hi,
            .smin = s_lo,
            .smax = s_hi,
        };
    }

    pub fn meet(a: BvAbsVal, b: BvAbsVal) BvAbsVal {
        std.debug.assert(a.width == b.width);
        if (a.empty or b.empty) return bottom(a.width);
        return (BvAbsVal{
            .width = a.width,
            .empty = false,
            .known_zero = a.known_zero | b.known_zero,
            .known_one = a.known_one | b.known_one,
            .umin = @max(a.umin, b.umin),
            .umax = @min(a.umax, b.umax),
            .smin = @max(a.smin, b.smin),
            .smax = @min(a.smax, b.smax),
        }).normalize();
    }

    pub fn projectValue(self: BvAbsVal, seed: u128) u128 {
        const m = widthMask128(self.width);
        var v = ((seed & m) | self.known_one) & ~self.known_zero;
        if (v < self.umin) {
            v = minCompatibleAbove(self.umin, self.known_zero, self.known_one, self.width) orelse self.umin;
        } else if (v > self.umax) {
            v = maxCompatibleBelow(self.umax, self.known_zero, self.known_one, self.width) orelse self.umax;
        }
        const sv = sext128(v, self.width);
        if (sv < self.smin or sv > self.smax) {
            if (self.smin >= 0) {
                const target = @max(self.umin, @as(u128, @intCast(self.smin)));
                v = minCompatibleAbove(target, self.known_zero, self.known_one, self.width) orelse self.umin;
            } else if (self.smax < 0) {
                const target = @min(self.umax, fromSigned128(self.smax, self.width));
                v = maxCompatibleBelow(target, self.known_zero, self.known_one, self.width) orelse self.umax;
            } else {
                const sbit = signBitMask128(self.width);
                const pos_hi = @min(self.umax, @as(u128, @intCast(self.smax)));
                if (self.umin <= pos_hi) {
                    if (minCompatibleAbove(self.umin, self.known_zero | sbit, self.known_one, self.width)) |cand| {
                        if (cand <= pos_hi) return cand;
                    }
                }
                const neg_lo = @max(self.umin, fromSigned128(self.smin, self.width));
                if (minCompatibleAbove(neg_lo, self.known_zero, self.known_one | sbit, self.width)) |cand| {
                    if (cand <= self.umax) return cand;
                }
            }
        }
        return v;
    }

    pub fn evalNot(a: BvAbsVal) BvAbsVal {
        if (a.empty) return bottom(a.width);
        const m = widthMask128(a.width);
        return (BvAbsVal{
            .width = a.width,
            .known_zero = a.known_one,
            .known_one = a.known_zero,
            .umin = m - a.umax,
            .umax = m - a.umin,
            .smin = ~a.smax,
            .smax = ~a.smin,
        }).normalize();
    }

    pub fn evalNeg(a: BvAbsVal) BvAbsVal {
        if (a.empty) return bottom(a.width);
        return evalSub(constant(a.width, 0), a);
    }

    fn evalBitwiseReduced(a: BvAbsVal, b: BvAbsVal, kz: u128, k1: u128, kind: enum { and_, or_, xor }) BvAbsVal {
        const w = a.width;
        const m = widthMask128(w);
        const sbit = signBitMask128(w);
        const sa = a.unsignedSegments();
        const sb = b.unsignedSegments();

        var u_lo: u128 = m;
        var u_hi: u128 = 0;
        var s_lo: i128 = signMax128(w);
        var s_hi: i128 = signMin128(w);

        for (sa.items[0..sa.len]) |seg_a| {
            for (sb.items[0..sb.len]) |seg_b| {
                const p_lo = switch (kind) {
                    .and_ => minAndRange128(seg_a.lo, seg_a.hi, seg_b.lo, seg_b.hi, w),
                    .or_ => minOrRange128(seg_a.lo, seg_a.hi, seg_b.lo, seg_b.hi, w),
                    .xor => minXorRange128(seg_a.lo, seg_a.hi, seg_b.lo, seg_b.hi, w),
                };
                const p_hi = switch (kind) {
                    .and_ => maxAndRange128(seg_a.lo, seg_a.hi, seg_b.lo, seg_b.hi, w),
                    .or_ => maxOrRange128(seg_a.lo, seg_a.hi, seg_b.lo, seg_b.hi, w),
                    .xor => maxXorRange128(seg_a.lo, seg_a.hi, seg_b.lo, seg_b.hi, w),
                };
                u_lo = @min(u_lo, p_lo);
                u_hi = @max(u_hi, p_hi);
                if (p_hi < sbit) {
                    s_lo = @min(s_lo, @as(i128, @intCast(p_lo)));
                    s_hi = @max(s_hi, @as(i128, @intCast(p_hi)));
                } else if (p_lo >= sbit) {
                    s_lo = @min(s_lo, sext128(p_lo, w));
                    s_hi = @max(s_hi, sext128(p_hi, w));
                } else {
                    s_lo = signMin128(w);
                    s_hi = signMax128(w);
                }
            }
        }

        return (BvAbsVal{
            .width = w,
            .known_zero = kz,
            .known_one = k1,
            .umin = @max(u_lo, k1),
            .umax = @min(u_hi, m & ~kz),
            .smin = s_lo,
            .smax = s_hi,
        }).normalize();
    }

    pub fn evalAnd(a: BvAbsVal, b: BvAbsVal) BvAbsVal {
        if (a.empty or b.empty) return bottom(a.width);
        const m = widthMask128(a.width);
        const kz = (a.known_zero | b.known_zero) & m;
        const k1 = (a.known_one & b.known_one) & m;
        return evalBitwiseReduced(a, b, kz, k1, .and_);
    }

    pub fn evalOr(a: BvAbsVal, b: BvAbsVal) BvAbsVal {
        if (a.empty or b.empty) return bottom(a.width);
        const m = widthMask128(a.width);
        const kz = (a.known_zero & b.known_zero) & m;
        const k1 = (a.known_one | b.known_one) & m;
        return evalBitwiseReduced(a, b, kz, k1, .or_);
    }

    pub fn evalXor(a: BvAbsVal, b: BvAbsVal) BvAbsVal {
        if (a.empty or b.empty) return bottom(a.width);
        const m = widthMask128(a.width);
        const kz = ((a.known_zero & b.known_zero) | (a.known_one & b.known_one)) & m;
        const k1 = ((a.known_zero & b.known_one) | (a.known_one & b.known_zero)) & m;
        return evalBitwiseReduced(a, b, kz, k1, .xor);
    }

    pub fn evalAdd(a: BvAbsVal, b: BvAbsVal) BvAbsVal {
        if (a.empty or b.empty) return bottom(a.width);
        const w = a.width;
        if (a.isConst()) |ca| {
            if (b.isConst()) |cb| return constant(w, ca +% cb);
        }
        const m = widthMask128(w);

        const a_max = m & ~a.known_zero;
        const b_max = m & ~b.known_zero;
        const sum_min_ov = @addWithOverflow(a.known_one, b.known_one);
        const sum_max_ov = @addWithOverflow(a_max, b_max);
        const possible_sum_min = sum_min_ov[0] & m;
        const possible_sum_max = sum_max_ov[0] & m;
        const carries_min = possible_sum_min ^ a.known_one ^ b.known_one;
        const carries_max = possible_sum_max ^ a_max ^ b_max;
        const known_carries = ~(carries_min ^ carries_max);
        const known_operand_bits = (a.known_zero | a.known_one) & (b.known_zero | b.known_one);
        const known_mask = known_operand_bits & known_carries & m;
        const kz = (~possible_sum_min) & known_mask;
        const k1 = possible_sum_min & known_mask;

        var u_lo: u128 = 0;
        var u_hi: u128 = m;
        const sa = a.unsignedSegments();
        const sb = b.unsignedSegments();
        var seg_u_lo: u128 = m;
        var seg_u_hi: u128 = 0;
        var seg_exact = true;
        for (sa.items[0..sa.len]) |seg_a| {
            for (sb.items[0..sb.len]) |seg_b| {
                const hi_s = @addWithOverflow(seg_a.hi, seg_b.hi);
                const lo_s = @addWithOverflow(seg_a.lo, seg_b.lo);
                if (hi_s[1] == 0 and hi_s[0] <= m) {
                    seg_u_lo = @min(seg_u_lo, lo_s[0]);
                    seg_u_hi = @max(seg_u_hi, hi_s[0]);
                } else if (lo_s[1] != 0 or lo_s[0] > m) {
                    const w_lo = lo_s[0] & m;
                    const w_hi = hi_s[0] & m;
                    if (w_lo <= w_hi) {
                        seg_u_lo = @min(seg_u_lo, w_lo);
                        seg_u_hi = @max(seg_u_hi, w_hi);
                    } else {
                        seg_exact = false;
                    }
                } else {
                    seg_exact = false;
                }
            }
        }
        if (seg_exact and seg_u_lo <= seg_u_hi) {
            u_lo = seg_u_lo;
            u_hi = seg_u_hi;
        }

        var s_lo = signMin128(w);
        var s_hi = signMax128(w);
        const s_add_lo = @addWithOverflow(a.smin, b.smin);
        const s_add_hi = @addWithOverflow(a.smax, b.smax);
        if (s_add_lo[1] == 0 and s_add_hi[1] == 0 and s_add_lo[0] >= s_lo and s_add_hi[0] <= s_hi) {
            s_lo = s_add_lo[0];
            s_hi = s_add_hi[0];
        } else if (s_add_hi[1] != 0 and s_add_lo[1] != 0 and s_add_lo[0] < s_lo and s_add_hi[0] < s_lo) {
            // Exact two's-complement negative wrap-around into positive signed territory (`INT_MIN - k` -> `INT_MAX + 1 - k`)!
            const w_slo = sext128(fromSigned128(a.smin, w) +% fromSigned128(b.smin, w), w);
            const w_shi = sext128(fromSigned128(a.smax, w) +% fromSigned128(b.smax, w), w);
            if (w_slo <= w_shi and w_slo >= 0) {
                s_lo = w_slo;
                s_hi = w_shi;
            }
        } else if ((s_add_lo[1] != 0 or s_add_lo[0] > s_hi) and (s_add_hi[1] != 0 or s_add_hi[0] > s_hi)) {
            // Exact two's-complement positive wrap-around into negative signed territory (`INT_MAX + k` -> `INT_MIN + k - 1`)!
            const w_slo = sext128(fromSigned128(a.smin, w) +% fromSigned128(b.smin, w), w);
            const w_shi = sext128(fromSigned128(a.smax, w) +% fromSigned128(b.smax, w), w);
            if (w_slo <= w_shi and w_shi < 0) {
                s_lo = w_slo;
                s_hi = w_shi;
            }
        }

        return (BvAbsVal{
            .width = w,
            .known_zero = kz,
            .known_one = k1,
            .umin = u_lo,
            .umax = u_hi,
            .smin = s_lo,
            .smax = s_hi,
        }).normalize();
    }

    pub fn evalSub(a: BvAbsVal, b: BvAbsVal) BvAbsVal {
        if (a.empty or b.empty) return bottom(a.width);
        const w = a.width;
        if (a.isConst()) |ca| {
            if (b.isConst()) |cb| return constant(w, ca -% cb);
        }
        var res = evalAdd(evalAdd(a, evalNot(b)), constant(w, 1));
        if (res.empty) return res;
        if (a.umin >= b.umax) {
            res.umin = @max(res.umin, a.umin - b.umax);
            res.umax = @min(res.umax, a.umax - b.umin);
        }
        const s_sub_lo = @subWithOverflow(a.smin, b.smax);
        const s_sub_hi = @subWithOverflow(a.smax, b.smin);
        if (s_sub_lo[1] == 0 and s_sub_hi[1] == 0 and
            s_sub_lo[0] >= signMin128(w) and s_sub_hi[0] <= signMax128(w))
        {
            res.smin = @max(res.smin, s_sub_lo[0]);
            res.smax = @min(res.smax, s_sub_hi[0]);
        }
        return res.normalize();
    }

    pub fn evalMul(a: BvAbsVal, b: BvAbsVal) BvAbsVal {
        if (a.empty or b.empty) return bottom(a.width);
        const w = a.width;
        const m = widthMask128(w);
        if (a.isConst()) |ca| {
            if (b.isConst()) |cb| return constant(w, (ca *% cb) & m);
            if (ca == 0) return constant(w, 0);
            if (ca == 1) return b;
        }
        if (b.isConst()) |cb| {
            if (cb == 0) return constant(w, 0);
            if (cb == 1) return a;
        }

        const a_max = m & ~a.known_zero;
        const b_max = m & ~b.known_zero;
        const tz_a: u32 = if (a_max == 0) w else @min(@as(u32, w), @as(u32, @ctz(a_max)));
        const tz_b: u32 = if (b_max == 0) w else @min(@as(u32, w), @as(u32, @ctz(b_max)));
        const tz_prod: u8 = @intCast(@min(@as(u32, w), tz_a + tz_b));
        const kz: u128 = lowMaskBelow(tz_prod) & m;
        var k1: u128 = 0;
        if ((a.known_one & 1) == 1 and (b.known_one & 1) == 1) {
            k1 |= 1;
        }

        var u_lo: u128 = 0;
        var u_hi: u128 = m;
        const prod_hi = @mulWithOverflow(a.umax, b.umax);
        if (prod_hi[1] == 0 and prod_hi[0] <= m) {
            u_lo = a.umin * b.umin;
            u_hi = prod_hi[0];
        }

        var s_lo = signMin128(w);
        var s_hi = signMax128(w);
        const c00 = @mulWithOverflow(a.smin, b.smin);
        const c01 = @mulWithOverflow(a.smin, b.smax);
        const c10 = @mulWithOverflow(a.smax, b.smin);
        const c11 = @mulWithOverflow(a.smax, b.smax);
        if (c00[1] == 0 and c01[1] == 0 and c10[1] == 0 and c11[1] == 0) {
            const p_min = @min(@min(c00[0], c01[0]), @min(c10[0], c11[0]));
            const p_max = @max(@max(c00[0], c01[0]), @max(c10[0], c11[0]));
            if (p_min >= s_lo and p_max <= s_hi) {
                s_lo = p_min;
                s_hi = p_max;
            }
        }

        return (BvAbsVal{
            .width = w,
            .known_zero = kz,
            .known_one = k1,
            .umin = u_lo,
            .umax = u_hi,
            .smin = s_lo,
            .smax = s_hi,
        }).normalize();
    }

    pub fn evalUdiv(a: BvAbsVal, b: BvAbsVal) BvAbsVal {
        if (a.empty or b.empty) return bottom(a.width);
        const w = a.width;
        const m = widthMask128(w);
        if (a.isConst()) |ca| {
            if (b.isConst()) |cb| return constant(w, if (cb == 0) m else ca / cb);
        }
        if (b.umin > 0) {
            if (b.isConst()) |cb| {
                if ((cb & (cb - 1)) == 0) {
                    return evalLshr(a, constant(w, @ctz(cb)));
                }
            }
            return fromUnsignedRange(w, a.umin / b.umax, a.umax / b.umin);
        }
        if (b.umax == 0) {
            return constant(w, m);
        }
        return top(w);
    }

    pub fn evalUrem(a: BvAbsVal, b: BvAbsVal) BvAbsVal {
        if (a.empty or b.empty) return bottom(a.width);
        const w = a.width;
        const m = widthMask128(w);
        if (a.isConst()) |ca| {
            if (b.isConst()) |cb| return constant(w, if (cb == 0) ca else ca % cb);
        }
        if (b.umin > 0) {
            const rem_hi = @min(a.umax, b.umax - 1);
            if (b.isConst()) |cb| {
                if ((cb & (cb - 1)) == 0) {
                    var r = evalAnd(a, constant(w, cb - 1));
                    if (a.umin / cb == a.umax / cb) {
                        r = meet(r, fromUnsignedRange(w, a.umin % cb, a.umax % cb));
                    }
                    return r;
                }
                if (a.umin / cb == a.umax / cb) {
                    return fromUnsignedRange(w, a.umin % cb, a.umax % cb);
                }
            }
            // Modular congruence preservation: if `b` is a multiple of `2^k` (`b.known_zero` has `k` trailing 1s),
            // then `(a % b) & (2^k - 1) == a & (2^k - 1)`!
            const b_max = m & ~b.known_zero;
            const tz_b: u8 = if (b_max == 0) 0 else @intCast(@min(@as(u32, w), @as(u32, @ctz(b_max))));
            var r = fromUnsignedRange(w, 0, rem_hi);
            if (tz_b > 0) {
                const low_m = lowMaskBelow(tz_b) & m;
                r.known_zero |= a.known_zero & low_m;
                r.known_one |= a.known_one & low_m;
                r = r.normalize();
            }
            return r;
        }
        if (b.umax == 0) return a;
        return fromUnsignedRange(w, 0, a.umax);
    }

    pub fn evalSdiv(a: BvAbsVal, b: BvAbsVal) BvAbsVal {
        if (a.empty or b.empty) return bottom(a.width);
        const w = a.width;
        const m = widthMask128(w);
        if (a.isConst()) |ca| {
            if (b.isConst()) |cb| return constant(w, sdivConst128(w, ca, cb));
        }
        if (b.smin == 0 and b.smax == 0) {
            if (a.smin >= 0) return constant(w, m);
            if (a.smax < 0) return constant(w, 1);
            return (BvAbsVal{
                .width = w,
                .known_zero = 0,
                .known_one = 1,
                .umin = 1,
                .umax = m,
                .smin = -1,
                .smax = 1,
            }).normalize();
        }
        // Divisor strictly non-zero (`b.smin > 0` or `b.smax < 0`):
        if (b.smin > 0 or b.smax < 0) {
            const min_val = signMin128(w);
            const can_overflow = (a.smin == min_val) and (b.smin <= -1 and b.smax >= -1);
            if (!can_overflow) {
                const q00 = @divTrunc(a.smin, b.smin);
                const q01 = @divTrunc(a.smin, b.smax);
                const q10 = @divTrunc(a.smax, b.smin);
                const q11 = @divTrunc(a.smax, b.smax);
                const q_lo = @min(@min(q00, q01), @min(q10, q11));
                const q_hi = @max(@max(q00, q01), @max(q10, q11));
                var res = fromSignedRange(w, q_lo, q_hi);
                if (a.smin >= 0 and b.smin > 0) {
                    res = meet(res, evalUdiv(a, b));
                }
                return res;
            }
        }
        return top(w);
    }

    pub fn evalSrem(a: BvAbsVal, b: BvAbsVal) BvAbsVal {
        if (a.empty or b.empty) return bottom(a.width);
        const w = a.width;
        const m = widthMask128(w);
        if (a.isConst()) |ca| {
            if (b.isConst()) |cb| return constant(w, sremConst128(w, ca, cb));
        }
        if (b.smin == 0 and b.smax == 0) return a;
        if (b.smin > 0 or b.smax < 0) {
            if (a.smin >= 0 and b.smin > 0) return evalUrem(a, b);
            const abs_b_max = @max(signedAbs128(b.smin), signedAbs128(b.smax));
            const cap_u: u128 = if (abs_b_max > 0) abs_b_max - 1 else 0;
            const cap_i: i128 = @intCast(@min(cap_u, @as(u128, @intCast(signMax128(w)))));
            var s_lo: i128 = -cap_i;
            var s_hi: i128 = cap_i;
            if (a.smin >= 0) {
                s_lo = 0;
                s_hi = @min(a.smax, cap_i);
            } else if (a.smax <= 0) {
                s_hi = 0;
                if (a.smin > signMin128(w)) s_lo = @max(a.smin, -cap_i);
            } else {
                s_hi = @min(a.smax, cap_i);
                if (a.smin > signMin128(w)) s_lo = @max(a.smin, -cap_i);
            }
            var res = fromSignedRange(w, s_lo, s_hi);
            // If `b` is even (`(b.known_zero & 1) == 1`) and `a >=s 0`, low bits match `a`:
            if (a.smin >= 0) {
                const b_max = m & ~b.known_zero;
                const tz_b: u8 = if (b_max == 0) 0 else @intCast(@min(@as(u32, w - 1), @as(u32, @ctz(b_max))));
                if (tz_b > 0) {
                    const low_m = lowMaskBelow(tz_b) & m;
                    res.known_zero |= a.known_zero & low_m;
                    res.known_one |= a.known_one & low_m;
                    res = res.normalize();
                }
            }
            return res;
        }
        return top(w);
    }

    pub fn evalShl(a: BvAbsVal, b: BvAbsVal) BvAbsVal {
        if (a.empty or b.empty) return bottom(a.width);
        const w = a.width;
        const m = widthMask128(w);
        if (b.umin >= w) return constant(w, 0);
        if (b.isConst()) |sh| {
            const s: u7 = @intCast(sh);
            const low_zeros = lowMaskBelow(@intCast(sh)) & m;
            const kz = ((a.known_zero << s) | low_zeros) & m;
            const k1 = (a.known_one << s) & m;
            var u_lo: u128 = 0;
            var u_hi: u128 = m;
            if (a.umax <= (m >> s)) {
                u_lo = (a.umin << s) & m;
                u_hi = (a.umax << s) & m;
            }
            return (BvAbsVal{
                .width = w,
                .known_zero = kz,
                .known_one = k1,
                .umin = u_lo,
                .umax = u_hi,
                .smin = signMin128(w),
                .smax = signMax128(w),
            }).normalize();
        }
        const min_sh: u8 = @intCast(@min(@as(u128, w), b.umin));
        var r = top(w);
        r.known_zero = lowMaskBelow(min_sh) & m;
        return r.normalize();
    }

    pub fn evalLshr(a: BvAbsVal, b: BvAbsVal) BvAbsVal {
        if (a.empty or b.empty) return bottom(a.width);
        const w = a.width;
        const m = widthMask128(w);
        if (b.umin >= w) return constant(w, 0);
        if (b.isConst()) |sh| {
            const s: u7 = @intCast(sh);
            const high_zeros = (~(m >> s)) & m;
            const kz = ((a.known_zero >> s) | high_zeros) & m;
            const k1 = (a.known_one >> s) & m;
            return (BvAbsVal{
                .width = w,
                .known_zero = kz,
                .known_one = k1,
                .umin = a.umin >> s,
                .umax = a.umax >> s,
                .smin = signMin128(w),
                .smax = signMax128(w),
            }).normalize();
        }
        const min_sh: u7 = @intCast(b.umin);
        const max_sh_u = @min(@as(u128, w), b.umax);
        const u_lo: u128 = if (max_sh_u >= w) 0 else (a.umin >> @intCast(max_sh_u));
        const u_hi: u128 = a.umax >> min_sh;
        var r = fromUnsignedRange(w, u_lo, u_hi);
        r.known_zero |= (~(m >> min_sh)) & m;
        return r.normalize();
    }

    pub fn evalAshr(a: BvAbsVal, b: BvAbsVal) BvAbsVal {
        if (a.empty or b.empty) return bottom(a.width);
        const w = a.width;
        const m = widthMask128(w);
        const sbit = signBitMask128(w);
        if (b.isConst()) |sh| {
            if (sh >= w) {
                if ((a.known_zero & sbit) != 0) return constant(w, 0);
                if ((a.known_one & sbit) != 0) return constant(w, m);
                return fromSignedRange(w, -1, 0);
            }
            const s: u7 = @intCast(sh);
            const high_fill = (~(m >> s)) & m;
            var kz = (a.known_zero >> s) & (m >> s);
            var k1 = (a.known_one >> s) & (m >> s);
            if ((a.known_zero & sbit) != 0) kz |= high_fill;
            if ((a.known_one & sbit) != 0) k1 |= high_fill;
            return (BvAbsVal{
                .width = w,
                .known_zero = kz,
                .known_one = k1,
                .umin = 0,
                .umax = m,
                .smin = a.smin >> s,
                .smax = a.smax >> s,
            }).normalize();
        }
        return top(w);
    }

    pub fn evalConcat(hi_part: BvAbsVal, lo_part: BvAbsVal) BvAbsVal {
        const out_w = hi_part.width + lo_part.width;
        if (hi_part.empty or lo_part.empty) return bottom(out_w);
        const sh: u7 = @intCast(lo_part.width);
        const kz = (hi_part.known_zero << sh) | lo_part.known_zero;
        const k1 = (hi_part.known_one << sh) | lo_part.known_one;
        const u_lo = (hi_part.umin << sh) | lo_part.umin;
        const u_hi = (hi_part.umax << sh) | lo_part.umax;
        return (BvAbsVal{
            .width = out_w,
            .known_zero = kz,
            .known_one = k1,
            .umin = u_lo,
            .umax = u_hi,
            .smin = signMin128(out_w),
            .smax = signMax128(out_w),
        }).normalize();
    }

    pub fn evalExtract(a: BvAbsVal, hi: u8, lo: u8) BvAbsVal {
        const out_w: u8 = hi - lo + 1;
        if (a.empty) return bottom(out_w);
        const out_m = widthMask128(out_w);
        const sh: u7 = @intCast(lo);
        const kz = (a.known_zero >> sh) & out_m;
        const k1 = (a.known_one >> sh) & out_m;
        var u_lo: u128 = 0;
        var u_hi: u128 = out_m;
        const above_shift: u8 = hi + 1;
        const same_above = if (above_shift >= a.width)
            true
        else
            (a.umin >> @intCast(above_shift)) == (a.umax >> @intCast(above_shift));
        if (same_above) {
            u_lo = (a.umin >> sh) & out_m;
            u_hi = (a.umax >> sh) & out_m;
        }
        return (BvAbsVal{
            .width = out_w,
            .known_zero = kz,
            .known_one = k1,
            .umin = u_lo,
            .umax = u_hi,
            .smin = signMin128(out_w),
            .smax = signMax128(out_w),
        }).normalize();
    }

    pub fn evalZext(a: BvAbsVal, extra: u8) BvAbsVal {
        const out_w = a.width + extra;
        if (a.empty) return bottom(out_w);
        if (extra == 0) return a;
        const out_m = widthMask128(out_w);
        const in_m = widthMask128(a.width);
        const high_zeros = (~in_m) & out_m;
        return (BvAbsVal{
            .width = out_w,
            .known_zero = a.known_zero | high_zeros,
            .known_one = a.known_one,
            .umin = a.umin,
            .umax = a.umax,
            .smin = @intCast(a.umin),
            .smax = @intCast(a.umax),
        }).normalize();
    }

    pub fn evalSext(a: BvAbsVal, extra: u8) BvAbsVal {
        const out_w = a.width + extra;
        if (a.empty) return bottom(out_w);
        if (extra == 0) return a;
        const out_m = widthMask128(out_w);
        const in_m = widthMask128(a.width);
        const high_bits = (~in_m) & out_m;
        const sbit = signBitMask128(a.width);
        var kz = a.known_zero;
        var k1 = a.known_one;
        if ((a.known_zero & sbit) != 0) kz |= high_bits;
        if ((a.known_one & sbit) != 0) k1 |= high_bits;
        return (BvAbsVal{
            .width = out_w,
            .known_zero = kz,
            .known_one = k1,
            .umin = 0,
            .umax = out_m,
            .smin = a.smin,
            .smax = a.smax,
        }).normalize();
    }
};

/// Exact Niemetz-Preiner-Biere Word-Level Invertibility Conditions (`IC`) & Inverse Solvers (`1..128` bits).
pub const Invertibility = struct {
    pub fn canInvertAdd(width: u8, s: u128, t: u128) bool {
        _ = width;
        _ = s;
        _ = t;
        return true;
    }

    pub fn invertAdd(width: u8, s: u128, t: u128) u128 {
        return (t -% s) & widthMask128(width);
    }

    pub fn invertSubLeft(width: u8, s: u128, t: u128) u128 {
        return (t +% s) & widthMask128(width);
    }

    pub fn invertSubRight(width: u8, s: u128, t: u128) u128 {
        return (s -% t) & widthMask128(width);
    }

    pub fn canInvertMul(width: u8, s_raw: u128, t_raw: u128) bool {
        const m = widthMask128(width);
        const s = s_raw & m;
        const t = t_raw & m;
        const neg_s = (0 -% s) & m;
        return (((neg_s | s) & t) == t);
    }

    pub fn invertMul(width: u8, s_raw: u128, t_raw: u128, free_bits: u128) ?u128 {
        const m = widthMask128(width);
        const s = s_raw & m;
        const t = t_raw & m;
        if (!canInvertMul(width, s, t)) return null;
        if (s == 0) return free_bits & m;
        const k: u7 = @intCast(@ctz(s));
        const s_odd = (s >> k) | 1;
        const inv = modInverseOdd128(s_odd);
        const low_w: u8 = width - @as(u8, k);
        const low_m = widthMask128(low_w);
        const x_low = ((t >> k) *% inv) & low_m;
        const high_part = if (k == 0) 0 else ((free_bits << @intCast(low_w)) & m);
        return (high_part | x_low) & m;
    }

    pub fn canInvertUdivLeft(width: u8, s_raw: u128, t_raw: u128) bool {
        const m = widthMask128(width);
        const s = s_raw & m;
        const t = t_raw & m;
        if (s == 0) return t == m;
        const prod = @mulWithOverflow(s, t);
        return prod[1] == 0 and prod[0] <= m;
    }

    pub fn invertUdivLeft(width: u8, s_raw: u128, t_raw: u128, free_bits: u128) ?u128 {
        const m = widthMask128(width);
        const s = s_raw & m;
        const t = t_raw & m;
        if (!canInvertUdivLeft(width, s, t)) return null;
        if (s == 0) return free_bits & m;
        const base = s * t;
        const max_rem = @min(s - 1, m - base);
        const rem = if (max_rem == std.math.maxInt(u128)) free_bits else (free_bits % (max_rem + 1));
        return (base + rem) & m;
    }

    pub fn canInvertUdivRight(width: u8, s_raw: u128, t_raw: u128) bool {
        return invertUdivRight(width, s_raw, t_raw) != null;
    }

    pub fn invertUdivRight(width: u8, s_raw: u128, t_raw: u128) ?u128 {
        const m = widthMask128(width);
        const s = s_raw & m;
        const t = t_raw & m;
        if (t == m) return 0;
        if (t == 0) return if (s < m) s + 1 else null;
        if (s < t) return null;
        const cand = s / t;
        if (cand > 0 and cand <= m and (s / cand) == t) return cand;
        return null;
    }

    pub fn canInvertUremLeft(width: u8, s_raw: u128, t_raw: u128) bool {
        const m = widthMask128(width);
        const s = s_raw & m;
        const t = t_raw & m;
        return s == 0 or t < s;
    }

    pub fn invertUremLeft(width: u8, s_raw: u128, t_raw: u128, free_bits: u128) ?u128 {
        const m = widthMask128(width);
        const s = s_raw & m;
        const t = t_raw & m;
        if (!canInvertUremLeft(width, s, t)) return null;
        if (s == 0) return t;
        const max_q = (m - t) / s;
        const q = if (max_q == std.math.maxInt(u128)) 0 else (free_bits % (max_q + 1));
        return (q * s + t) & m;
    }

    pub fn canInvertUremRight(width: u8, s_raw: u128, t_raw: u128) bool {
        const m = widthMask128(width);
        const s = s_raw & m;
        const t = t_raw & m;
        return (s == t) or (s > t and (s - t) > t);
    }

    pub fn invertUremRight(width: u8, s_raw: u128, t_raw: u128) ?u128 {
        const m = widthMask128(width);
        const s = s_raw & m;
        const t = t_raw & m;
        if (s == t) return 0;
        if (s > t and (s - t) > t) return (s - t) & m;
        return null;
    }

    pub fn canInvertShlLeft(width: u8, s_raw: u128, t_raw: u128) bool {
        const m = widthMask128(width);
        const s = s_raw & m;
        const t = t_raw & m;
        if (s >= width) return t == 0;
        const sh: u7 = @intCast(s);
        return (((t >> sh) << sh) & m) == t;
    }

    pub fn invertShlLeft(width: u8, s_raw: u128, t_raw: u128, free_bits: u128) ?u128 {
        const m = widthMask128(width);
        const s = s_raw & m;
        const t = t_raw & m;
        if (!canInvertShlLeft(width, s, t)) return null;
        if (s >= width) return free_bits & m;
        const sh: u7 = @intCast(s);
        const low_w: u8 = width - @as(u8, sh);
        const high_free = if (sh == 0) 0 else ((free_bits << @intCast(low_w)) & m);
        return ((t >> sh) | high_free) & m;
    }

    pub fn canInvertLshrLeft(width: u8, s_raw: u128, t_raw: u128) bool {
        const m = widthMask128(width);
        const s = s_raw & m;
        const t = t_raw & m;
        if (s >= width) return t == 0;
        const sh: u7 = @intCast(s);
        return (((t << sh) & m) >> sh) == t;
    }

    pub fn invertLshrLeft(width: u8, s_raw: u128, t_raw: u128, free_bits: u128) ?u128 {
        const m = widthMask128(width);
        const s = s_raw & m;
        const t = t_raw & m;
        if (!canInvertLshrLeft(width, s, t)) return null;
        if (s >= width) return free_bits & m;
        const sh: u7 = @intCast(s);
        const low_free = free_bits & lowMaskBelow(@intCast(sh));
        return (((t << sh) & m) | low_free) & m;
    }

    pub fn canInvertAshrLeft(width: u8, s_raw: u128, t_raw: u128) bool {
        const m = widthMask128(width);
        const s = s_raw & m;
        const t = t_raw & m;
        if (s >= width) return t == 0 or t == m;
        const sh: u7 = @intCast(s);
        const x_cand = (t << sh) & m;
        const back = fromSigned128(sext128(x_cand, width) >> sh, width);
        return back == t;
    }

    pub fn invertAshrLeft(width: u8, s_raw: u128, t_raw: u128, free_bits: u128) ?u128 {
        const m = widthMask128(width);
        const s = s_raw & m;
        const t = t_raw & m;
        if (!canInvertAshrLeft(width, s, t)) return null;
        if (s >= width) {
            const sbit = signBitMask128(width);
            return if (t == 0) ((free_bits & m) & ~sbit) else ((free_bits & m) | sbit);
        }
        const sh: u7 = @intCast(s);
        const low_free = free_bits & lowMaskBelow(@intCast(sh));
        return (((t << sh) & m) | low_free) & m;
    }

    pub fn canInvertAnd(width: u8, s_raw: u128, t_raw: u128) bool {
        const m = widthMask128(width);
        const s = s_raw & m;
        const t = t_raw & m;
        return (t & s) == t;
    }

    pub fn invertAnd(width: u8, s_raw: u128, t_raw: u128, free_bits: u128) ?u128 {
        const m = widthMask128(width);
        const s = s_raw & m;
        const t = t_raw & m;
        if ((t & s) != t) return null;
        return (t | (free_bits & ~s)) & m;
    }

    pub fn canInvertOr(width: u8, s_raw: u128, t_raw: u128) bool {
        const m = widthMask128(width);
        const s = s_raw & m;
        const t = t_raw & m;
        return (t | s) == t;
    }

    pub fn invertOr(width: u8, s_raw: u128, t_raw: u128, free_bits: u128) ?u128 {
        const m = widthMask128(width);
        const s = s_raw & m;
        const t = t_raw & m;
        if ((t | s) != t) return null;
        return ((t & ~s) | (free_bits & s)) & m;
    }

    pub fn invertXor(width: u8, s_raw: u128, t_raw: u128) u128 {
        return (s_raw ^ t_raw) & widthMask128(width);
    }

    pub fn invertSdivLeft(width: u8, s_raw: u128, t_raw: u128, free_bits: u128) ?u128 {
        const m = widthMask128(width);
        const s = s_raw & m;
        const t = t_raw & m;
        if (s == 0) {
            const sbit = signBitMask128(width);
            if (t == m) return (free_bits & m) & ~sbit;
            if (t == 1) return ((free_bits & m) | sbit);
            return null;
        }
        const ss = sext128(s, width);
        const st = sext128(t, width);
        if (ss == -1 and st == signMin128(width)) return fromSigned128(signMin128(width), width);
        const prod = @mulWithOverflow(ss, st);
        if (prod[1] != 0 or prod[0] < signMin128(width) or prod[0] > signMax128(width)) return null;
        const cand = fromSigned128(prod[0], width);
        if (sdivConst128(width, cand, s) == t) return cand;
        return null;
    }

    pub fn invertSremLeft(width: u8, s_raw: u128, t_raw: u128) ?u128 {
        const m = widthMask128(width);
        const s = s_raw & m;
        const t = t_raw & m;
        if (s == 0) return t;
        if (sremConst128(width, t, s) == t) return t;
        return null;
    }
};

pub const PropOp = enum(u8) {
    const_,
    var_,
    not_,
    neg,
    and_,
    or_,
    xor,
    add,
    sub,
    mul,
    udiv,
    urem,
    sdiv,
    srem,
    shl,
    lshr,
    ashr,
    concat,
    extract,
    zext,
    sext,
    ite,
    eq,
    ne,
    ult,
    ule,
    slt,
    sle,
};

pub const PropNode = struct {
    op: PropOp,
    width: u8,
    a: NodeId = 0,
    b: NodeId = 0,
    c: NodeId = 0,
    imm: u128 = 0,
};

pub const BvPropResult = union(enum) {
    sat: []u128,
    unsat,
    unknown,

    pub fn deinit(self: *BvPropResult, allocator: Allocator) void {
        if (self.* == .sat and self.sat.len > 0) {
            allocator.free(self.sat);
        }
    }
};

const FastRng128 = struct {
    s0: u64,
    s1: u64,

    fn init(seed: u64) FastRng128 {
        return .{ .s0 = seed ^ 0x9e3779b97f4a7c15, .s1 = (seed *% 0xbf58476d1ce4e5b9) ^ 0x94d049bb133111eb };
    }

    inline fn next64(self: *FastRng128) u64 {
        self.s0 +%= 0x9e3779b97f4a7c15;
        var z = self.s0;
        z = (z ^ (z >> 30)) *% 0xbf58476d1ce4e5b9;
        z = (z ^ (z >> 27)) *% 0x94d049bb133111eb;
        return z ^ (z >> 31);
    }

    inline fn next128(self: *FastRng128) u128 {
        const hi: u128 = self.next64();
        const lo: u128 = self.next64();
        return (hi << 64) | lo;
    }

    inline fn nextBounded(self: *FastRng128, bound: usize) usize {
        if (bound <= 1) return 0;
        return @intCast(self.next64() % @as(u64, bound));
    }
};

pub const LearnedWordClause = struct {
    pub const Lit = struct {
        node: NodeId,
        forbid_lo: u128,
        forbid_hi: u128,
    };
    lits: []Lit,
};

const DecisionBranch = struct {
    node: NodeId,
    lo: u128,
    hi: u128,
};

/// Bitwuzla/Z3-class Word-Level `QF_BV` Propagation + Conflict-Driven Learning Solver (`1..128` bits).
pub const BvPropSolver = struct {
    pub const Stats = struct {
        propagations: u64 = 0,
        decisions: u64 = 0,
        conflicts: u64 = 0,
        learned_lemmas: u64 = 0,
        backjumps: u64 = 0,
        rewrites_applied: u64 = 0,
        sls_steps: u64 = 0,
    };

    allocator: Allocator,
    enable_rewrites: bool = true,
    enable_backjumping: bool = true,
    enable_modular_congruence: bool = true,
    enable_incremental_scope: bool = true,
    nodes: std.ArrayList(PropNode) = .empty,
    users: std.ArrayList(std.ArrayList(NodeId)) = .empty,
    intern: std.AutoHashMapUnmanaged(u128, NodeId) = .empty,
    var_nodes: std.ArrayList(NodeId) = .empty,
    assertions: std.ArrayList(NodeId) = .empty,
    scope_assertion_marks: std.ArrayList(usize) = .empty,
    scope_lemma_marks: std.ArrayList(usize) = .empty,

    domains: std.ArrayList(BvAbsVal) = .empty,
    residues: std.ArrayList(ModResidue) = .empty,
    trail_nodes: std.ArrayList(NodeId) = .empty,
    trail_prev: std.ArrayList(BvAbsVal) = .empty,
    level_marks: std.ArrayList(usize) = .empty,

    // Zero-rebuild `O(delta)` scoped root undo trails (`push` / `pop`):
    scope_dom_marks: std.ArrayList(usize) = .empty,
    scope_dom_nodes: std.ArrayList(NodeId) = .empty,
    scope_dom_prev: std.ArrayList(BvAbsVal) = .empty,
    scope_res_marks: std.ArrayList(usize) = .empty,
    scope_res_nodes: std.ArrayList(NodeId) = .empty,
    scope_res_prev: std.ArrayList(ModResidue) = .empty,
    scope_prop_marks: std.ArrayList(usize) = .empty,
    scope_unsat_marks: std.ArrayList(bool) = .empty,
    scope_live_marks: std.ArrayList(usize) = .empty,
    scope_live_nodes: std.ArrayList(NodeId) = .empty,
    node_live: std.ArrayList(bool) = .empty,
    propagated_assertions: usize = 0,
    propagated_lemmas: usize = 0,
    propagated_nodes: usize = 0,
    root_unsat: bool = false,
    dirty_root_domains: bool = false,

    dirty_queue: std.ArrayList(NodeId) = .empty,
    dirty_in_queue: std.ArrayList(bool) = .empty,
    track_dirty_worklist: bool = false,

    learned_lemmas: std.ArrayList(LearnedWordClause) = .empty,
    stats: Stats = .{},

    pub fn init(allocator: Allocator) BvPropSolver {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *BvPropSolver) void {
        self.nodes.deinit(self.allocator);
        for (self.users.items) |*ul| ul.deinit(self.allocator);
        self.users.deinit(self.allocator);
        self.intern.deinit(self.allocator);
        self.var_nodes.deinit(self.allocator);
        self.assertions.deinit(self.allocator);
        self.scope_assertion_marks.deinit(self.allocator);
        self.scope_lemma_marks.deinit(self.allocator);
        self.domains.deinit(self.allocator);
        self.residues.deinit(self.allocator);
        self.trail_nodes.deinit(self.allocator);
        self.trail_prev.deinit(self.allocator);
        self.level_marks.deinit(self.allocator);
        self.scope_dom_marks.deinit(self.allocator);
        self.scope_dom_nodes.deinit(self.allocator);
        self.scope_dom_prev.deinit(self.allocator);
        self.scope_res_marks.deinit(self.allocator);
        self.scope_res_nodes.deinit(self.allocator);
        self.scope_res_prev.deinit(self.allocator);
        self.scope_prop_marks.deinit(self.allocator);
        self.scope_unsat_marks.deinit(self.allocator);
        self.scope_live_marks.deinit(self.allocator);
        self.scope_live_nodes.deinit(self.allocator);
        self.node_live.deinit(self.allocator);
        self.dirty_queue.deinit(self.allocator);
        self.dirty_in_queue.deinit(self.allocator);
        for (self.learned_lemmas.items) |lm| self.allocator.free(lm.lits);
        self.learned_lemmas.deinit(self.allocator);
    }

    pub fn scopeDepth(self: *const BvPropSolver) usize {
        return self.scope_assertion_marks.items.len;
    }

    pub fn getModResidue(self: *const BvPropSolver, id: NodeId) ModResidue {
        return self.residues.items[id];
    }

    pub fn push(self: *BvPropSolver) Allocator.Error!void {
        self.backtrackToLevel(0);
        if (self.enable_incremental_scope and !self.root_unsat and
            (self.propagated_assertions < self.assertions.items.len or self.dirty_root_domains))
        {
            if (!(try self.propagateFixpoint(24))) {
                self.root_unsat = true;
            }
        }
        try self.scope_assertion_marks.append(self.allocator, self.assertions.items.len);
        errdefer _ = self.scope_assertion_marks.pop();
        try self.scope_lemma_marks.append(self.allocator, self.learned_lemmas.items.len);
        errdefer _ = self.scope_lemma_marks.pop();
        try self.scope_dom_marks.append(self.allocator, self.scope_dom_nodes.items.len);
        errdefer _ = self.scope_dom_marks.pop();
        try self.scope_res_marks.append(self.allocator, self.scope_res_nodes.items.len);
        errdefer _ = self.scope_res_marks.pop();
        try self.scope_prop_marks.append(self.allocator, self.propagated_assertions);
        errdefer _ = self.scope_prop_marks.pop();
        try self.scope_unsat_marks.append(self.allocator, self.root_unsat);
        errdefer _ = self.scope_unsat_marks.pop();
        try self.scope_live_marks.append(self.allocator, self.scope_live_nodes.items.len);
    }

    pub fn pop(self: *BvPropSolver) void {
        self.backtrackToLevel(0);
        const amark = self.scope_assertion_marks.pop() orelse return;
        const lmark = self.scope_lemma_marks.pop().?;
        const dmark = self.scope_dom_marks.pop().?;
        const rmark = self.scope_res_marks.pop().?;
        const pmark = self.scope_prop_marks.pop().?;
        const umark = self.scope_unsat_marks.pop().?;
        const lvmark = self.scope_live_marks.pop().?;

        self.assertions.shrinkRetainingCapacity(amark);
        for (self.learned_lemmas.items[lmark..]) |lm| self.allocator.free(lm.lits);
        self.learned_lemmas.shrinkRetainingCapacity(lmark);

        if (self.enable_incremental_scope) {
            while (self.scope_dom_nodes.items.len > dmark) {
                const nid = self.scope_dom_nodes.pop().?;
                const prev = self.scope_dom_prev.pop().?;
                self.domains.items[nid] = prev;
            }
            while (self.scope_res_nodes.items.len > rmark) {
                const nid = self.scope_res_nodes.pop().?;
                const prev = self.scope_res_prev.pop().?;
                self.residues.items[nid] = prev;
            }
            while (self.scope_live_nodes.items.len > lvmark) {
                const nid = self.scope_live_nodes.pop().?;
                if (nid < self.node_live.items.len) self.node_live.items[nid] = false;
            }
            self.propagated_assertions = pmark;
            self.propagated_lemmas = self.learned_lemmas.items.len;
            self.root_unsat = umark;
            self.dirty_root_domains = false;
        } else {
            self.scope_dom_nodes.shrinkRetainingCapacity(dmark);
            self.scope_dom_prev.shrinkRetainingCapacity(dmark);
            self.scope_res_nodes.shrinkRetainingCapacity(rmark);
            self.scope_res_prev.shrinkRetainingCapacity(rmark);
            self.scope_live_nodes.shrinkRetainingCapacity(lvmark);
            self.resetRootDomains();
        }
    }

    pub fn resetRootDomains(self: *BvPropSolver) void {
        self.backtrackToLevel(0);
        self.scope_dom_nodes.clearRetainingCapacity();
        self.scope_dom_prev.clearRetainingCapacity();
        self.scope_res_nodes.clearRetainingCapacity();
        self.scope_res_prev.clearRetainingCapacity();
        self.scope_live_nodes.clearRetainingCapacity();
        self.node_live.clearRetainingCapacity();
        self.propagated_assertions = 0;
        self.propagated_lemmas = 0;
        self.propagated_nodes = 0;
        self.root_unsat = false;
        self.dirty_root_domains = false;
        for (self.nodes.items, 0..) |nd, nidx| {
            self.domains.items[nidx] = if (nd.op == .const_)
                BvAbsVal.constant(nd.width, nd.imm)
            else
                BvAbsVal.top(nd.width);
            self.residues.items[nidx] = if (nd.op == .const_)
                ModResidue.constant(nd.width, nd.imm)
            else
                ModResidue.top(nd.width);
        }
    }

    fn validateWidth(width: u8) BvPropError!void {
        if (width == 0 or width > 128) return error.InvalidWidth;
    }

    pub fn widthOf(self: *const BvPropSolver, id: NodeId) u8 {
        return self.nodes.items[id].width;
    }

    pub fn getAbsVal(self: *const BvPropSolver, id: NodeId) BvAbsVal {
        return self.domains.items[id];
    }

    inline fn constValOf(self: *const BvPropSolver, id: NodeId) ?u128 {
        const nd = self.nodes.items[id];
        return if (nd.op == .const_) (nd.imm & widthMask128(nd.width)) else null;
    }

    inline fn pow2Shift128(v: u128) ?u8 {
        if (v == 0 or (v & (v - 1)) != 0) return null;
        return @intCast(@ctz(v));
    }

    /// Conservative structural known-zero bitmask (`1` where bit is structurally guaranteed `0`).
    fn structuralZeroMask(self: *const BvPropSolver, id: NodeId, depth: u8) u128 {
        const nd = self.nodes.items[id];
        const m = widthMask128(nd.width);
        if (depth >= 4) return 0;
        return switch (nd.op) {
            .const_ => (~nd.imm) & m,
            .zext => (~widthMask128(self.widthOf(nd.a))) & m,
            .and_ => (self.structuralZeroMask(nd.a, depth + 1) | self.structuralZeroMask(nd.b, depth + 1)) & m,
            .or_, .xor => (self.structuralZeroMask(nd.a, depth + 1) & self.structuralZeroMask(nd.b, depth + 1)) & m,
            .shl => if (self.constValOf(nd.b)) |sh|
                if (sh >= nd.width) m else ((self.structuralZeroMask(nd.a, depth + 1) << @intCast(sh)) | lowMaskBelow(@intCast(sh))) & m
            else
                0,
            .lshr => if (self.constValOf(nd.b)) |sh|
                if (sh >= nd.width) m else ((self.structuralZeroMask(nd.a, depth + 1) >> @intCast(sh)) | (~(m >> @intCast(sh)))) & m
            else
                0,
            .concat => blk: {
                const wl = self.widthOf(nd.b);
                break :blk ((self.structuralZeroMask(nd.a, depth + 1) << @intCast(wl)) | self.structuralZeroMask(nd.b, depth + 1)) & m;
            },
            else => 0,
        };
    }

    fn isComplementNode(self: *const BvPropSolver, x: NodeId, y: NodeId) bool {
        const nx = self.nodes.items[x];
        const ny = self.nodes.items[y];
        return (nx.op == .not_ and nx.a == y) or (ny.op == .not_ and ny.a == x);
    }

    fn isCheapSliceable(self: *const BvPropSolver, id: NodeId) bool {
        return switch (self.nodes.items[id].op) {
            .const_, .concat, .zext, .extract => true,
            .shl, .lshr => |op| blk: {
                _ = op;
                break :blk self.constValOf(self.nodes.items[id].b) != null;
            },
            else => false,
        };
    }

    fn mkNode(self: *BvPropSolver, node: PropNode) Allocator.Error!NodeId {
        if (node.op != .var_) {
            var h: u128 = (@as(u128, @intFromEnum(node.op)) << 120) |
                (@as(u128, node.width) << 112) |
                (@as(u128, node.a) << 80) |
                (@as(u128, node.b) << 48) |
                (@as(u128, node.c) << 16);
            h ^= node.imm *% 0x9e3779b97f4a7c15_f39cc0605cedc835;
            if (self.intern.get(h)) |existing| {
                const e = self.nodes.items[existing];
                if (e.op == node.op and e.width == node.width and e.a == node.a and e.b == node.b and e.c == node.c and e.imm == node.imm) {
                    return existing;
                }
            }
            const id: NodeId = @intCast(self.nodes.items.len);
            const init_abs = if (node.op == .const_)
                BvAbsVal.constant(node.width, node.imm)
            else
                BvAbsVal.top(node.width);
            const init_res = if (node.op == .const_)
                ModResidue.constant(node.width, node.imm)
            else
                ModResidue.top(node.width);
            try self.nodes.append(self.allocator, node);
            errdefer _ = self.nodes.pop();
            try self.users.append(self.allocator, .empty);
            errdefer _ = self.users.pop();
            try self.domains.append(self.allocator, init_abs);
            errdefer _ = self.domains.pop();
            try self.residues.append(self.allocator, init_res);
            errdefer _ = self.residues.pop();
            try self.registerNodeUsers(id, node);
            errdefer self.unregisterNodeUsers(id, node);
            try self.intern.put(self.allocator, h, id);
            return id;
        }
        const id: NodeId = @intCast(self.nodes.items.len);
        try self.nodes.append(self.allocator, node);
        errdefer _ = self.nodes.pop();
        try self.users.append(self.allocator, .empty);
        errdefer _ = self.users.pop();
        try self.domains.append(self.allocator, BvAbsVal.top(node.width));
        errdefer _ = self.domains.pop();
        try self.residues.append(self.allocator, ModResidue.top(node.width));
        return id;
    }

    fn registerNodeUsers(self: *BvPropSolver, id: NodeId, node: PropNode) Allocator.Error!void {
        switch (node.op) {
            .const_, .var_ => {},
            .not_, .neg, .extract, .zext, .sext => {
                try self.users.items[node.a].append(self.allocator, id);
            },
            .ite => {
                try self.users.items[node.a].append(self.allocator, id);
                errdefer _ = self.users.items[node.a].pop();
                if (node.b != node.a) {
                    try self.users.items[node.b].append(self.allocator, id);
                }
                errdefer if (node.b != node.a) {
                    _ = self.users.items[node.b].pop();
                };
                if (node.c != node.a and node.c != node.b) {
                    try self.users.items[node.c].append(self.allocator, id);
                }
            },
            else => {
                try self.users.items[node.a].append(self.allocator, id);
                errdefer _ = self.users.items[node.a].pop();
                if (node.b != node.a) {
                    try self.users.items[node.b].append(self.allocator, id);
                }
            },
        }
    }

    fn unregisterNodeUsers(self: *BvPropSolver, id: NodeId, node: PropNode) void {
        _ = id;
        switch (node.op) {
            .const_, .var_ => {},
            .not_, .neg, .extract, .zext, .sext => {
                _ = self.users.items[node.a].pop();
            },
            .ite => {
                if (node.c != node.a and node.c != node.b) _ = self.users.items[node.c].pop();
                if (node.b != node.a) _ = self.users.items[node.b].pop();
                _ = self.users.items[node.a].pop();
            },
            else => {
                if (node.b != node.a) _ = self.users.items[node.b].pop();
                _ = self.users.items[node.a].pop();
            },
        }
    }

    pub fn bvConst(self: *BvPropSolver, val: u128, width: u8) BvPropError!NodeId {
        try validateWidth(width);
        return self.mkNode(.{ .op = .const_, .width = width, .imm = val & widthMask128(width) });
    }

    pub fn bvVar(self: *BvPropSolver, width: u8) BvPropError!NodeId {
        try validateWidth(width);
        const v_ord: u32 = @intCast(self.var_nodes.items.len);
        const id = try self.mkNode(.{ .op = .var_, .width = width, .imm = v_ord });
        errdefer {
            _ = self.nodes.pop();
            _ = self.users.pop();
            _ = self.domains.pop();
            _ = self.residues.pop();
        }
        try self.var_nodes.append(self.allocator, id);
        return id;
    }

    pub fn bvNot(self: *BvPropSolver, a: NodeId) BvPropError!NodeId {
        const na = self.nodes.items[a];
        if (na.op == .const_) return self.bvConst(~na.imm, na.width);
        if (na.op == .not_) return na.a;
        if (self.enable_rewrites and na.width == 1) {
            switch (na.op) {
                .eq => {
                    self.stats.rewrites_applied += 1;
                    return self.bvNe(na.a, na.b);
                },
                .ne => {
                    self.stats.rewrites_applied += 1;
                    return self.bvEq(na.a, na.b);
                },
                .ult => {
                    self.stats.rewrites_applied += 1;
                    return self.bvUle(na.b, na.a);
                },
                .ule => {
                    self.stats.rewrites_applied += 1;
                    return self.bvUlt(na.b, na.a);
                },
                .slt => {
                    self.stats.rewrites_applied += 1;
                    return self.bvSle(na.b, na.a);
                },
                .sle => {
                    self.stats.rewrites_applied += 1;
                    return self.bvSlt(na.b, na.a);
                },
                else => {},
            }
        }
        return self.mkNode(.{ .op = .not_, .width = na.width, .a = a });
    }

    pub fn bvNeg(self: *BvPropSolver, a: NodeId) BvPropError!NodeId {
        const na = self.nodes.items[a];
        if (na.op == .const_) return self.bvConst(0 -% na.imm, na.width);
        if (na.op == .neg) return na.a;
        if (self.enable_rewrites and na.op == .sub) {
            self.stats.rewrites_applied += 1;
            return self.bvSub(na.b, na.a);
        }
        return self.mkNode(.{ .op = .neg, .width = na.width, .a = a });
    }

    fn checkSameWidth(self: *const BvPropSolver, a: NodeId, b: NodeId) BvPropError!u8 {
        const wa = self.widthOf(a);
        if (wa != self.widthOf(b)) return error.WidthMismatch;
        return wa;
    }

    pub fn bvAnd(self: *BvPropSolver, a_in: NodeId, b_in: NodeId) BvPropError!NodeId {
        const w = try self.checkSameWidth(a_in, b_in);
        if (a_in == b_in) return a_in;
        if (!self.enable_rewrites) {
            return self.mkNode(.{ .op = .and_, .width = w, .a = @min(a_in, b_in), .b = @max(a_in, b_in) });
        }

        const m = widthMask128(w);
        var a = a_in;
        var b = b_in;
        if (self.constValOf(a) != null and self.constValOf(b) == null) std.mem.swap(NodeId, &a, &b);

        if (self.constValOf(b)) |cb| {
            if (self.constValOf(a)) |ca| {
                self.stats.rewrites_applied += 1;
                return self.bvConst(ca & cb, w);
            }
            if (cb == 0) {
                self.stats.rewrites_applied += 1;
                return self.bvConst(0, w);
            }
            if (cb == m) {
                self.stats.rewrites_applied += 1;
                return a;
            }
            const kz_a = self.structuralZeroMask(a, 0);
            if ((kz_a & cb) == cb) {
                self.stats.rewrites_applied += 1;
                return self.bvConst(0, w);
            }
            if ((kz_a | cb) == m) {
                self.stats.rewrites_applied += 1;
                return a;
            }
            const na = self.nodes.items[a];
            if (na.op == .and_) {
                if (self.constValOf(na.b)) |c1| {
                    self.stats.rewrites_applied += 1;
                    return self.bvAnd(na.a, try self.bvConst(c1 & cb, w));
                }
                if (self.constValOf(na.a)) |c1| {
                    self.stats.rewrites_applied += 1;
                    return self.bvAnd(na.b, try self.bvConst(c1 & cb, w));
                }
            }
        }

        if (self.isComplementNode(a, b)) {
            self.stats.rewrites_applied += 1;
            return self.bvConst(0, w);
        }

        const na = self.nodes.items[a];
        const nb = self.nodes.items[b];
        if (na.op == .and_ and (na.a == b or na.b == b)) {
            self.stats.rewrites_applied += 1;
            return a;
        }
        if (nb.op == .and_ and (nb.a == a or nb.b == a)) {
            self.stats.rewrites_applied += 1;
            return b;
        }
        if (na.op == .or_ and (na.a == b or na.b == b)) {
            self.stats.rewrites_applied += 1;
            return b;
        }
        if (nb.op == .or_ and (nb.a == a or nb.b == a)) {
            self.stats.rewrites_applied += 1;
            return a;
        }
        // Dual Shannon absorption: `(x | y) & (x | ~y) -> x`:
        if (na.op == .or_ and nb.op == .or_) {
            if (na.a == nb.a and self.isComplementNode(na.b, nb.b)) {
                self.stats.rewrites_applied += 1;
                return na.a;
            }
            if (na.a == nb.b and self.isComplementNode(na.b, nb.a)) {
                self.stats.rewrites_applied += 1;
                return na.a;
            }
            if (na.b == nb.a and self.isComplementNode(na.a, nb.b)) {
                self.stats.rewrites_applied += 1;
                return na.b;
            }
            if (na.b == nb.b and self.isComplementNode(na.a, nb.a)) {
                self.stats.rewrites_applied += 1;
                return na.b;
            }
        }
        return self.mkNode(.{ .op = .and_, .width = w, .a = @min(a, b), .b = @max(a, b) });
    }

    pub fn bvOr(self: *BvPropSolver, a_in: NodeId, b_in: NodeId) BvPropError!NodeId {
        const w = try self.checkSameWidth(a_in, b_in);
        if (a_in == b_in) return a_in;
        if (!self.enable_rewrites) {
            return self.mkNode(.{ .op = .or_, .width = w, .a = @min(a_in, b_in), .b = @max(a_in, b_in) });
        }

        const m = widthMask128(w);
        var a = a_in;
        var b = b_in;
        if (self.constValOf(a) != null and self.constValOf(b) == null) std.mem.swap(NodeId, &a, &b);

        if (self.constValOf(b)) |cb| {
            if (self.constValOf(a)) |ca| {
                self.stats.rewrites_applied += 1;
                return self.bvConst(ca | cb, w);
            }
            if (cb == 0) {
                self.stats.rewrites_applied += 1;
                return a;
            }
            if (cb == m) {
                self.stats.rewrites_applied += 1;
                return self.bvConst(m, w);
            }
            const na = self.nodes.items[a];
            if (na.op == .or_) {
                if (self.constValOf(na.b)) |c1| {
                    self.stats.rewrites_applied += 1;
                    return self.bvOr(na.a, try self.bvConst(c1 | cb, w));
                }
                if (self.constValOf(na.a)) |c1| {
                    self.stats.rewrites_applied += 1;
                    return self.bvOr(na.b, try self.bvConst(c1 | cb, w));
                }
            }
        }

        if (self.isComplementNode(a, b)) {
            self.stats.rewrites_applied += 1;
            return self.bvConst(m, w);
        }

        const na = self.nodes.items[a];
        const nb = self.nodes.items[b];
        if (na.op == .or_ and (na.a == b or na.b == b)) {
            self.stats.rewrites_applied += 1;
            return a;
        }
        if (nb.op == .or_ and (nb.a == a or nb.b == a)) {
            self.stats.rewrites_applied += 1;
            return b;
        }
        if (na.op == .and_ and (na.a == b or na.b == b)) {
            self.stats.rewrites_applied += 1;
            return b;
        }
        if (nb.op == .and_ and (nb.a == a or nb.b == a)) {
            self.stats.rewrites_applied += 1;
            return a;
        }
        // Shannon complement factoring: `(x & y) | (x & ~y) -> x`:
        if (na.op == .and_ and nb.op == .and_) {
            if (na.a == nb.a and self.isComplementNode(na.b, nb.b)) {
                self.stats.rewrites_applied += 1;
                return na.a;
            }
            if (na.a == nb.b and self.isComplementNode(na.b, nb.a)) {
                self.stats.rewrites_applied += 1;
                return na.a;
            }
            if (na.b == nb.a and self.isComplementNode(na.a, nb.b)) {
                self.stats.rewrites_applied += 1;
                return na.b;
            }
            if (na.b == nb.b and self.isComplementNode(na.a, nb.a)) {
                self.stats.rewrites_applied += 1;
                return na.b;
            }
        }
        return self.mkNode(.{ .op = .or_, .width = w, .a = @min(a, b), .b = @max(a, b) });
    }

    pub fn bvXor(self: *BvPropSolver, a_in: NodeId, b_in: NodeId) BvPropError!NodeId {
        const w = try self.checkSameWidth(a_in, b_in);
        if (a_in == b_in) return self.bvConst(0, w);
        if (!self.enable_rewrites) {
            return self.mkNode(.{ .op = .xor, .width = w, .a = @min(a_in, b_in), .b = @max(a_in, b_in) });
        }

        const m = widthMask128(w);
        var a = a_in;
        var b = b_in;
        if (self.constValOf(a) != null and self.constValOf(b) == null) std.mem.swap(NodeId, &a, &b);

        if (self.constValOf(b)) |cb| {
            if (self.constValOf(a)) |ca| {
                self.stats.rewrites_applied += 1;
                return self.bvConst(ca ^ cb, w);
            }
            if (cb == 0) {
                self.stats.rewrites_applied += 1;
                return a;
            }
            if (cb == m) {
                self.stats.rewrites_applied += 1;
                return self.bvNot(a);
            }
            const na = self.nodes.items[a];
            if (na.op == .xor) {
                if (self.constValOf(na.b)) |c1| {
                    self.stats.rewrites_applied += 1;
                    return self.bvXor(na.a, try self.bvConst(c1 ^ cb, w));
                }
                if (self.constValOf(na.a)) |c1| {
                    self.stats.rewrites_applied += 1;
                    return self.bvXor(na.b, try self.bvConst(c1 ^ cb, w));
                }
            }
        }
        if (self.isComplementNode(a, b)) {
            self.stats.rewrites_applied += 1;
            return self.bvConst(m, w);
        }
        const na = self.nodes.items[a];
        const nb = self.nodes.items[b];
        if (na.op == .xor) {
            if (na.a == b) {
                self.stats.rewrites_applied += 1;
                return na.b;
            }
            if (na.b == b) {
                self.stats.rewrites_applied += 1;
                return na.a;
            }
            if (nb.op == .xor) {
                if (na.a == nb.a) {
                    self.stats.rewrites_applied += 1;
                    return self.bvXor(na.b, nb.b);
                }
                if (na.a == nb.b) {
                    self.stats.rewrites_applied += 1;
                    return self.bvXor(na.b, nb.a);
                }
                if (na.b == nb.a) {
                    self.stats.rewrites_applied += 1;
                    return self.bvXor(na.a, nb.b);
                }
                if (na.b == nb.b) {
                    self.stats.rewrites_applied += 1;
                    return self.bvXor(na.a, nb.a);
                }
            }
        }
        if (nb.op == .xor) {
            if (nb.a == a) {
                self.stats.rewrites_applied += 1;
                return nb.b;
            }
            if (nb.b == a) {
                self.stats.rewrites_applied += 1;
                return nb.a;
            }
        }
        return self.mkNode(.{ .op = .xor, .width = w, .a = @min(a, b), .b = @max(a, b) });
    }

    pub fn bvAdd(self: *BvPropSolver, a_in: NodeId, b_in: NodeId) BvPropError!NodeId {
        const w = try self.checkSameWidth(a_in, b_in);
        if (!self.enable_rewrites) {
            return self.mkNode(.{ .op = .add, .width = w, .a = @min(a_in, b_in), .b = @max(a_in, b_in) });
        }

        const m = widthMask128(w);
        var a = a_in;
        var b = b_in;
        if (self.constValOf(a) != null and self.constValOf(b) == null) std.mem.swap(NodeId, &a, &b);

        if (self.constValOf(b)) |cb| {
            if (self.constValOf(a)) |ca| {
                self.stats.rewrites_applied += 1;
                return self.bvConst((ca +% cb) & m, w);
            }
            if (cb == 0) {
                self.stats.rewrites_applied += 1;
                return a;
            }
            const na = self.nodes.items[a];
            if (na.op == .add) {
                if (self.constValOf(na.b)) |c1| {
                    self.stats.rewrites_applied += 1;
                    return self.bvAdd(na.a, try self.bvConst((c1 +% cb) & m, w));
                }
                if (self.constValOf(na.a)) |c1| {
                    self.stats.rewrites_applied += 1;
                    return self.bvAdd(na.b, try self.bvConst((c1 +% cb) & m, w));
                }
            } else if (na.op == .sub) {
                if (self.constValOf(na.b)) |c1| {
                    self.stats.rewrites_applied += 1;
                    return self.bvAdd(na.a, try self.bvConst((cb -% c1) & m, w));
                }
                if (self.constValOf(na.a)) |c1| {
                    self.stats.rewrites_applied += 1;
                    return self.bvSub(try self.bvConst((c1 +% cb) & m, w), na.b);
                }
            }
        }

        if (a == b) {
            self.stats.rewrites_applied += 1;
            return self.bvShl(a, try self.bvConst(1, w));
        }

        const na = self.nodes.items[a];
        const nb = self.nodes.items[b];
        if (na.op == .sub and na.b == b) {
            self.stats.rewrites_applied += 1;
            return na.a;
        }
        if (nb.op == .sub and nb.b == a) {
            self.stats.rewrites_applied += 1;
            return nb.a;
        }
        if (na.op == .neg) {
            self.stats.rewrites_applied += 1;
            return self.bvSub(b, na.a);
        }
        if (nb.op == .neg) {
            self.stats.rewrites_applied += 1;
            return self.bvSub(a, nb.a);
        }
        if (self.enable_modular_congruence) {
            if (try self.trySimplifyLinearPair(a, b, false)) |simp| return simp;
        }
        return self.mkNode(.{ .op = .add, .width = w, .a = @min(a, b), .b = @max(a, b) });
    }

    fn isCompoundArithOrMaskNode(op: PropOp) bool {
        return switch (op) {
            .add, .sub, .neg, .not_, .shl, .mul, .and_, .or_, .xor => true,
            else => false,
        };
    }

    fn trySimplifyLinearPair(self: *BvPropSolver, a: NodeId, b: NodeId, is_sub: bool) BvPropError!?NodeId {
        const na = self.nodes.items[a];
        const nb = self.nodes.items[b];
        if (!isCompoundArithOrMaskNode(na.op) and !isCompoundArithOrMaskNode(nb.op)) return null;

        const pa = word_bv_opt.AffinePoly16.extract(self, a) orelse return null;
        const pb = word_bv_opt.AffinePoly16.extract(self, b) orelse return null;
        const w = pa.width;
        const m = widthMask128(w);

        var comb = pa;
        if (is_sub) {
            comb.addConst((0 -% pb.const_term) & m);
            for (pb.terms[0..pb.len]) |t| comb.addTerm(t.node, (0 -% t.coeff) & m);
        } else {
            comb.addConst(pb.const_term);
            for (pb.terms[0..pb.len]) |t| comb.addTerm(t.node, t.coeff);
        }
        if (comb.overflowed_cap) return null;

        // Re-run complementary mask & bitwise-linear fusion on the combined sum!
        const orig_terms = pa.len + pb.len;
        if (comb.len == 0) {
            self.stats.rewrites_applied += 1;
            return try self.bvConst(comb.const_term, w);
        }
        // Check complementary masks `(x & m1) + (x & ~m1)` across `pa` and `pb` by building a temp node view:
        if (comb.len == 2 and comb.terms[0].coeff == comb.terms[1].coeff) {
            const t0 = comb.terms[0];
            const t1 = comb.terms[1];
            const n0 = self.nodes.items[t0.node];
            const n1 = self.nodes.items[t1.node];
            if (n0.op == .and_ and n1.op == .and_) {
                const m0_opt: ?struct { base: NodeId, mask: u128 } = if (self.constValOf(n0.b)) |cm| .{ .base = n0.a, .mask = cm } else if (self.constValOf(n0.a)) |cm| .{ .base = n0.b, .mask = cm } else null;
                const m1_opt: ?struct { base: NodeId, mask: u128 } = if (self.constValOf(n1.b)) |cm| .{ .base = n1.a, .mask = cm } else if (self.constValOf(n1.a)) |cm| .{ .base = n1.b, .mask = cm } else null;
                if (m0_opt != null and m1_opt != null and m0_opt.?.base == m1_opt.?.base and (m0_opt.?.mask & m1_opt.?.mask) == 0) {
                    const union_m = (m0_opt.?.mask | m1_opt.?.mask) & m;
                    const fused_base = if (union_m == m) m0_opt.?.base else try self.bvAnd(m0_opt.?.base, try self.bvConst(union_m, w));
                    self.stats.rewrites_applied += 1;
                    const scaled = try self.scaleLinearAtom(fused_base, t0.coeff, w);
                    return if (comb.const_term == 0) scaled else try self.mkNode(.{ .op = .add, .width = w, .a = @min(scaled, try self.bvConst(comb.const_term, w)), .b = @max(scaled, try self.bvConst(comb.const_term, w)) });
                }
            }
            const same_xy = (n0.a == n1.a and n0.b == n1.b) or (n0.a == n1.b and n0.b == n1.a);
            if (same_xy and ((n0.op == .and_ and n1.op == .or_) or (n0.op == .or_ and n1.op == .and_)) and t0.coeff == 1 and comb.const_term == 0) {
                self.stats.rewrites_applied += 1;
                return try self.bvAdd(n0.a, n0.b);
            }
        }
        if (comb.len == 2 and comb.const_term == 0) {
            const t0 = comb.terms[0];
            const t1 = comb.terms[1];
            const n0 = self.nodes.items[t0.node];
            const n1 = self.nodes.items[t1.node];
            const same_xy = (n0.a == n1.a and n0.b == n1.b) or (n0.a == n1.b and n0.b == n1.a);
            if (same_xy) {
                if (n0.op == .and_ and n1.op == .xor and t0.coeff == 2 and t1.coeff == 1) {
                    self.stats.rewrites_applied += 1;
                    return try self.bvAdd(n0.a, n0.b);
                }
                if (n1.op == .and_ and n0.op == .xor and t1.coeff == 2 and t0.coeff == 1) {
                    self.stats.rewrites_applied += 1;
                    return try self.bvAdd(n0.a, n0.b);
                }
            }
        }

        if (comb.len == 1 and (orig_terms >= 2 or (comb.const_term == 0 and (na.op == .add or na.op == .sub or nb.op == .add or nb.op == .sub)))) {
            const t = comb.terms[0];
            self.stats.rewrites_applied += 1;
            const scaled = try self.scaleLinearAtom(t.node, t.coeff, w);
            if (comb.const_term == 0) return scaled;
            const cn = try self.bvConst(comb.const_term, w);
            return try self.mkNode(.{ .op = .add, .width = w, .a = @min(scaled, cn), .b = @max(scaled, cn) });
        }
        return null;
    }

    fn scaleLinearAtom(self: *BvPropSolver, node: NodeId, coeff_in: u128, w: u8) BvPropError!NodeId {
        const m = widthMask128(w);
        const c = coeff_in & m;
        if (c == 0) return self.bvConst(0, w);
        if (c == 1) return node;
        if (c == m) return self.bvNeg(node);
        if (pow2Shift128(c)) |sh| return self.bvShl(node, try self.bvConst(sh, w));
        const cn = try self.bvConst(c, w);
        return self.mkNode(.{ .op = .mul, .width = w, .a = @min(node, cn), .b = @max(node, cn) });
    }

    pub fn bvSub(self: *BvPropSolver, a: NodeId, b: NodeId) BvPropError!NodeId {
        const w = try self.checkSameWidth(a, b);
        if (a == b) return self.bvConst(0, w);
        if (!self.enable_rewrites) {
            return self.mkNode(.{ .op = .sub, .width = w, .a = a, .b = b });
        }

        const m = widthMask128(w);
        if (self.constValOf(a)) |ca| {
            if (self.constValOf(b)) |cb| {
                self.stats.rewrites_applied += 1;
                return self.bvConst((ca -% cb) & m, w);
            }
            if (ca == 0) {
                self.stats.rewrites_applied += 1;
                return self.bvNeg(b);
            }
        }
        if (self.constValOf(b)) |cb| {
            if (cb == 0) {
                self.stats.rewrites_applied += 1;
                return a;
            }
            const na = self.nodes.items[a];
            if (na.op == .add) {
                if (self.constValOf(na.b)) |c1| {
                    self.stats.rewrites_applied += 1;
                    return self.bvAdd(na.a, try self.bvConst((c1 -% cb) & m, w));
                }
                if (self.constValOf(na.a)) |c1| {
                    self.stats.rewrites_applied += 1;
                    return self.bvAdd(na.b, try self.bvConst((c1 -% cb) & m, w));
                }
            } else if (na.op == .sub) {
                if (self.constValOf(na.b)) |c1| {
                    self.stats.rewrites_applied += 1;
                    return self.bvSub(na.a, try self.bvConst((c1 +% cb) & m, w));
                }
            }
        }

        const na = self.nodes.items[a];
        const nb = self.nodes.items[b];
        if (na.op == .add) {
            if (na.a == b) {
                self.stats.rewrites_applied += 1;
                return na.b;
            }
            if (na.b == b) {
                self.stats.rewrites_applied += 1;
                return na.a;
            }
        }
        if (na.op == .sub and na.a == b) {
            self.stats.rewrites_applied += 1;
            return self.bvNeg(na.b);
        }
        if (nb.op == .neg) {
            self.stats.rewrites_applied += 1;
            return self.bvAdd(a, nb.a);
        }
        if (nb.op == .sub and nb.a == a) {
            self.stats.rewrites_applied += 1;
            return nb.b;
        }
        if (nb.op == .add) {
            if (nb.a == a) {
                self.stats.rewrites_applied += 1;
                return self.bvNeg(nb.b);
            }
            if (nb.b == a) {
                self.stats.rewrites_applied += 1;
                return self.bvNeg(nb.a);
            }
        }
        // `(x + z) - (y + z) -> x - y`:
        if (na.op == .add and nb.op == .add) {
            if (na.a == nb.a) {
                self.stats.rewrites_applied += 1;
                return self.bvSub(na.b, nb.b);
            }
            if (na.a == nb.b) {
                self.stats.rewrites_applied += 1;
                return self.bvSub(na.b, nb.a);
            }
            if (na.b == nb.a) {
                self.stats.rewrites_applied += 1;
                return self.bvSub(na.a, nb.b);
            }
            if (na.b == nb.b) {
                self.stats.rewrites_applied += 1;
                return self.bvSub(na.a, nb.a);
            }
        }
        if (self.enable_modular_congruence) {
            if (try self.trySimplifyLinearPair(a, b, true)) |simp| return simp;
        }
        return self.mkNode(.{ .op = .sub, .width = w, .a = a, .b = b });
    }

    /// Scope-invariant structural upper bound `widthMask(w) & ~structuralZeroMask(id)` (valid in ALL scopes!).
    fn structuralMaxOf(self: *const BvPropSolver, id: NodeId) u128 {
        const w = self.widthOf(id);
        const m = widthMask128(w);
        return m & ~self.structuralZeroMask(id, 0);
    }

    /// Extracts `(q, scale)` if `id` is structurally `q * scale` or `q << sh` (`scale = 2^sh`).
    fn matchConstMultiple(self: *const BvPropSolver, id: NodeId) ?struct { q: NodeId, scale: u128 } {
        const nd = self.nodes.items[id];
        const m = widthMask128(nd.width);
        switch (nd.op) {
            .mul => {
                if (self.constValOf(nd.b)) |cb| if (cb > 0) return .{ .q = nd.a, .scale = cb };
                if (self.constValOf(nd.a)) |ca| if (ca > 0) return .{ .q = nd.b, .scale = ca };
            },
            .shl => {
                if (self.constValOf(nd.b)) |sh| {
                    if (sh < nd.width) {
                        return .{ .q = nd.a, .scale = (@as(u128, 1) << @intCast(sh)) & m };
                    }
                }
            },
            else => {},
        }
        return null;
    }

    pub fn bvMul(self: *BvPropSolver, a_in: NodeId, b_in: NodeId) BvPropError!NodeId {
        const w = try self.checkSameWidth(a_in, b_in);
        if (!self.enable_rewrites) {
            return self.mkNode(.{ .op = .mul, .width = w, .a = @min(a_in, b_in), .b = @max(a_in, b_in) });
        }

        const m = widthMask128(w);
        var a = a_in;
        var b = b_in;
        if (self.constValOf(a) != null and self.constValOf(b) == null) std.mem.swap(NodeId, &a, &b);

        if (self.constValOf(b)) |cb| {
            if (self.constValOf(a)) |ca| {
                self.stats.rewrites_applied += 1;
                return self.bvConst((ca *% cb) & m, w);
            }
            if (cb == 0) {
                self.stats.rewrites_applied += 1;
                return self.bvConst(0, w);
            }
            if (cb == 1) {
                self.stats.rewrites_applied += 1;
                return a;
            }
            if (cb == m) {
                self.stats.rewrites_applied += 1;
                return self.bvNeg(a);
            }
            if (pow2Shift128(cb)) |sh| {
                self.stats.rewrites_applied += 1;
                return self.bvShl(a, try self.bvConst(sh, w));
            }
            const na = self.nodes.items[a];
            if (na.op == .mul) {
                if (self.constValOf(na.b)) |c1| {
                    self.stats.rewrites_applied += 1;
                    return self.bvMul(na.a, try self.bvConst((c1 *% cb) & m, w));
                }
                if (self.constValOf(na.a)) |c1| {
                    self.stats.rewrites_applied += 1;
                    return self.bvMul(na.b, try self.bvConst((c1 *% cb) & m, w));
                }
            }
            // Note: keep odd `x * cb` as single invertible `.mul` when `a` is atomic so 2-adic Newton `invertMul`
            // applies in 1 step, while distributing `(x + c1) * cb -> (x * cb) + (c1 * cb)` so affine offsets cancel!
            if (na.op == .add) {
                if (self.constValOf(na.b)) |c1| {
                    self.stats.rewrites_applied += 1;
                    const mx = try self.bvMul(na.a, b);
                    return self.bvAdd(mx, try self.bvConst((c1 *% cb) & m, w));
                }
                if (self.constValOf(na.a)) |c1| {
                    self.stats.rewrites_applied += 1;
                    const mx = try self.bvMul(na.b, b);
                    return self.bvAdd(mx, try self.bvConst((c1 *% cb) & m, w));
                }
            }
        }
        return self.mkNode(.{ .op = .mul, .width = w, .a = @min(a, b), .b = @max(a, b) });
    }

    pub fn bvUdiv(self: *BvPropSolver, a: NodeId, b: NodeId) BvPropError!NodeId {
        const w = try self.checkSameWidth(a, b);
        if (self.enable_rewrites) {
            const m = widthMask128(w);
            if (self.constValOf(b)) |cb| {
                if (cb == 0) {
                    self.stats.rewrites_applied += 1;
                    return self.bvConst(m, w);
                }
                if (self.constValOf(a)) |ca| {
                    self.stats.rewrites_applied += 1;
                    return self.bvConst(ca / cb, w);
                }
                if (cb == 1) {
                    self.stats.rewrites_applied += 1;
                    return a;
                }
                if (pow2Shift128(cb)) |sh| {
                    self.stats.rewrites_applied += 1;
                    return self.bvLshr(a, try self.bvConst(sh, w));
                }
                if (self.enable_modular_congruence) {
                    if (self.matchConstMultiple(a)) |mc| {
                        if ((mc.scale % cb) == 0 and self.structuralMaxOf(mc.q) <= m / mc.scale) {
                            self.stats.rewrites_applied += 1;
                            return self.bvMul(mc.q, try self.bvConst(mc.scale / cb, w));
                        }
                    }
                    const na = self.nodes.items[a];
                    if (na.op == .add) {
                        inline for (.{ .{ na.a, na.b }, .{ na.b, na.a } }) |pair| {
                            if (self.matchConstMultiple(pair[0])) |mc| {
                                const r_max = self.structuralMaxOf(pair[1]);
                                if ((mc.scale % cb) == 0 and r_max < cb and self.structuralMaxOf(mc.q) <= (m - r_max) / mc.scale) {
                                    self.stats.rewrites_applied += 1;
                                    return self.bvMul(mc.q, try self.bvConst(mc.scale / cb, w));
                                }
                            }
                        }
                    }
                }
            }
        }
        return self.mkNode(.{ .op = .udiv, .width = w, .a = a, .b = b });
    }

    pub fn bvUrem(self: *BvPropSolver, a: NodeId, b: NodeId) BvPropError!NodeId {
        const w = try self.checkSameWidth(a, b);
        if (self.enable_rewrites) {
            const m = widthMask128(w);
            if (self.constValOf(b)) |cb| {
                if (cb == 0) {
                    self.stats.rewrites_applied += 1;
                    return a;
                }
                if (self.constValOf(a)) |ca| {
                    self.stats.rewrites_applied += 1;
                    return self.bvConst(ca % cb, w);
                }
                if (cb == 1) {
                    self.stats.rewrites_applied += 1;
                    return self.bvConst(0, w);
                }
                if (pow2Shift128(cb)) |sh| {
                    self.stats.rewrites_applied += 1;
                    return self.bvAnd(a, try self.bvConst(lowMaskBelow(sh), w));
                }
                if (self.enable_modular_congruence) {
                    if (self.matchConstMultiple(a)) |mc| {
                        if ((mc.scale % cb) == 0 and self.structuralMaxOf(mc.q) <= m / mc.scale) {
                            self.stats.rewrites_applied += 1;
                            return self.bvConst(0, w);
                        }
                    }
                    const na = self.nodes.items[a];
                    if (na.op == .add) {
                        inline for (.{ .{ na.a, na.b }, .{ na.b, na.a } }) |pair| {
                            if (self.matchConstMultiple(pair[0])) |mc| {
                                const r_max = self.structuralMaxOf(pair[1]);
                                if ((mc.scale % cb) == 0 and self.structuralMaxOf(mc.q) <= (m - r_max) / mc.scale) {
                                    self.stats.rewrites_applied += 1;
                                    return if (r_max < cb) pair[1] else try self.bvUrem(pair[1], b);
                                }
                            }
                        }
                    }
                }
            }
        }
        return self.mkNode(.{ .op = .urem, .width = w, .a = a, .b = b });
    }

    pub fn bvSdiv(self: *BvPropSolver, a: NodeId, b: NodeId) BvPropError!NodeId {
        const w = try self.checkSameWidth(a, b);
        if (self.enable_rewrites) {
            const m = widthMask128(w);
            if (self.constValOf(b)) |cb| {
                if (self.constValOf(a)) |ca| {
                    self.stats.rewrites_applied += 1;
                    return self.bvConst(sdivConst128(w, ca, cb), w);
                }
                if (cb == 0) {
                    self.stats.rewrites_applied += 1;
                    const sbit = try self.bvExtract(a, w - 1, w - 1);
                    return self.bvIte(sbit, try self.bvConst(1, w), try self.bvConst(m, w));
                }
                if (cb == 1) {
                    self.stats.rewrites_applied += 1;
                    return a;
                }
                if (cb == m) {
                    self.stats.rewrites_applied += 1;
                    return self.bvNeg(a);
                }
            }
        }
        return self.mkNode(.{ .op = .sdiv, .width = w, .a = a, .b = b });
    }

    pub fn bvSrem(self: *BvPropSolver, a: NodeId, b: NodeId) BvPropError!NodeId {
        const w = try self.checkSameWidth(a, b);
        if (self.enable_rewrites) {
            const m = widthMask128(w);
            if (self.constValOf(b)) |cb| {
                if (self.constValOf(a)) |ca| {
                    self.stats.rewrites_applied += 1;
                    return self.bvConst(sremConst128(w, ca, cb), w);
                }
                if (cb == 0) {
                    self.stats.rewrites_applied += 1;
                    return a;
                }
                if (cb == 1 or cb == m) {
                    self.stats.rewrites_applied += 1;
                    return self.bvConst(0, w);
                }
            }
        }
        return self.mkNode(.{ .op = .srem, .width = w, .a = a, .b = b });
    }

    /// Exact SMT-LIB2 `bvsmod(a, b)` lowered cleanly over `.srem`, `.add`, `.ite`, and `.slt`.
    pub fn bvSmod(self: *BvPropSolver, a: NodeId, b: NodeId) BvPropError!NodeId {
        const w = try self.checkSameWidth(a, b);
        if (self.enable_rewrites) {
            const m = widthMask128(w);
            if (self.constValOf(b)) |cb| {
                if (self.constValOf(a)) |ca| {
                    self.stats.rewrites_applied += 1;
                    return self.bvConst(smodConst128(w, ca, cb), w);
                }
                if (cb == 0) {
                    self.stats.rewrites_applied += 1;
                    return a;
                }
                if (cb == 1 or cb == m) {
                    self.stats.rewrites_applied += 1;
                    return self.bvConst(0, w);
                }
            }
        }
        const z = try self.bvConst(0, w);
        const rem = try self.bvSrem(a, b);
        const b_is_zero = try self.bvEq(b, z);
        const rem_is_zero = try self.bvEq(rem, z);
        const a_neg = try self.bvSlt(a, z);
        const b_neg = try self.bvSlt(b, z);
        const diff_sign = try self.bvXor(a_neg, b_neg);
        const adj = try self.bvAdd(rem, b);
        const nz_mod = try self.bvIte(diff_sign, adj, rem);
        return self.bvIte(b_is_zero, a, try self.bvIte(rem_is_zero, z, nz_mod));
    }

    pub fn bvShl(self: *BvPropSolver, a: NodeId, b: NodeId) BvPropError!NodeId {
        const w = try self.checkSameWidth(a, b);
        if (self.enable_rewrites) {
            const m = widthMask128(w);
            if (self.constValOf(b)) |sh| {
                if (sh == 0) {
                    self.stats.rewrites_applied += 1;
                    return a;
                }
                if (sh >= w) {
                    self.stats.rewrites_applied += 1;
                    return self.bvConst(0, w);
                }
                if (self.constValOf(a)) |ca| {
                    self.stats.rewrites_applied += 1;
                    return self.bvConst((ca << @intCast(sh)) & m, w);
                }
                const na = self.nodes.items[a];
                if (na.op == .shl) {
                    if (self.constValOf(na.b)) |sh1| {
                        self.stats.rewrites_applied += 1;
                        if (sh1 + sh >= w) return self.bvConst(0, w);
                        return self.bvShl(na.a, try self.bvConst(sh1 + sh, w));
                    }
                }
                // `((x >>u k) << k) -> x & ~((1 << k) - 1)`:
                if (na.op == .lshr) {
                    if (self.constValOf(na.b)) |sh1| {
                        if (sh1 == sh) {
                            self.stats.rewrites_applied += 1;
                            const hi_mask = m & ~lowMaskBelow(@intCast(sh));
                            return self.bvAnd(na.a, try self.bvConst(hi_mask, w));
                        }
                    }
                }
            } else if (self.constValOf(a)) |ca| {
                if (ca == 0) {
                    self.stats.rewrites_applied += 1;
                    return self.bvConst(0, w);
                }
            }
        }
        return self.mkNode(.{ .op = .shl, .width = w, .a = a, .b = b });
    }

    pub fn bvLshr(self: *BvPropSolver, a: NodeId, b: NodeId) BvPropError!NodeId {
        const w = try self.checkSameWidth(a, b);
        if (self.enable_rewrites) {
            if (self.constValOf(b)) |sh| {
                if (sh == 0) {
                    self.stats.rewrites_applied += 1;
                    return a;
                }
                if (sh >= w) {
                    self.stats.rewrites_applied += 1;
                    return self.bvConst(0, w);
                }
                if (self.constValOf(a)) |ca| {
                    self.stats.rewrites_applied += 1;
                    return self.bvConst(ca >> @intCast(sh), w);
                }
                const na = self.nodes.items[a];
                if (na.op == .lshr) {
                    if (self.constValOf(na.b)) |sh1| {
                        self.stats.rewrites_applied += 1;
                        if (sh1 + sh >= w) return self.bvConst(0, w);
                        return self.bvLshr(na.a, try self.bvConst(sh1 + sh, w));
                    }
                }
                // `((x << k) >>u k) -> x & ((1 << (w - k)) - 1)`:
                if (na.op == .shl) {
                    if (self.constValOf(na.b)) |sh1| {
                        if (sh1 == sh) {
                            self.stats.rewrites_applied += 1;
                            const keep_w: u8 = w - @as(u8, @intCast(sh));
                            return self.bvAnd(na.a, try self.bvConst(widthMask128(keep_w), w));
                        }
                    }
                }
            } else if (self.constValOf(a)) |ca| {
                if (ca == 0) {
                    self.stats.rewrites_applied += 1;
                    return self.bvConst(0, w);
                }
            }
        }
        return self.mkNode(.{ .op = .lshr, .width = w, .a = a, .b = b });
    }

    pub fn bvAshr(self: *BvPropSolver, a: NodeId, b: NodeId) BvPropError!NodeId {
        const w = try self.checkSameWidth(a, b);
        if (self.enable_rewrites) {
            if (self.constValOf(b)) |sh| {
                if (sh == 0) {
                    self.stats.rewrites_applied += 1;
                    return a;
                }
                if (self.constValOf(a)) |ca| {
                    self.stats.rewrites_applied += 1;
                    const sa = sext128(ca, w);
                    const res_u = if (sh >= w)
                        (if (sa < 0) widthMask128(w) else @as(u128, 0))
                    else
                        fromSigned128(sa >> @intCast(sh), w);
                    return self.bvConst(res_u, w);
                }
            }
        }
        return self.mkNode(.{ .op = .ashr, .width = w, .a = a, .b = b });
    }

    pub fn bvConcat(self: *BvPropSolver, hi_part: NodeId, lo_part: NodeId) BvPropError!NodeId {
        const wh = self.widthOf(hi_part);
        const wl = self.widthOf(lo_part);
        const total: u16 = @as(u16, wh) + @as(u16, wl);
        if (total > 128) return error.InvalidWidth;
        const out_w: u8 = @intCast(total);
        if (self.enable_rewrites) {
            if (self.constValOf(hi_part)) |ch| {
                if (self.constValOf(lo_part)) |cl| {
                    self.stats.rewrites_applied += 1;
                    return self.bvConst((ch << @intCast(wl)) | cl, out_w);
                }
                if (ch == 0) {
                    self.stats.rewrites_applied += 1;
                    return self.bvZext(lo_part, wh);
                }
            }
            const nh = self.nodes.items[hi_part];
            const nl = self.nodes.items[lo_part];
            // Adjacent slice fusion: `concat(extract(hi1, lo1, x), extract(hi2, lo2, x)) -> extract(hi1, lo2, x)`:
            if (nh.op == .extract and nl.op == .extract and nh.a == nl.a) {
                const hi1: u8 = @intCast(nh.c >> 8);
                const lo1: u8 = @intCast(nh.c & 0xff);
                const hi2: u8 = @intCast(nl.c >> 8);
                const lo2: u8 = @intCast(nl.c & 0xff);
                if (lo1 == hi2 + 1) {
                    self.stats.rewrites_applied += 1;
                    return self.bvExtract(nh.a, hi1, lo2);
                }
            }
        }
        return self.mkNode(.{ .op = .concat, .width = out_w, .a = hi_part, .b = lo_part });
    }

    pub fn bvExtract(self: *BvPropSolver, a: NodeId, hi: u8, lo: u8) BvPropError!NodeId {
        const wa = self.widthOf(a);
        if (hi < lo or hi >= wa) return error.InvalidExtractRange;
        const out_w: u8 = hi - lo + 1;
        if (lo == 0 and out_w == wa) return a;

        if (self.enable_rewrites) {
            if (self.constValOf(a)) |ca| {
                self.stats.rewrites_applied += 1;
                return self.bvConst((ca >> @intCast(lo)) & widthMask128(out_w), out_w);
            }
            const na = self.nodes.items[a];
            switch (na.op) {
                .extract => {
                    const inner_lo: u8 = @intCast(na.c & 0xff);
                    self.stats.rewrites_applied += 1;
                    return self.bvExtract(na.a, inner_lo + hi, inner_lo + lo);
                },
                .zext => {
                    const inner_w = self.widthOf(na.a);
                    self.stats.rewrites_applied += 1;
                    if (lo >= inner_w) return self.bvConst(0, out_w);
                    if (hi < inner_w) return self.bvExtract(na.a, hi, lo);
                    const low_slice = try self.bvExtract(na.a, inner_w - 1, lo);
                    return self.bvZext(low_slice, hi + 1 - inner_w);
                },
                .concat => {
                    const wl = self.widthOf(na.b);
                    self.stats.rewrites_applied += 1;
                    if (hi < wl) return self.bvExtract(na.b, hi, lo);
                    if (lo >= wl) return self.bvExtract(na.a, hi - wl, lo - wl);
                    const hi_s = try self.bvExtract(na.a, hi - wl, 0);
                    const lo_s = try self.bvExtract(na.b, wl - 1, lo);
                    return self.bvConcat(hi_s, lo_s);
                },
                .shl => {
                    if (self.constValOf(na.b)) |sh_u| {
                        const sh: u8 = @intCast(@min(@as(u128, wa), sh_u));
                        self.stats.rewrites_applied += 1;
                        if (hi < sh) return self.bvConst(0, out_w);
                        if (lo >= sh) return self.bvExtract(na.a, hi - sh, lo - sh);
                        const top_part = try self.bvExtract(na.a, hi - sh, 0);
                        const z_low = try self.bvConst(0, sh - lo);
                        return self.bvConcat(top_part, z_low);
                    }
                },
                .lshr => {
                    if (self.constValOf(na.b)) |sh_u| {
                        if (sh_u >= wa or @as(u128, lo) + sh_u >= wa) {
                            self.stats.rewrites_applied += 1;
                            return self.bvConst(0, out_w);
                        }
                        const sh: u8 = @intCast(sh_u);
                        self.stats.rewrites_applied += 1;
                        if (@as(u16, hi) + sh < wa) {
                            return self.bvExtract(na.a, hi + sh, lo + sh);
                        }
                        const valid = try self.bvExtract(na.a, wa - 1, lo + sh);
                        return self.bvZext(valid, @intCast(@as(u16, hi) + sh + 1 - wa));
                    }
                },
                .not_ => {
                    self.stats.rewrites_applied += 1;
                    return self.bvNot(try self.bvExtract(na.a, hi, lo));
                },
                .and_, .or_, .xor => {
                    if (self.isCheapSliceable(na.a) or self.isCheapSliceable(na.b)) {
                        self.stats.rewrites_applied += 1;
                        const sa = try self.bvExtract(na.a, hi, lo);
                        const sb = try self.bvExtract(na.b, hi, lo);
                        return switch (na.op) {
                            .and_ => self.bvAnd(sa, sb),
                            .or_ => self.bvOr(sa, sb),
                            .xor => self.bvXor(sa, sb),
                            else => unreachable,
                        };
                    }
                },
                .add, .sub, .mul => {
                    if (lo == 0) {
                        self.stats.rewrites_applied += 1;
                        const sa = try self.bvExtract(na.a, hi, 0);
                        const sb = try self.bvExtract(na.b, hi, 0);
                        return switch (na.op) {
                            .add => self.bvAdd(sa, sb),
                            .sub => self.bvSub(sa, sb),
                            .mul => self.bvMul(sa, sb),
                            else => unreachable,
                        };
                    }
                },
                else => {},
            }
        }

        return self.mkNode(.{
            .op = .extract,
            .width = out_w,
            .a = a,
            .c = (@as(u32, hi) << 8) | @as(u32, lo),
        });
    }

    pub fn bvZext(self: *BvPropSolver, a: NodeId, extra: u8) BvPropError!NodeId {
        if (extra == 0) return a;
        const wa = self.widthOf(a);
        if (@as(u16, wa) + @as(u16, extra) > 128) return error.InvalidWidth;
        const out_w = wa + extra;
        if (self.enable_rewrites) {
            if (self.constValOf(a)) |ca| {
                self.stats.rewrites_applied += 1;
                return self.bvConst(ca, out_w);
            }
            const na = self.nodes.items[a];
            if (na.op == .zext) {
                self.stats.rewrites_applied += 1;
                return self.bvZext(na.a, @as(u8, @intCast(na.imm)) + extra);
            }
        }
        return self.mkNode(.{ .op = .zext, .width = out_w, .a = a, .imm = extra });
    }

    pub fn bvSext(self: *BvPropSolver, a: NodeId, extra: u8) BvPropError!NodeId {
        if (extra == 0) return a;
        const wa = self.widthOf(a);
        if (@as(u16, wa) + @as(u16, extra) > 128) return error.InvalidWidth;
        const out_w = wa + extra;
        if (self.enable_rewrites) {
            if (self.constValOf(a)) |ca| {
                self.stats.rewrites_applied += 1;
                return self.bvConst(fromSigned128(sext128(ca, wa), out_w), out_w);
            }
            const na = self.nodes.items[a];
            if (na.op == .sext) {
                self.stats.rewrites_applied += 1;
                return self.bvSext(na.a, @as(u8, @intCast(na.imm)) + extra);
            }
        }
        return self.mkNode(.{ .op = .sext, .width = out_w, .a = a, .imm = extra });
    }

    pub fn bvIte(self: *BvPropSolver, cond: NodeId, t_br: NodeId, f_br: NodeId) BvPropError!NodeId {
        if (self.widthOf(cond) != 1) return error.WidthMismatch;
        const w = try self.checkSameWidth(t_br, f_br);
        if (t_br == f_br) return t_br;
        if (self.enable_rewrites) {
            if (self.constValOf(cond)) |cc| {
                self.stats.rewrites_applied += 1;
                return if (cc == 1) t_br else f_br;
            }
        }
        return self.mkNode(.{ .op = .ite, .width = w, .a = cond, .b = t_br, .c = f_br });
    }

    pub fn bvEq(self: *BvPropSolver, a_in: NodeId, b_in: NodeId) BvPropError!NodeId {
        const w = try self.checkSameWidth(a_in, b_in);
        if (a_in == b_in) return self.bvConst(1, 1);
        if (!self.enable_rewrites) {
            return self.mkNode(.{ .op = .eq, .width = 1, .a = @min(a_in, b_in), .b = @max(a_in, b_in) });
        }

        const m = widthMask128(w);
        var a = a_in;
        var b = b_in;
        if (self.constValOf(a) != null and self.constValOf(b) == null) std.mem.swap(NodeId, &a, &b);

        if (self.constValOf(b)) |cb| {
            if (self.constValOf(a)) |ca| {
                self.stats.rewrites_applied += 1;
                return self.bvConst(if (ca == cb) 1 else 0, 1);
            }
            const na = self.nodes.items[a];
            if (na.op == .add) {
                if (self.constValOf(na.b)) |c1| {
                    self.stats.rewrites_applied += 1;
                    return self.bvEq(na.a, try self.bvConst((cb -% c1) & m, w));
                }
                if (self.constValOf(na.a)) |c1| {
                    self.stats.rewrites_applied += 1;
                    return self.bvEq(na.b, try self.bvConst((cb -% c1) & m, w));
                }
            } else if (na.op == .sub) {
                if (self.constValOf(na.b)) |c1| {
                    self.stats.rewrites_applied += 1;
                    return self.bvEq(na.a, try self.bvConst((cb +% c1) & m, w));
                }
                if (self.constValOf(na.a)) |c1| {
                    self.stats.rewrites_applied += 1;
                    return self.bvEq(na.b, try self.bvConst((c1 -% cb) & m, w));
                }
            } else if (na.op == .xor) {
                if (self.constValOf(na.b)) |c1| {
                    self.stats.rewrites_applied += 1;
                    return self.bvEq(na.a, try self.bvConst(cb ^ c1, w));
                }
                if (self.constValOf(na.a)) |c1| {
                    self.stats.rewrites_applied += 1;
                    return self.bvEq(na.b, try self.bvConst(cb ^ c1, w));
                }
            } else if (na.op == .zext) {
                const iw = self.widthOf(na.a);
                const im = widthMask128(iw);
                self.stats.rewrites_applied += 1;
                if ((cb & ~im) != 0) return self.bvConst(0, 1);
                return self.bvEq(na.a, try self.bvConst(cb & im, iw));
            }
        }

        if (self.isComplementNode(a, b)) {
            self.stats.rewrites_applied += 1;
            return self.bvConst(0, 1);
        }

        const na = self.nodes.items[a];
        const nb = self.nodes.items[b];
        if ((na.op == .add and nb.op == .add) or (na.op == .xor and nb.op == .xor)) {
            if (na.a == nb.a) {
                self.stats.rewrites_applied += 1;
                return self.bvEq(na.b, nb.b);
            }
            if (na.a == nb.b) {
                self.stats.rewrites_applied += 1;
                return self.bvEq(na.b, nb.a);
            }
            if (na.b == nb.a) {
                self.stats.rewrites_applied += 1;
                return self.bvEq(na.a, nb.b);
            }
            if (na.b == nb.b) {
                self.stats.rewrites_applied += 1;
                return self.bvEq(na.a, nb.a);
            }
        }
        if (na.op == .xor and (na.a == b or na.b == b)) {
            self.stats.rewrites_applied += 1;
            return self.bvEq(if (na.a == b) na.b else na.a, try self.bvConst(0, w));
        }
        if (nb.op == .xor and (nb.a == a or nb.b == a)) {
            self.stats.rewrites_applied += 1;
            return self.bvEq(if (nb.a == a) nb.b else nb.a, try self.bvConst(0, w));
        }
        if ((na.op == .not_ and nb.op == .not_) or (na.op == .neg and nb.op == .neg)) {
            self.stats.rewrites_applied += 1;
            return self.bvEq(na.a, nb.a);
        }
        // Modular linear `Z / 2^w Z` equivalence & 2-adic Hensel normalization:
        if (self.enable_modular_congruence and (isCompoundArithOrMaskNode(na.op) or isCompoundArithOrMaskNode(nb.op))) {
            if (word_bv_opt.AffinePoly16.extract(self, a)) |pa| {
                if (word_bv_opt.AffinePoly16.extract(self, b)) |pb| {
                    var diff = pa;
                    diff.addConst((0 -% pb.const_term) & m);
                    for (pb.terms[0..pb.len]) |t| diff.addTerm(t.node, (0 -% t.coeff) & m);
                    if (!diff.overflowed_cap) {
                        if (diff.len == 0) {
                            self.stats.rewrites_applied += 1;
                            return self.bvConst(if (diff.const_term == 0) 1 else 0, 1);
                        }
                        // Scope-invariant 2-adic check using structural trailing zeros only!
                        var min_v2: u8 = w;
                        for (diff.terms[0..diff.len]) |t| {
                            const s_zero = self.structuralZeroMask(t.node, 0);
                            const tz_node: u8 = @min(w, @as(u8, @intCast(@ctz(~s_zero))));
                            const tv2 = @min(w, word_bv_opt.valuation2(t.coeff, w) +| tz_node);
                            if (tv2 < min_v2) min_v2 = tv2;
                        }
                        if ((diff.const_term & lowMaskBelow(min_v2)) != 0) {
                            self.stats.rewrites_applied += 1;
                            return self.bvConst(0, 1);
                        }
                        if (diff.len == 1) {
                            const t = diff.terms[0];
                            const v2 = word_bv_opt.valuation2(t.coeff, w);
                            const neg_c0 = (0 -% diff.const_term) & m;
                            if (v2 == 0) {
                                const rhs_v = (neg_c0 *% word_bv_opt.oddInverse128(t.coeff)) & m;
                                if (!(a == t.node and self.constValOf(b) == rhs_v)) {
                                    self.stats.rewrites_applied += 1;
                                    return self.bvEq(t.node, try self.bvConst(rhs_v, w));
                                }
                            }
                        }
                    }
                }
            }
        }
        return self.mkNode(.{ .op = .eq, .width = 1, .a = @min(a, b), .b = @max(a, b) });
    }

    pub fn bvNe(self: *BvPropSolver, a: NodeId, b: NodeId) BvPropError!NodeId {
        _ = try self.checkSameWidth(a, b);
        if (a == b) return self.bvConst(0, 1);
        if (self.enable_rewrites) {
            const eq_n = try self.bvEq(a, b);
            if (self.constValOf(eq_n)) |ce| {
                return self.bvConst(ce ^ 1, 1);
            }
            const neq = self.nodes.items[eq_n];
            if (neq.op == .eq and (neq.a != @min(a, b) or neq.b != @max(a, b))) {
                return self.mkNode(.{ .op = .ne, .width = 1, .a = neq.a, .b = neq.b });
            }
        }
        return self.mkNode(.{ .op = .ne, .width = 1, .a = @min(a, b), .b = @max(a, b) });
    }

    pub fn bvUlt(self: *BvPropSolver, a: NodeId, b: NodeId) BvPropError!NodeId {
        const w = try self.checkSameWidth(a, b);
        if (a == b) return self.bvConst(0, 1);
        if (self.enable_rewrites) {
            const m = widthMask128(w);
            if (self.constValOf(a)) |ca| {
                if (self.constValOf(b)) |cb| {
                    self.stats.rewrites_applied += 1;
                    return self.bvConst(if (ca < cb) 1 else 0, 1);
                }
                if (ca == m) {
                    self.stats.rewrites_applied += 1;
                    return self.bvConst(0, 1);
                }
            }
            if (self.constValOf(b)) |cb| {
                if (cb == 0) {
                    self.stats.rewrites_applied += 1;
                    return self.bvConst(0, 1);
                }
                if (cb == 1) {
                    self.stats.rewrites_applied += 1;
                    return self.bvEq(a, try self.bvConst(0, w));
                }
            }
        }
        return self.mkNode(.{ .op = .ult, .width = 1, .a = a, .b = b });
    }

    pub fn bvUle(self: *BvPropSolver, a: NodeId, b: NodeId) BvPropError!NodeId {
        const w = try self.checkSameWidth(a, b);
        if (a == b) return self.bvConst(1, 1);
        if (self.enable_rewrites) {
            const m = widthMask128(w);
            if (self.constValOf(a)) |ca| {
                if (self.constValOf(b)) |cb| {
                    self.stats.rewrites_applied += 1;
                    return self.bvConst(if (ca <= cb) 1 else 0, 1);
                }
                if (ca == 0) {
                    self.stats.rewrites_applied += 1;
                    return self.bvConst(1, 1);
                }
            }
            if (self.constValOf(b)) |cb| {
                if (cb == m) {
                    self.stats.rewrites_applied += 1;
                    return self.bvConst(1, 1);
                }
                if (cb == 0) {
                    self.stats.rewrites_applied += 1;
                    return self.bvEq(a, try self.bvConst(0, w));
                }
            }
        }
        return self.mkNode(.{ .op = .ule, .width = 1, .a = a, .b = b });
    }

    pub fn bvUgt(self: *BvPropSolver, a: NodeId, b: NodeId) BvPropError!NodeId {
        return self.bvUlt(b, a);
    }

    pub fn bvUge(self: *BvPropSolver, a: NodeId, b: NodeId) BvPropError!NodeId {
        return self.bvUle(b, a);
    }

    pub fn bvSlt(self: *BvPropSolver, a: NodeId, b: NodeId) BvPropError!NodeId {
        const w = try self.checkSameWidth(a, b);
        if (a == b) return self.bvConst(0, 1);
        if (self.enable_rewrites) {
            if (self.constValOf(a)) |ca| {
                if (self.constValOf(b)) |cb| {
                    self.stats.rewrites_applied += 1;
                    return self.bvConst(if (sext128(ca, w) < sext128(cb, w)) 1 else 0, 1);
                }
            }
        }
        return self.mkNode(.{ .op = .slt, .width = 1, .a = a, .b = b });
    }

    pub fn bvSle(self: *BvPropSolver, a: NodeId, b: NodeId) BvPropError!NodeId {
        const w = try self.checkSameWidth(a, b);
        if (a == b) return self.bvConst(1, 1);
        if (self.enable_rewrites) {
            if (self.constValOf(a)) |ca| {
                if (self.constValOf(b)) |cb| {
                    self.stats.rewrites_applied += 1;
                    return self.bvConst(if (sext128(ca, w) <= sext128(cb, w)) 1 else 0, 1);
                }
            }
        }
        return self.mkNode(.{ .op = .sle, .width = 1, .a = a, .b = b });
    }

    pub fn bvSgt(self: *BvPropSolver, a: NodeId, b: NodeId) BvPropError!NodeId {
        return self.bvSlt(b, a);
    }

    pub fn bvSge(self: *BvPropSolver, a: NodeId, b: NodeId) BvPropError!NodeId {
        return self.bvSle(b, a);
    }

    pub fn assertTrue(self: *BvPropSolver, pred: NodeId) BvPropError!void {
        if (self.widthOf(pred) != 1) return error.WidthMismatch;
        try self.assertions.append(self.allocator, pred);
    }

    pub fn assertFalse(self: *BvPropSolver, pred: NodeId) BvPropError!void {
        const inv = try self.bvNot(pred);
        try self.assertTrue(inv);
    }

    pub fn assertEq(self: *BvPropSolver, a: NodeId, b: NodeId) BvPropError!void {
        const p = try self.bvEq(a, b);
        try self.assertTrue(p);
    }

    pub fn assertNe(self: *BvPropSolver, a: NodeId, b: NodeId) BvPropError!void {
        const p = try self.bvNe(a, b);
        try self.assertTrue(p);
    }

    pub fn assumeAbsVal(self: *BvPropSolver, node: NodeId, bound: BvAbsVal) BvPropError!bool {
        if (self.widthOf(node) != bound.width) return error.WidthMismatch;
        return try self.tightenNode(node, bound);
    }

    fn pushDecisionLevel(self: *BvPropSolver) Allocator.Error!void {
        try self.level_marks.append(self.allocator, self.trail_nodes.items.len);
    }

    fn backtrackToLevel(self: *BvPropSolver, target_level: usize) void {
        if (target_level >= self.level_marks.items.len) return;
        const mark = self.level_marks.items[target_level];
        while (self.trail_nodes.items.len > mark) {
            const nid = self.trail_nodes.pop().?;
            const prev = self.trail_prev.pop().?;
            self.domains.items[nid] = prev;
        }
        self.level_marks.shrinkRetainingCapacity(target_level);
    }

    fn enqueueDirty(self: *BvPropSolver, id: NodeId) Allocator.Error!void {
        if (!self.track_dirty_worklist) return;
        if (id < self.dirty_in_queue.items.len and !self.dirty_in_queue.items[id]) {
            self.dirty_in_queue.items[id] = true;
            try self.dirty_queue.append(self.allocator, id);
        }
    }

    pub fn tightenResidue(self: *BvPropSolver, id: NodeId, incoming: ModResidue) Allocator.Error!bool {
        const cur = self.residues.items[id];
        const next = ModResidue.meet(cur, incoming);
        if (!ModResidue.eql(cur, next)) {
            if (self.level_marks.items.len == 0 and self.scopeDepth() > 0 and self.enable_incremental_scope) {
                try self.scope_res_nodes.append(self.allocator, id);
                errdefer _ = self.scope_res_nodes.pop();
                try self.scope_res_prev.append(self.allocator, cur);
            }
            if (self.level_marks.items.len == 0) {
                self.residues.items[id] = next;
            }
            if (next.empty) return false;
        }
        if (next.modulus > 1) {
            const refined = next.refineAbsVal(self.domains.items[id]);
            if (refined.empty) return false;
            return try self.tightenNode(id, refined);
        }
        return !self.domains.items[id].empty;
    }

    pub fn tightenNode(self: *BvPropSolver, id: NodeId, incoming: BvAbsVal) Allocator.Error!bool {
        const cur = self.domains.items[id];
        var next = BvAbsVal.meet(cur, incoming);
        if (!next.empty and self.enable_modular_congruence) {
            const r = self.residues.items[id];
            if (r.modulus > 1) {
                next = r.refineAbsVal(next);
            }
        }
        if (BvAbsVal.eql(cur, next)) return !cur.empty;
        if (self.level_marks.items.len > 0) {
            try self.trail_nodes.append(self.allocator, id);
            errdefer _ = self.trail_nodes.pop();
            try self.trail_prev.append(self.allocator, cur);
        } else {
            if (self.scopeDepth() > 0 and self.enable_incremental_scope) {
                try self.scope_dom_nodes.append(self.allocator, id);
                errdefer _ = self.scope_dom_nodes.pop();
                try self.scope_dom_prev.append(self.allocator, cur);
            }
            self.dirty_root_domains = true;
        }
        self.domains.items[id] = next;
        self.stats.propagations += 1;
        if (self.track_dirty_worklist and !next.empty) {
            try self.enqueueDirty(id);
            for (self.users.items[id].items) |uid| {
                if (uid < self.node_live.items.len and !self.node_live.items[uid]) continue;
                try self.enqueueDirty(uid);
            }
        }
        return !next.empty;
    }

    fn evalForwardNode(self: *const BvPropSolver, id: NodeId) BvAbsVal {
        return self.evalForwardNodeOnSlice(id, self.domains.items);
    }

    fn evalForwardNodeOnSlice(self: *const BvPropSolver, id: NodeId, doms: []const BvAbsVal) BvAbsVal {
        const nd = self.nodes.items[id];
        const da = doms[nd.a];
        const db = doms[nd.b];
        return switch (nd.op) {
            .const_ => BvAbsVal.constant(nd.width, nd.imm),
            .var_ => doms[id],
            .not_ => BvAbsVal.evalNot(da),
            .neg => BvAbsVal.evalNeg(da),
            .and_ => BvAbsVal.evalAnd(da, db),
            .or_ => BvAbsVal.evalOr(da, db),
            .xor => BvAbsVal.evalXor(da, db),
            .add => BvAbsVal.evalAdd(da, db),
            .sub => BvAbsVal.evalSub(da, db),
            .mul => BvAbsVal.evalMul(da, db),
            .udiv => BvAbsVal.evalUdiv(da, db),
            .urem => BvAbsVal.evalUrem(da, db),
            .sdiv => BvAbsVal.evalSdiv(da, db),
            .srem => BvAbsVal.evalSrem(da, db),
            .shl => BvAbsVal.evalShl(da, db),
            .lshr => BvAbsVal.evalLshr(da, db),
            .ashr => BvAbsVal.evalAshr(da, db),
            .concat => BvAbsVal.evalConcat(da, db),
            .extract => BvAbsVal.evalExtract(da, @intCast(nd.c >> 8), @intCast(nd.c & 0xff)),
            .zext => BvAbsVal.evalZext(da, @intCast(nd.imm)),
            .sext => BvAbsVal.evalSext(da, @intCast(nd.imm)),
            .ite => blk: {
                const dc = doms[nd.c];
                if (da.isConst()) |cv| break :blk if (cv == 1) db else dc;
                if (db.empty) break :blk dc;
                if (dc.empty) break :blk db;
                break :blk (BvAbsVal{
                    .width = nd.width,
                    .known_zero = db.known_zero & dc.known_zero,
                    .known_one = db.known_one & dc.known_one,
                    .umin = @min(db.umin, dc.umin),
                    .umax = @max(db.umax, dc.umax),
                    .smin = @min(db.smin, dc.smin),
                    .smax = @max(db.smax, dc.smax),
                }).normalize();
            },
            .eq => blk: {
                if (da.empty or db.empty) break :blk BvAbsVal.bottom(1);
                if (BvAbsVal.meet(da, db).empty) break :blk BvAbsVal.constant(1, 0);
                if (da.isConst()) |ca| {
                    if (db.isConst()) |cb| break :blk BvAbsVal.constant(1, if (ca == cb) 1 else 0);
                }
                break :blk BvAbsVal.top(1);
            },
            .ne => blk: {
                if (da.empty or db.empty) break :blk BvAbsVal.bottom(1);
                if (BvAbsVal.meet(da, db).empty) break :blk BvAbsVal.constant(1, 1);
                if (da.isConst()) |ca| {
                    if (db.isConst()) |cb| break :blk BvAbsVal.constant(1, if (ca != cb) 1 else 0);
                }
                break :blk BvAbsVal.top(1);
            },
            .ult => blk: {
                if (da.empty or db.empty) break :blk BvAbsVal.bottom(1);
                if (da.umax < db.umin) break :blk BvAbsVal.constant(1, 1);
                if (da.umin >= db.umax) break :blk BvAbsVal.constant(1, 0);
                break :blk BvAbsVal.top(1);
            },
            .ule => blk: {
                if (da.empty or db.empty) break :blk BvAbsVal.bottom(1);
                if (da.umax <= db.umin) break :blk BvAbsVal.constant(1, 1);
                if (da.umin > db.umax) break :blk BvAbsVal.constant(1, 0);
                break :blk BvAbsVal.top(1);
            },
            .slt => blk: {
                if (da.empty or db.empty) break :blk BvAbsVal.bottom(1);
                if (da.smax < db.smin) break :blk BvAbsVal.constant(1, 1);
                if (da.smin >= db.smax) break :blk BvAbsVal.constant(1, 0);
                break :blk BvAbsVal.top(1);
            },
            .sle => blk: {
                if (da.empty or db.empty) break :blk BvAbsVal.bottom(1);
                if (da.smax <= db.smin) break :blk BvAbsVal.constant(1, 1);
                if (da.smin > db.smax) break :blk BvAbsVal.constant(1, 0);
                break :blk BvAbsVal.top(1);
            },
        };
    }

    fn refineBackwardNode(self: *BvPropSolver, id: NodeId) Allocator.Error!bool {
        const nd = self.nodes.items[id];
        const dt = self.domains.items[id];
        if (dt.empty) return false;

        switch (nd.op) {
            .const_, .var_ => return true,
            .not_ => return try self.tightenNode(nd.a, BvAbsVal.evalNot(dt)),
            .neg => return try self.tightenNode(nd.a, BvAbsVal.evalNeg(dt)),
            .and_ => {
                const db = self.domains.items[nd.b];
                var ra = BvAbsVal.top(nd.width);
                ra.known_one = dt.known_one;
                ra.known_zero = dt.known_zero & db.known_one;
                if (!(try self.tightenNode(nd.a, ra.normalize()))) return false;

                const da2 = self.domains.items[nd.a];
                var rb = BvAbsVal.top(nd.width);
                rb.known_one = dt.known_one;
                rb.known_zero = dt.known_zero & da2.known_one;
                return try self.tightenNode(nd.b, rb.normalize());
            },
            .or_ => {
                const db = self.domains.items[nd.b];
                var ra = BvAbsVal.top(nd.width);
                ra.known_zero = dt.known_zero;
                ra.known_one = dt.known_one & db.known_zero;
                if (!(try self.tightenNode(nd.a, ra.normalize()))) return false;

                const da2 = self.domains.items[nd.a];
                var rb = BvAbsVal.top(nd.width);
                rb.known_zero = dt.known_zero;
                rb.known_one = dt.known_one & da2.known_zero;
                return try self.tightenNode(nd.b, rb.normalize());
            },
            .xor => {
                const db = self.domains.items[nd.b];
                if (!(try self.tightenNode(nd.a, BvAbsVal.evalXor(dt, db)))) return false;
                const da2 = self.domains.items[nd.a];
                return try self.tightenNode(nd.b, BvAbsVal.evalXor(dt, da2));
            },
            .add => {
                const db = self.domains.items[nd.b];
                if (!(try self.tightenNode(nd.a, BvAbsVal.evalSub(dt, db)))) return false;
                const da2 = self.domains.items[nd.a];
                return try self.tightenNode(nd.b, BvAbsVal.evalSub(dt, da2));
            },
            .sub => {
                const db = self.domains.items[nd.b];
                if (!(try self.tightenNode(nd.a, BvAbsVal.evalAdd(dt, db)))) return false;
                const da2 = self.domains.items[nd.a];
                return try self.tightenNode(nd.b, BvAbsVal.evalSub(da2, dt));
            },
            .mul => {
                if (!(try self.refineMulOperand(nd.width, nd.a, nd.b, dt))) return false;
                const dt2 = self.domains.items[id];
                return try self.refineMulOperand(nd.width, nd.b, nd.a, dt2);
            },
            .udiv => {
                const m = widthMask128(nd.width);
                const da = self.domains.items[nd.a];
                const db = self.domains.items[nd.b];
                if (dt.isConst()) |ct| {
                    if (db.isConst()) |cs| {
                        if (!Invertibility.canInvertUdivLeft(nd.width, cs, ct)) return false;
                        if (cs > 0) {
                            const lo = cs * ct;
                            const hi = lo + @min(cs - 1, m - lo);
                            if (!(try self.tightenNode(nd.a, BvAbsVal.fromUnsignedRange(nd.width, lo, hi)))) return false;
                        }
                    }
                    if (da.isConst()) |ca| {
                        if (!Invertibility.canInvertUdivRight(nd.width, ca, ct)) return false;
                    }
                }
                if (dt.umax < m) {
                    // `udiv(a, b) < ~0` => `b != 0`!
                    if (!(try self.tightenNode(nd.b, BvAbsVal.fromUnsignedRange(nd.width, 1, m)))) return false;
                }
                const db2 = self.domains.items[nd.b];
                if (db2.umin >= 1) {
                    const lo_ov = @mulWithOverflow(dt.umin, db2.umin);
                    if (lo_ov[1] != 0 or lo_ov[0] > m) return false;
                    var hi_bound: u128 = m;
                    if (dt.umax < m) {
                        const up_ov = @mulWithOverflow(dt.umax + 1, db2.umax);
                        if (up_ov[1] == 0 and up_ov[0] >= 1 and up_ov[0] - 1 <= m) {
                            hi_bound = up_ov[0] - 1;
                        }
                    }
                    if (!(try self.tightenNode(nd.a, BvAbsVal.fromUnsignedRange(nd.width, lo_ov[0], hi_bound)))) return false;
                    const da2 = self.domains.items[nd.a];
                    if (dt.umin >= 1) {
                        const b_hi = da2.umax / dt.umin;
                        if (b_hi < 1) return false;
                        var b_lo: u128 = 1;
                        if (dt.umax < m) {
                            b_lo = @max(@as(u128, 1), (da2.umin / (dt.umax + 1)) + 1);
                        }
                        if (b_lo > b_hi) return false;
                        if (!(try self.tightenNode(nd.b, BvAbsVal.fromUnsignedRange(nd.width, b_lo, b_hi)))) return false;
                    }
                }
                return true;
            },
            .urem => {
                const m = widthMask128(nd.width);
                const da = self.domains.items[nd.a];
                const db = self.domains.items[nd.b];
                if (!(try self.tightenNode(nd.a, BvAbsVal.fromUnsignedRange(nd.width, dt.umin, m)))) return false;
                if (db.umin >= 1) {
                    if (dt.umin >= db.umax) return false;
                    if (!(try self.tightenNode(nd.b, BvAbsVal.fromUnsignedRange(nd.width, @max(db.umin, dt.umin + 1), m)))) return false;
                }
                const db2 = self.domains.items[nd.b];
                if (db2.umin >= 1) {
                    const b_max = m & ~db2.known_zero;
                    const tz_b: u8 = if (b_max == 0) 0 else @intCast(@min(@as(u32, nd.width), @as(u32, @ctz(b_max))));
                    if (tz_b > 0) {
                        const mask_k = lowMaskBelow(tz_b) & m;
                        var ra = BvAbsVal.top(nd.width);
                        ra.known_one = dt.known_one & mask_k;
                        ra.known_zero = dt.known_zero & mask_k;
                        if (!(try self.tightenNode(nd.a, ra.normalize()))) return false;
                    }
                    const da2 = self.domains.items[nd.a];
                    if (db2.isConst()) |cs| {
                        if (da2.umin / cs == da2.umax / cs) {
                            const q = da2.umin / cs;
                            const lo = q * cs + dt.umin;
                            const hi = q * cs + @min(dt.umax, cs - 1);
                            if (lo > hi) return false;
                            if (!(try self.tightenNode(nd.a, BvAbsVal.fromUnsignedRange(nd.width, lo, hi)))) return false;
                        }
                    }
                }
                if (dt.isConst()) |ct| {
                    if (db2.isConst()) |cs| {
                        if (!Invertibility.canInvertUremLeft(nd.width, cs, ct)) return false;
                        if (cs == 0) {
                            return try self.tightenNode(nd.a, BvAbsVal.constant(nd.width, ct));
                        }
                    }
                    if (da.isConst()) |ca| {
                        if (!Invertibility.canInvertUremRight(nd.width, ca, ct)) return false;
                    }
                }
                return true;
            },
            .sdiv => {
                const da = self.domains.items[nd.a];
                const db = self.domains.items[nd.b];
                if (da.isConst()) |ca| {
                    if (db.isConst()) |cb| {
                        if (!dt.contains(sdivConst128(nd.width, ca, cb))) return false;
                    }
                }
                if (db.smin > 0) {
                    const s_min_lim = signMin128(nd.width);
                    const s_max_lim = signMax128(nd.width);
                    // For `b > 0`, `q = @divTrunc(a, b)` =>
                    // if `q >= 0`: `a in [q * b_min, (q + 1) * b_max - 1]`
                    // if `q <= 0`: `a in [(q - 1) * b_max + 1, q * b_min]`
                    var new_slo: i128 = s_min_lim;
                    var new_shi: i128 = s_max_lim;
                    if (dt.smin > 0) {
                        const lo_ov = @mulWithOverflow(dt.smin, db.smin);
                        if (lo_ov[1] != 0 or lo_ov[0] > s_max_lim) return false;
                        new_slo = lo_ov[0];
                    } else if (dt.smin < 0) {
                        if (dt.smin > s_min_lim) {
                            const lo_ov = @mulWithOverflow(dt.smin - 1, db.smax);
                            if (lo_ov[1] == 0 and lo_ov[0] + 1 >= s_min_lim) new_slo = lo_ov[0] + 1;
                        }
                    } else {
                        // `dt.smin == 0`: `a > -b_max`, so `a >= -(b_max - 1)`
                        new_slo = -(db.smax - 1);
                    }
                    if (dt.smax < 0) {
                        const hi_ov = @mulWithOverflow(dt.smax, db.smin);
                        if (hi_ov[1] != 0 or hi_ov[0] < s_min_lim) return false;
                        new_shi = hi_ov[0];
                    } else if (dt.smax > 0) {
                        if (dt.smax < s_max_lim) {
                            const hi_ov = @mulWithOverflow(dt.smax + 1, db.smax);
                            if (hi_ov[1] == 0 and hi_ov[0] - 1 <= s_max_lim) new_shi = hi_ov[0] - 1;
                        }
                    } else {
                        // `dt.smax == 0`: `a < b_max`, so `a <= b_max - 1`
                        new_shi = db.smax - 1;
                    }
                    if (new_slo > new_shi) return false;
                    if (!(try self.tightenNode(nd.a, BvAbsVal.fromSignedRange(nd.width, new_slo, new_shi)))) return false;
                }
                return true;
            },
            .srem => {
                const da = self.domains.items[nd.a];
                const db = self.domains.items[nd.b];
                if (da.isConst()) |ca| {
                    if (db.isConst()) |cb| {
                        if (!dt.contains(sremConst128(nd.width, ca, cb))) return false;
                    }
                }
                if (dt.smin > 0) {
                    // Strictly positive remainder forces dividend `a >= dt.smin` (> 0)!
                    if (!(try self.tightenNode(nd.a, BvAbsVal.fromSignedRange(nd.width, dt.smin, signMax128(nd.width))))) return false;
                } else if (dt.smax < 0) {
                    // Strictly negative remainder forces dividend `a <= dt.smax` (< 0)!
                    if (!(try self.tightenNode(nd.a, BvAbsVal.fromSignedRange(nd.width, signMin128(nd.width), dt.smax)))) return false;
                }
                if (db.smin > 0 and self.domains.items[nd.a].smin >= 0) {
                    const m = widthMask128(nd.width);
                    const b_max = m & ~db.known_zero;
                    const tz_b: u8 = if (b_max == 0) 0 else @intCast(@min(@as(u32, nd.width - 1), @as(u32, @ctz(b_max))));
                    if (tz_b > 0) {
                        const mask_k = lowMaskBelow(tz_b) & m;
                        var ra = BvAbsVal.top(nd.width);
                        ra.known_one = dt.known_one & mask_k;
                        ra.known_zero = dt.known_zero & mask_k;
                        if (!(try self.tightenNode(nd.a, ra.normalize()))) return false;
                    }
                }
                return true;
            },
            .shl => {
                const da = self.domains.items[nd.a];
                const db = self.domains.items[nd.b];
                if (db.isConst()) |cs| {
                    if (dt.isConst()) |ct| {
                        if (!Invertibility.canInvertShlLeft(nd.width, cs, ct)) return false;
                    }
                    if (cs < nd.width) {
                        const m = widthMask128(nd.width);
                        const sh: u7 = @intCast(cs);
                        const low_z = lowMaskBelow(@intCast(cs)) & m;
                        if ((dt.known_one & low_z) != 0) return false;
                        var ra = BvAbsVal.top(nd.width);
                        ra.known_zero = (dt.known_zero >> sh) & (m >> sh);
                        ra.known_one = (dt.known_one >> sh) & (m >> sh);
                        if (da.umax <= (m >> sh)) {
                            ra.umin = dt.umin >> sh;
                            ra.umax = dt.umax >> sh;
                        }
                        if (!(try self.tightenNode(nd.a, ra.normalize()))) return false;
                    } else if ((dt.known_one & widthMask128(nd.width)) != 0) {
                        return false;
                    }
                } else if (dt.umin > 0) {
                    if (!(try self.tightenNode(nd.b, BvAbsVal.fromUnsignedRange(nd.width, 0, nd.width - 1)))) return false;
                }
                return true;
            },
            .lshr => {
                const db = self.domains.items[nd.b];
                if (db.isConst()) |cs| {
                    if (dt.isConst()) |ct| {
                        if (!Invertibility.canInvertLshrLeft(nd.width, cs, ct)) return false;
                    }
                    if (cs < nd.width) {
                        const m = widthMask128(nd.width);
                        const sh: u7 = @intCast(cs);
                        const high_z = (~(m >> sh)) & m;
                        if ((dt.known_one & high_z) != 0) return false;
                        var ra = BvAbsVal.top(nd.width);
                        ra.known_zero = (dt.known_zero << sh) & m;
                        ra.known_one = (dt.known_one << sh) & m;
                        ra.umin = (dt.umin << sh) & m;
                        ra.umax = ((dt.umax << sh) | lowMaskBelow(@intCast(cs))) & m;
                        if (!(try self.tightenNode(nd.a, ra.normalize()))) return false;
                    } else if (dt.umin > 0) {
                        return false;
                    }
                } else if (dt.umin > 0) {
                    if (!(try self.tightenNode(nd.b, BvAbsVal.fromUnsignedRange(nd.width, 0, nd.width - 1)))) return false;
                }
                return true;
            },
            .ashr => {
                const db = self.domains.items[nd.b];
                if (db.isConst()) |cs| {
                    if (dt.isConst()) |ct| {
                        if (!Invertibility.canInvertAshrLeft(nd.width, cs, ct)) return false;
                    }
                    if (cs < nd.width) {
                        const m = widthMask128(nd.width);
                        const sh: u7 = @intCast(cs);
                        var ra = BvAbsVal.top(nd.width);
                        ra.known_zero = ((dt.known_zero & (m >> sh)) << sh) & m;
                        ra.known_one = ((dt.known_one & (m >> sh)) << sh) & m;
                        const min_valid_dt = signMin128(nd.width) >> sh;
                        const max_valid_dt = signMax128(nd.width) >> sh;
                        if (dt.smax < min_valid_dt or dt.smin > max_valid_dt) return false;
                        const clamped_lo = @max(dt.smin, min_valid_dt);
                        const clamped_hi = @min(dt.smax, max_valid_dt);
                        ra.smin = clamped_lo << sh;
                        ra.smax = (clamped_hi << sh) | @as(i128, @intCast(lowMaskBelow(@intCast(cs))));
                        if (!(try self.tightenNode(nd.a, ra.normalize()))) return false;
                    }
                }
                return true;
            },
            .concat => {
                const wh = self.widthOf(nd.a);
                const wl = self.widthOf(nd.b);
                const hi_slice = BvAbsVal.evalExtract(dt, wh + wl - 1, wl);
                const lo_slice = BvAbsVal.evalExtract(dt, wl - 1, 0);
                if (!(try self.tightenNode(nd.a, hi_slice))) return false;
                return try self.tightenNode(nd.b, lo_slice);
            },
            .extract => {
                const hi: u8 = @intCast(nd.c >> 8);
                const lo: u8 = @intCast(nd.c & 0xff);
                const wa = self.widthOf(nd.a);
                const sh: u7 = @intCast(lo);
                var ra = BvAbsVal.top(wa);
                ra.known_zero = dt.known_zero << sh;
                ra.known_one = dt.known_one << sh;
                if (lo == 0 and hi + 1 == wa) {
                    ra.umin = dt.umin;
                    ra.umax = dt.umax;
                }
                return try self.tightenNode(nd.a, ra.normalize());
            },
            .zext => {
                const wa = self.widthOf(nd.a);
                const in_m = widthMask128(wa);
                const out_m = widthMask128(nd.width);
                const high_m = (~in_m) & out_m;
                if ((dt.known_one & high_m) != 0 or dt.umin > in_m) return false;
                var ra = BvAbsVal.top(wa);
                ra.known_zero = dt.known_zero & in_m;
                ra.known_one = dt.known_one & in_m;
                ra.umin = dt.umin & in_m;
                ra.umax = @min(in_m, dt.umax);
                return try self.tightenNode(nd.a, ra.normalize());
            },
            .sext => {
                const wa = self.widthOf(nd.a);
                if (dt.smin > signMax128(wa) or dt.smax < signMin128(wa)) return false;
                const in_m = widthMask128(wa);
                const out_m = widthMask128(nd.width);
                const high_m = (~in_m) & out_m;
                const sbit = signBitMask128(wa);
                const ext_group = high_m | sbit;
                if ((dt.known_one & ext_group) != 0 and (dt.known_zero & ext_group) != 0) return false;
                var ra = BvAbsVal.fromSignedRange(wa, @max(dt.smin, signMin128(wa)), @min(dt.smax, signMax128(wa)));
                ra.known_zero |= dt.known_zero & in_m;
                ra.known_one |= dt.known_one & in_m;
                if ((dt.known_one & ext_group) != 0) ra.known_one |= sbit;
                if ((dt.known_zero & ext_group) != 0) ra.known_zero |= sbit;
                return try self.tightenNode(nd.a, ra.normalize());
            },
            .ite => {
                const dc = self.domains.items[nd.a];
                if (dc.isConst()) |cv| {
                    return if (cv == 1) try self.tightenNode(nd.b, dt) else try self.tightenNode(nd.c, dt);
                }
                const t_compat = !BvAbsVal.meet(self.domains.items[nd.b], dt).empty;
                const f_compat = !BvAbsVal.meet(self.domains.items[nd.c], dt).empty;
                if (!t_compat and !f_compat) return false;
                if (!t_compat) {
                    if (!(try self.tightenNode(nd.a, BvAbsVal.constant(1, 0)))) return false;
                    return try self.tightenNode(nd.c, dt);
                }
                if (!f_compat) {
                    if (!(try self.tightenNode(nd.a, BvAbsVal.constant(1, 1)))) return false;
                    return try self.tightenNode(nd.b, dt);
                }
                return true;
            },
            .eq, .ne => {
                const cv = dt.isConst() orelse return true;
                const want_eq = (nd.op == .eq and cv == 1) or (nd.op == .ne and cv == 0);
                if (want_eq) {
                    const common = BvAbsVal.meet(self.domains.items[nd.a], self.domains.items[nd.b]);
                    if (common.empty) return false;
                    if (!(try self.tightenNode(nd.a, common))) return false;
                    return try self.tightenNode(nd.b, common);
                } else {
                    if (nd.a == nd.b or self.areNodesDynamicallyEqual(nd.a, nd.b)) return false;
                    if (!(try self.shaveDiseqConst(nd.a, nd.b))) return false;
                    return try self.shaveDiseqConst(nd.b, nd.a);
                }
            },
            .ult, .ule => {
                const cv = dt.isConst() orelse return true;
                if (nd.op == .ult and cv == 1) return try self.refineUnsignedLt(nd.a, nd.b, true);
                if (nd.op == .ult and cv == 0) return try self.refineUnsignedLt(nd.b, nd.a, false);
                if (nd.op == .ule and cv == 1) return try self.refineUnsignedLt(nd.a, nd.b, false);
                return try self.refineUnsignedLt(nd.b, nd.a, true);
            },
            .slt, .sle => {
                const cv = dt.isConst() orelse return true;
                if (nd.op == .slt and cv == 1) return try self.refineSignedLt(nd.a, nd.b, true);
                if (nd.op == .slt and cv == 0) return try self.refineSignedLt(nd.b, nd.a, false);
                if (nd.op == .sle and cv == 1) return try self.refineSignedLt(nd.a, nd.b, false);
                return try self.refineSignedLt(nd.b, nd.a, true);
            },
        }
    }

    /// Checks whether `u` and `v` are guaranteed equal across the entire active abstract domain box
    /// (e.g., non-wrapping Euclidean `(q * S + r) /u S == q` or `(q * S + r) %u S == r` when `q` and `r`
    /// were bounded dynamically via assertions or assumptions!).
    fn isNodeDynamicEuclideanOf(self: *const BvPropSolver, div_or_rem: NodeId, target: NodeId) bool {
        if (!self.enable_modular_congruence) return false;
        const nd = self.nodes.items[div_or_rem];
        if (nd.op != .udiv and nd.op != .urem) return false;
        const m = widthMask128(nd.width);
        const cs = self.domains.items[nd.b].isConst() orelse return false;
        if (cs < 2) return false;
        if (nd.op == .udiv) {
            if (self.matchConstMultiple(nd.a)) |mc| {
                if (mc.scale == cs and mc.q == target and self.domains.items[mc.q].umax <= m / cs) return true;
            }
            const na = self.nodes.items[nd.a];
            if (na.op == .add) {
                inline for (.{ .{ na.a, na.b }, .{ na.b, na.a } }) |pair| {
                    if (self.matchConstMultiple(pair[0])) |mc| {
                        const dr = self.domains.items[pair[1]];
                        const dq = self.domains.items[mc.q];
                        if (mc.scale == cs and mc.q == target and dr.umax < cs and dq.umax <= (m - dr.umax) / cs) {
                            return true;
                        }
                    }
                }
            }
        } else {
            const na = self.nodes.items[nd.a];
            if (na.op == .add) {
                inline for (.{ .{ na.a, na.b }, .{ na.b, na.a } }) |pair| {
                    if (self.matchConstMultiple(pair[0])) |mc| {
                        const dr = self.domains.items[pair[1]];
                        const dq = self.domains.items[mc.q];
                        if ((mc.scale % cs) == 0 and pair[1] == target and dr.umax < cs and dq.umax <= (m - dr.umax) / mc.scale) {
                            return true;
                        }
                    }
                }
            }
        }
        return false;
    }

    fn areNodesDynamicallyEqual(self: *const BvPropSolver, a: NodeId, b: NodeId) bool {
        if (a == b) return true;
        return self.isNodeDynamicEuclideanOf(a, b) or self.isNodeDynamicEuclideanOf(b, a);
    }

    fn refineMulOperand(self: *BvPropSolver, width: u8, x_id: NodeId, s_id: NodeId, dt: BvAbsVal) Allocator.Error!bool {
        const ds = self.domains.items[s_id];
        const m = widthMask128(width);
        if (ds.isConst()) |cs| {
            if (cs == 0) {
                if (!dt.contains(0)) return false;
                return true;
            }
            const k: u7 = @intCast(@ctz(cs));
            const req_tz_mask = lowMaskBelow(k) & m;
            if ((dt.known_one & req_tz_mask) != 0) return false;
            if (dt.isConst()) |ct| {
                if (!Invertibility.canInvertMul(width, cs, ct)) return false;
                const s_odd = (cs >> k) | 1;
                const inv = modInverseOdd128(s_odd);
                const low_w: u8 = width - @as(u8, k);
                const low_m = widthMask128(low_w);
                const x_low = ((ct >> k) *% inv) & low_m;
                var rx = BvAbsVal.top(width);
                rx.known_one = x_low;
                rx.known_zero = (~x_low) & low_m;
                return try self.tightenNode(x_id, rx.normalize());
            }
            const dx = self.domains.items[x_id];
            const prod_check = @mulWithOverflow(dx.umax, cs);
            if (prod_check[1] == 0 and prod_check[0] <= m) {
                const new_lo_ov = @addWithOverflow(dt.umin, cs - 1);
                const new_lo = if (new_lo_ov[1] == 0) new_lo_ov[0] / cs else (dt.umin / cs) + 1;
                const new_hi = dt.umax / cs;
                if (new_lo > new_hi) return false;
                if (!(try self.tightenNode(x_id, BvAbsVal.fromUnsignedRange(width, new_lo, new_hi)))) return false;
            }
        }
        return true;
    }

    fn shaveDiseqConst(self: *BvPropSolver, target_id: NodeId, other_id: NodeId) Allocator.Error!bool {
        const c = self.domains.items[other_id].isConst() orelse return true;
        var dt = self.domains.items[target_id];
        if (!dt.contains(c)) return true;
        if (dt.umin == dt.umax and dt.umin == c) return false;
        const m = widthMask128(dt.width);
        if (dt.umin == c) {
            if (c == m) return false;
            dt.umin = c + 1;
        } else if (dt.umax == c) {
            if (c == 0) return false;
            dt.umax = c - 1;
        }
        const sc = sext128(c, dt.width);
        if (dt.smin == sc) {
            if (sc == signMax128(dt.width)) return false;
            dt.smin = sc + 1;
        } else if (dt.smax == sc) {
            if (sc == signMin128(dt.width)) return false;
            dt.smax = sc - 1;
        }
        if (dt.width == 1) {
            return try self.tightenNode(target_id, BvAbsVal.constant(1, c ^ 1));
        }
        return try self.tightenNode(target_id, dt.normalize());
    }

    fn refineUnsignedLt(self: *BvPropSolver, lhs: NodeId, rhs: NodeId, strict: bool) Allocator.Error!bool {
        if (strict and lhs == rhs) return false;
        const da = self.domains.items[lhs];
        const db = self.domains.items[rhs];
        const w = da.width;
        const m = widthMask128(w);
        if (strict) {
            if (db.umax == 0 or da.umin >= db.umax) return false;
            if (!(try self.tightenNode(lhs, BvAbsVal.fromUnsignedRange(w, da.umin, db.umax - 1)))) return false;
            const da2 = self.domains.items[lhs];
            if (da2.umin == m) return false;
            return try self.tightenNode(rhs, BvAbsVal.fromUnsignedRange(w, @max(db.umin, da2.umin + 1), db.umax));
        } else {
            if (da.umin > db.umax) return false;
            if (!(try self.tightenNode(lhs, BvAbsVal.fromUnsignedRange(w, da.umin, db.umax)))) return false;
            const da2 = self.domains.items[lhs];
            return try self.tightenNode(rhs, BvAbsVal.fromUnsignedRange(w, @max(db.umin, da2.umin), db.umax));
        }
    }

    fn refineSignedLt(self: *BvPropSolver, lhs: NodeId, rhs: NodeId, strict: bool) Allocator.Error!bool {
        if (strict and lhs == rhs) return false;
        const da = self.domains.items[lhs];
        const db = self.domains.items[rhs];
        const w = da.width;
        if (strict) {
            if (db.smax == signMin128(w) or da.smin >= db.smax) return false;
            if (!(try self.tightenNode(lhs, BvAbsVal.fromSignedRange(w, da.smin, db.smax - 1)))) return false;
            const da2 = self.domains.items[lhs];
            if (da2.smin == signMax128(w)) return false;
            return try self.tightenNode(rhs, BvAbsVal.fromSignedRange(w, @max(db.smin, da2.smin + 1), db.smax));
        } else {
            if (da.smin > db.smax) return false;
            if (!(try self.tightenNode(lhs, BvAbsVal.fromSignedRange(w, da.smin, db.smax)))) return false;
            const da2 = self.domains.items[lhs];
            return try self.tightenNode(rhs, BvAbsVal.fromSignedRange(w, @max(db.smin, da2.smin), db.smax));
        }
    }

    fn propagateLearnedLemmas(self: *BvPropSolver) Allocator.Error!bool {
        for (self.learned_lemmas.items) |lm| {
            var num_watch: usize = 0;
            var watch_lit: LearnedWordClause.Lit = undefined;
            var satisfied = false;
            for (lm.lits) |lit| {
                const d = self.domains.items[lit.node];
                if (d.empty) return false;
                if (d.umax < lit.forbid_lo or d.umin > lit.forbid_hi) {
                    satisfied = true;
                    break;
                }
                if (d.umin >= lit.forbid_lo and d.umax <= lit.forbid_hi) {
                    continue;
                }
                num_watch += 1;
                watch_lit = lit;
                if (num_watch > 1) break;
            }
            if (satisfied) continue;
            if (num_watch == 0) return false;
            if (num_watch == 1) {
                const d = self.domains.items[watch_lit.node];
                if (watch_lit.forbid_lo <= d.umin and watch_lit.forbid_hi < d.umax) {
                    if (!(try self.tightenNode(watch_lit.node, BvAbsVal.fromUnsignedRange(d.width, watch_lit.forbid_hi + 1, d.umax)))) return false;
                } else if (watch_lit.forbid_hi >= d.umax and watch_lit.forbid_lo > d.umin) {
                    if (!(try self.tightenNode(watch_lit.node, BvAbsVal.fromUnsignedRange(d.width, d.umin, watch_lit.forbid_lo - 1)))) return false;
                }
            }
        }
        return true;
    }

    /// Propagates `ModResidue` congruences (`x === rem (mod stride)`) + dynamic non-wrapping
    /// Euclidean `(q * C + r) /u S` and `(q * C + r) %u S` identities on `nid`!
    fn propagateModularNode(self: *BvPropSolver, nid: NodeId) Allocator.Error!bool {
        if (!self.enable_modular_congruence) return true;
        const nd = self.nodes.items[nid];
        const dom = self.domains.items[nid];
        if (dom.empty) return false;

        if (self.level_marks.items.len == 0) {
            const from_dom = ModResidue.fromAbsVal(dom);
            if (from_dom.modulus > 1) {
                if (!(try self.tightenResidue(nid, from_dom))) return false;
            }
        }

        switch (nd.op) {
            .const_ => {
                if (self.level_marks.items.len == 0) {
                    if (!(try self.tightenResidue(nid, ModResidue.constant(nd.width, nd.imm)))) return false;
                }
            },
            .add => {
                if (self.level_marks.items.len == 0) {
                    const fwd_r = ModResidue.evalAdd(
                        self.residues.items[nd.a],
                        self.residues.items[nd.b],
                        self.domains.items[nd.a],
                        self.domains.items[nd.b],
                    );
                    if (!(try self.tightenResidue(nid, fwd_r))) return false;
                }
            },
            .sub => {
                if (self.level_marks.items.len == 0) {
                    const fwd_r = ModResidue.evalSub(
                        self.residues.items[nd.a],
                        self.residues.items[nd.b],
                        self.domains.items[nd.a],
                        self.domains.items[nd.b],
                    );
                    if (!(try self.tightenResidue(nid, fwd_r))) return false;
                }
            },
            .mul => {
                const da = self.domains.items[nd.a];
                const db = self.domains.items[nd.b];
                if (self.level_marks.items.len == 0) {
                    if (db.isConst()) |cb| {
                        if (!(try self.tightenResidue(nid, ModResidue.evalMulConst(self.residues.items[nd.a], da, cb)))) return false;
                    } else if (da.isConst()) |ca| {
                        if (!(try self.tightenResidue(nid, ModResidue.evalMulConst(self.residues.items[nd.b], db, ca)))) return false;
                    }
                }
            },
            .shl => {
                const da = self.domains.items[nd.a];
                const db = self.domains.items[nd.b];
                if (self.level_marks.items.len == 0) {
                    if (db.isConst()) |sh| {
                        if (sh < nd.width) {
                            const c: u128 = @as(u128, 1) << @intCast(sh);
                            if (!(try self.tightenResidue(nid, ModResidue.evalMulConst(self.residues.items[nd.a], da, c)))) return false;
                        }
                    }
                }
            },
            .zext => {
                if (self.level_marks.items.len == 0) {
                    const ra = self.residues.items[nd.a];
                    if (ra.modulus > 1) {
                        if (!(try self.tightenResidue(nid, ModResidue.fromStride(nd.width, ra.modulus, ra.rem)))) return false;
                    }
                }
            },
            .udiv => {
                const m = widthMask128(nd.width);
                const db = self.domains.items[nd.b];
                if (db.isConst()) |cs| {
                    if (cs >= 2) {
                        if (self.matchConstMultiple(nd.a)) |mc| {
                            const dq = self.domains.items[mc.q];
                            if ((mc.scale % cs) == 0 and dq.umax <= m / mc.scale) {
                                const k = mc.scale / cs;
                                if (k == 1) {
                                    if (!(try self.tightenNode(nid, dq))) return false;
                                    if (!(try self.tightenNode(mc.q, self.domains.items[nid]))) return false;
                                } else {
                                    if (!(try self.tightenNode(nid, BvAbsVal.evalMul(dq, BvAbsVal.constant(nd.width, k))))) return false;
                                }
                            }
                        }
                        const na = self.nodes.items[nd.a];
                        if (na.op == .add) {
                            inline for (.{ .{ na.a, na.b }, .{ na.b, na.a } }) |pair| {
                                if (self.matchConstMultiple(pair[0])) |mc| {
                                    const dq = self.domains.items[mc.q];
                                    const dr = self.domains.items[pair[1]];
                                    if ((mc.scale % cs) == 0 and dr.umax < cs and dq.umax <= (m - dr.umax) / mc.scale) {
                                        const k = mc.scale / cs;
                                        if (k == 1) {
                                            if (!(try self.tightenNode(nid, dq))) return false;
                                            if (!(try self.tightenNode(mc.q, self.domains.items[nid]))) return false;
                                        } else {
                                            if (!(try self.tightenNode(nid, BvAbsVal.evalMul(dq, BvAbsVal.constant(nd.width, k))))) return false;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            },
            .urem => {
                const m = widthMask128(nd.width);
                const db = self.domains.items[nd.b];
                if (db.isConst()) |cs| {
                    if (cs >= 2) {
                        if (self.level_marks.items.len == 0) {
                            const ra = self.residues.items[nd.a];
                            if (!ra.empty and ra.modulus >= 2 and (ra.modulus % cs) == 0) {
                                if (!(try self.tightenNode(nid, BvAbsVal.constant(nd.width, ra.rem % cs)))) return false;
                            }
                        }
                        if (self.matchConstMultiple(nd.a)) |mc| {
                            const dq = self.domains.items[mc.q];
                            if ((mc.scale % cs) == 0 and dq.umax <= m / mc.scale) {
                                if (!(try self.tightenNode(nid, BvAbsVal.constant(nd.width, 0)))) return false;
                            }
                        }
                        const na = self.nodes.items[nd.a];
                        if (na.op == .add) {
                            inline for (.{ .{ na.a, na.b }, .{ na.b, na.a } }) |pair| {
                                if (self.matchConstMultiple(pair[0])) |mc| {
                                    const dq = self.domains.items[mc.q];
                                    const dr = self.domains.items[pair[1]];
                                    if ((mc.scale % cs) == 0 and dr.umax < cs and dq.umax <= (m - dr.umax) / mc.scale) {
                                        if (!(try self.tightenNode(nid, dr))) return false;
                                        if (!(try self.tightenNode(pair[1], self.domains.items[nid]))) return false;
                                    }
                                }
                            }
                        }
                    }
                }
            },
            .eq, .ne => {
                if (self.level_marks.items.len == 0) {
                    if (dom.isConst()) |cv| {
                        const want_eq = (nd.op == .eq and cv == 1) or (nd.op == .ne and cv == 0);
                        if (want_eq) {
                            const common_r = ModResidue.meet(self.residues.items[nd.a], self.residues.items[nd.b]);
                            if (common_r.empty) return false;
                            if (!(try self.tightenResidue(nd.a, common_r))) return false;
                            if (!(try self.tightenResidue(nd.b, common_r))) return false;
                        }
                    }
                }
            },
            else => {},
        }
        return true;
    }

    fn seedScopedSubtree(self: *BvPropSolver, id: NodeId) Allocator.Error!bool {
        if (id < self.propagated_nodes) return true;
        if (self.node_live.items[id]) return true;
        self.node_live.items[id] = true;
        try self.scope_live_nodes.append(self.allocator, id);

        const nd = self.nodes.items[id];
        switch (nd.op) {
            .const_, .var_ => {},
            .not_, .neg, .extract, .zext, .sext => {
                if (!(try self.seedScopedSubtree(nd.a))) return false;
            },
            .ite => {
                if (!(try self.seedScopedSubtree(nd.a))) return false;
                if (!(try self.seedScopedSubtree(nd.b))) return false;
                if (!(try self.seedScopedSubtree(nd.c))) return false;
            },
            else => {
                if (!(try self.seedScopedSubtree(nd.a))) return false;
                if (!(try self.seedScopedSubtree(nd.b))) return false;
            },
        }
        const fwd = self.evalForwardNode(id);
        if (!(try self.tightenNode(id, fwd))) return false;
        return try self.propagateModularNode(id);
    }

    fn clearDirtyWorklist(self: *BvPropSolver) void {
        for (self.dirty_queue.items) |qid| {
            if (qid < self.dirty_in_queue.items.len) self.dirty_in_queue.items[qid] = false;
        }
        self.dirty_queue.clearRetainingCapacity();
    }

    /// Event-driven `O(delta)` worklist propagation for incremental `push()` / `pop()` queries!
    fn propagateDeltaWorklist(self: *BvPropSolver, max_rounds: usize) Allocator.Error!bool {
        const n_nodes = self.nodes.items.len;
        if (self.dirty_in_queue.items.len < n_nodes) {
            try self.dirty_in_queue.appendNTimes(self.allocator, false, n_nodes - self.dirty_in_queue.items.len);
        }
        if (self.node_live.items.len < n_nodes) {
            try self.node_live.appendNTimes(self.allocator, false, n_nodes - self.node_live.items.len);
        }
        self.clearDirtyWorklist();
        self.track_dirty_worklist = true;
        defer {
            self.track_dirty_worklist = false;
            self.clearDirtyWorklist();
        }

        const start_a = self.propagated_assertions;
        var has_new_eq = false;
        for (self.assertions.items[start_a..]) |aid| {
            if (!(try self.seedScopedSubtree(aid))) return false;
            if (self.nodes.items[aid].op == .eq) has_new_eq = true;
            if (!(try self.tightenNode(aid, BvAbsVal.constant(1, 1)))) return false;
            try self.enqueueDirty(aid);
        }

        const step_cap: usize = @max(@as(usize, 256), max_rounds * 64);
        var steps: usize = 0;
        var head: usize = 0;
        while (head < self.dirty_queue.items.len and steps < step_cap) : (steps += 1) {
            const nid = self.dirty_queue.items[head];
            head += 1;
            self.dirty_in_queue.items[nid] = false;

            const fwd = self.evalForwardNode(nid);
            if (!(try self.tightenNode(nid, fwd))) return false;
            if (!(try self.propagateModularNode(nid))) return false;
            if (!(try self.refineBackwardNode(nid))) return false;
        }
        self.dirty_queue.clearRetainingCapacity();

        if (has_new_eq and self.enable_modular_congruence) {
            if (!(try word_bv_opt.propagate2AdicLinearEqualities(self.allocator, self, self.assertions.items))) return false;
            // Drain any tightenings produced by 2-adic elimination:
            var h2: usize = 0;
            while (h2 < self.dirty_queue.items.len and steps < step_cap) : (steps += 1) {
                const nid = self.dirty_queue.items[h2];
                h2 += 1;
                self.dirty_in_queue.items[nid] = false;
                const fwd = self.evalForwardNode(nid);
                if (!(try self.tightenNode(nid, fwd))) return false;
                if (!(try self.propagateModularNode(nid))) return false;
                if (!(try self.refineBackwardNode(nid))) return false;
            }
            self.dirty_queue.clearRetainingCapacity();
        }

        if (!(try self.propagateLearnedLemmas())) return false;
        self.propagated_assertions = self.assertions.items.len;
        self.propagated_lemmas = self.learned_lemmas.items.len;
        self.dirty_root_domains = false;
        return true;
    }

    pub fn propagateFixpoint(self: *BvPropSolver, max_rounds: usize) Allocator.Error!bool {
        const at_root = (self.level_marks.items.len == 0);
        if (at_root and self.enable_incremental_scope) {
            if (self.root_unsat) return false;
            if (self.propagated_lemmas < self.learned_lemmas.items.len) {
                if (!(try self.propagateLearnedLemmas())) {
                    self.root_unsat = true;
                    return false;
                }
                self.propagated_lemmas = self.learned_lemmas.items.len;
            }
            if (self.propagated_assertions == self.assertions.items.len and !self.dirty_root_domains) {
                return true;
            }
            if (self.propagated_assertions > 0 and self.propagated_assertions <= self.assertions.items.len and
                !self.dirty_root_domains and self.scopeDepth() > 0)
            {
                const ok = try self.propagateDeltaWorklist(max_rounds);
                if (!ok) self.root_unsat = true;
                return ok;
            }
        }

        for (self.assertions.items) |aid| {
            if (!(try self.tightenNode(aid, BvAbsVal.constant(1, 1)))) return false;
        }
        const n_nodes = self.nodes.items.len;
        var round: usize = 0;
        while (round < max_rounds) : (round += 1) {
            const prev_props = self.stats.propagations;
            for (0..n_nodes) |idx| {
                const nid: NodeId = @intCast(idx);
                const fwd = self.evalForwardNode(nid);
                if (!(try self.tightenNode(nid, fwd))) return false;
                if (!(try self.propagateModularNode(nid))) return false;
            }
            var rev: usize = n_nodes;
            while (rev > 0) {
                rev -= 1;
                if (!(try self.refineBackwardNode(@intCast(rev)))) return false;
                if (!(try self.propagateModularNode(@intCast(rev)))) return false;
            }
            if (at_root and round == 0 and self.enable_modular_congruence) {
                if (!(try word_bv_opt.propagate2AdicLinearEqualities(self.allocator, self, self.assertions.items))) {
                    if (self.enable_incremental_scope) self.root_unsat = true;
                    return false;
                }
            }
            if (!(try self.propagateLearnedLemmas())) return false;
            if (self.stats.propagations == prev_props) break;
        }

        if (at_root and self.enable_incremental_scope) {
            if (self.scopeDepth() == 0) {
                if (self.node_live.items.len < n_nodes) {
                    try self.node_live.appendNTimes(self.allocator, true, n_nodes - self.node_live.items.len);
                }
                @memset(self.node_live.items[0..n_nodes], true);
                self.propagated_nodes = n_nodes;
            }
            self.propagated_assertions = self.assertions.items.len;
            self.propagated_lemmas = self.learned_lemmas.items.len;
            self.dirty_root_domains = false;
        }
        return true;
    }

    pub fn evalNodeZeroAlloc(self: *const BvPropSolver, var_vals: []const u128, node_id: NodeId) u128 {
        const nd = self.nodes.items[node_id];
        const m = widthMask128(nd.width);
        if (nd.op == .const_) return nd.imm & m;
        if (nd.op == .var_) {
            for (self.var_nodes.items, 0..) |vid, idx| {
                if (vid == node_id) return (if (idx < var_vals.len) var_vals[idx] else 0) & m;
            }
            return 0;
        }
        const va = self.evalNodeZeroAlloc(var_vals, nd.a);
        const vb = if (nd.op == .not_ or nd.op == .neg or nd.op == .extract or nd.op == .zext or nd.op == .sext)
            0
        else
            self.evalNodeZeroAlloc(var_vals, nd.b);
        return switch (nd.op) {
            .const_, .var_ => unreachable,
            .not_ => (~va) & m,
            .neg => (0 -% va) & m,
            .and_ => (va & vb) & m,
            .or_ => (va | vb) & m,
            .xor => (va ^ vb) & m,
            .add => (va +% vb) & m,
            .sub => (va -% vb) & m,
            .mul => (va *% vb) & m,
            .udiv => if (vb == 0) m else (va / vb) & m,
            .urem => if (vb == 0) va & m else (va % vb) & m,
            .sdiv => sdivConst128(nd.width, va, vb),
            .srem => sremConst128(nd.width, va, vb),
            .shl => if (vb >= nd.width) 0 else (va << @intCast(vb)) & m,
            .lshr => if (vb >= nd.width) 0 else (va >> @intCast(vb)) & m,
            .ashr => blk: {
                const sa = sext128(va, nd.width);
                if (vb >= nd.width) break :blk if (sa < 0) m else 0;
                break :blk fromSigned128(sa >> @intCast(vb), nd.width);
            },
            .concat => ((va << @intCast(self.widthOf(nd.b))) | vb) & m,
            .extract => (va >> @intCast(nd.c & 0xff)) & m,
            .zext => va & m,
            .sext => fromSigned128(sext128(va, self.widthOf(nd.a)), nd.width),
            .ite => if (va == 1) vb else self.evalNodeZeroAlloc(var_vals, nd.c),
            .eq => if (va == vb) 1 else 0,
            .ne => if (va != vb) 1 else 0,
            .ult => if (va < vb) 1 else 0,
            .ule => if (va <= vb) 1 else 0,
            .slt => if (sext128(va, self.widthOf(nd.a)) < sext128(vb, self.widthOf(nd.b))) 1 else 0,
            .sle => if (sext128(va, self.widthOf(nd.a)) <= sext128(vb, self.widthOf(nd.b))) 1 else 0,
        };
    }

    pub fn evalNodeWithVarAssignment(self: *const BvPropSolver, allocator: Allocator, var_vals: []const u128, node_id: NodeId) Allocator.Error!u128 {
        const vals = try allocator.alloc(u128, self.nodes.items.len);
        defer allocator.free(vals);
        @memset(vals, 0);
        for (self.var_nodes.items, 0..) |vid, idx| {
            if (idx < var_vals.len) vals[vid] = var_vals[idx];
        }
        self.evalConcreteAll(vals);
        return vals[node_id];
    }

    fn evalConcreteAll(self: *const BvPropSolver, vals: []u128) void {
        for (self.nodes.items, 0..) |nd, idx| {
            const m = widthMask128(nd.width);
            const va = vals[nd.a];
            const vb = vals[nd.b];
            vals[idx] = switch (nd.op) {
                .const_ => nd.imm & m,
                .var_ => vals[idx] & m,
                .not_ => (~va) & m,
                .neg => (0 -% va) & m,
                .and_ => (va & vb) & m,
                .or_ => (va | vb) & m,
                .xor => (va ^ vb) & m,
                .add => (va +% vb) & m,
                .sub => (va -% vb) & m,
                .mul => (va *% vb) & m,
                .udiv => if (vb == 0) m else (va / vb) & m,
                .urem => if (vb == 0) va & m else (va % vb) & m,
                .sdiv => sdivConst128(nd.width, va, vb),
                .srem => sremConst128(nd.width, va, vb),
                .shl => if (vb >= nd.width) 0 else (va << @intCast(vb)) & m,
                .lshr => if (vb >= nd.width) 0 else (va >> @intCast(vb)) & m,
                .ashr => blk: {
                    const sa = sext128(va, nd.width);
                    if (vb >= nd.width) break :blk if (sa < 0) m else 0;
                    break :blk fromSigned128(sa >> @intCast(vb), nd.width);
                },
                .concat => blk: {
                    const wl = self.widthOf(nd.b);
                    break :blk ((va << @intCast(wl)) | vb) & m;
                },
                .extract => blk: {
                    const lo: u7 = @intCast(nd.c & 0xff);
                    break :blk (va >> lo) & m;
                },
                .zext => va & m,
                .sext => fromSigned128(sext128(va, self.widthOf(nd.a)), nd.width),
                .ite => if (va == 1) vb else vals[nd.c],
                .eq => if (va == vb) 1 else 0,
                .ne => if (va != vb) 1 else 0,
                .ult => if (va < vb) 1 else 0,
                .ule => if (va <= vb) 1 else 0,
                .slt => if (sext128(va, self.widthOf(nd.a)) < sext128(vb, self.widthOf(nd.b))) 1 else 0,
                .sle => if (sext128(va, self.widthOf(nd.a)) <= sext128(vb, self.widthOf(nd.b))) 1 else 0,
            };
        }
    }

    fn allAssertionsSat(self: *const BvPropSolver, vals: []const u128) bool {
        for (self.assertions.items) |aid| {
            if (vals[aid] != 1) return false;
        }
        return true;
    }

    fn pickTargetForChild(
        self: *const BvPropSolver,
        nd: PropNode,
        target: u128,
        vals: []const u128,
        rng: *FastRng128,
    ) ?struct { child: NodeId, child_target: u128 } {
        const da = self.domains.items[nd.a];
        const db = self.domains.items[nd.b];
        const a_fixed = da.isConst() != null;
        const b_fixed = db.isConst() != null;
        const va = vals[nd.a];
        const vb = vals[nd.b];
        const free_bits = rng.next128();

        switch (nd.op) {
            .const_, .var_ => return null,
            .not_ => return .{ .child = nd.a, .child_target = (~target) & widthMask128(nd.width) },
            .neg => return .{ .child = nd.a, .child_target = (0 -% target) & widthMask128(nd.width) },
            .add => {
                const choose_a = if (a_fixed and b_fixed) return null else if (b_fixed) true else if (a_fixed) false else (rng.next64() & 1) == 0;
                return if (choose_a)
                    .{ .child = nd.a, .child_target = Invertibility.invertAdd(nd.width, vb, target) }
                else
                    .{ .child = nd.b, .child_target = Invertibility.invertAdd(nd.width, va, target) };
            },
            .sub => {
                const choose_a = if (a_fixed and b_fixed) return null else if (b_fixed) true else if (a_fixed) false else (rng.next64() & 1) == 0;
                return if (choose_a)
                    .{ .child = nd.a, .child_target = Invertibility.invertSubLeft(nd.width, vb, target) }
                else
                    .{ .child = nd.b, .child_target = Invertibility.invertSubRight(nd.width, va, target) };
            },
            .xor => {
                const choose_a = if (a_fixed and b_fixed) return null else if (b_fixed) true else if (a_fixed) false else (rng.next64() & 1) == 0;
                return if (choose_a)
                    .{ .child = nd.a, .child_target = Invertibility.invertXor(nd.width, vb, target) }
                else
                    .{ .child = nd.b, .child_target = Invertibility.invertXor(nd.width, va, target) };
            },
            .and_ => {
                if (!a_fixed) {
                    if (Invertibility.invertAnd(nd.width, vb, target, va ^ free_bits)) |inv_a| {
                        if (b_fixed or (rng.next64() & 1) == 0) return .{ .child = nd.a, .child_target = inv_a };
                    }
                }
                if (!b_fixed) {
                    if (Invertibility.invertAnd(nd.width, va, target, vb ^ free_bits)) |inv_b| {
                        return .{ .child = nd.b, .child_target = inv_b };
                    }
                }
                return if (!a_fixed) .{ .child = nd.a, .child_target = target } else if (!b_fixed) .{ .child = nd.b, .child_target = target } else null;
            },
            .or_ => {
                if (!a_fixed) {
                    if (Invertibility.invertOr(nd.width, vb, target, va ^ free_bits)) |inv_a| {
                        if (b_fixed or (rng.next64() & 1) == 0) return .{ .child = nd.a, .child_target = inv_a };
                    }
                }
                if (!b_fixed) {
                    if (Invertibility.invertOr(nd.width, va, target, vb ^ free_bits)) |inv_b| {
                        return .{ .child = nd.b, .child_target = inv_b };
                    }
                }
                return if (!a_fixed) .{ .child = nd.a, .child_target = target } else if (!b_fixed) .{ .child = nd.b, .child_target = target } else null;
            },
            .mul => {
                if (!a_fixed) {
                    if (Invertibility.invertMul(nd.width, vb, target, free_bits)) |inv_a| {
                        if (b_fixed or (rng.next64() & 1) == 0) return .{ .child = nd.a, .child_target = inv_a };
                    }
                }
                if (!b_fixed) {
                    if (Invertibility.invertMul(nd.width, va, target, free_bits)) |inv_b| {
                        return .{ .child = nd.b, .child_target = inv_b };
                    }
                }
                return null;
            },
            .udiv => {
                if (!a_fixed) {
                    if (Invertibility.invertUdivLeft(nd.width, vb, target, free_bits)) |inv_a| {
                        if (b_fixed or (rng.next64() & 1) == 0) return .{ .child = nd.a, .child_target = inv_a };
                    }
                }
                if (!b_fixed) {
                    if (Invertibility.invertUdivRight(nd.width, va, target)) |inv_b| {
                        return .{ .child = nd.b, .child_target = inv_b };
                    }
                }
                return null;
            },
            .urem => {
                if (!a_fixed) {
                    if (Invertibility.invertUremLeft(nd.width, vb, target, free_bits)) |inv_a| {
                        if (b_fixed or (rng.next64() & 1) == 0) return .{ .child = nd.a, .child_target = inv_a };
                    }
                }
                if (!b_fixed) {
                    if (Invertibility.invertUremRight(nd.width, va, target)) |inv_b| {
                        return .{ .child = nd.b, .child_target = inv_b };
                    }
                }
                return null;
            },
            .sdiv => {
                if (!a_fixed) {
                    if (Invertibility.invertSdivLeft(nd.width, vb, target, free_bits)) |inv_a| {
                        return .{ .child = nd.a, .child_target = inv_a };
                    }
                }
                return null;
            },
            .srem => {
                if (!a_fixed) {
                    if (Invertibility.invertSremLeft(nd.width, vb, target)) |inv_a| {
                        return .{ .child = nd.a, .child_target = inv_a };
                    }
                }
                return null;
            },
            .shl => {
                if (!a_fixed) {
                    if (Invertibility.invertShlLeft(nd.width, vb, target, free_bits)) |inv_a| {
                        return .{ .child = nd.a, .child_target = inv_a };
                    }
                }
                if (!b_fixed and va != 0) {
                    for (0..nd.width) |sh| {
                        if (((va << @intCast(sh)) & widthMask128(nd.width)) == target) {
                            return .{ .child = nd.b, .child_target = sh };
                        }
                    }
                }
                return null;
            },
            .lshr => {
                if (!a_fixed) {
                    if (Invertibility.invertLshrLeft(nd.width, vb, target, va)) |inv_a| {
                        return .{ .child = nd.a, .child_target = inv_a };
                    }
                }
                if (!b_fixed and va != 0) {
                    for (0..nd.width) |sh| {
                        if ((va >> @intCast(sh)) == target) {
                            return .{ .child = nd.b, .child_target = sh };
                        }
                    }
                }
                return null;
            },
            .ashr => {
                if (!a_fixed) {
                    if (Invertibility.invertAshrLeft(nd.width, vb, target, va)) |inv_a| {
                        return .{ .child = nd.a, .child_target = inv_a };
                    }
                }
                return null;
            },
            .concat => {
                const wl = self.widthOf(nd.b);
                const t_hi = target >> @intCast(wl);
                const t_lo = target & widthMask128(wl);
                if (!a_fixed and va != t_hi and (b_fixed or vb == t_lo or (rng.next64() & 1) == 0)) {
                    return .{ .child = nd.a, .child_target = t_hi };
                }
                if (!b_fixed) return .{ .child = nd.b, .child_target = t_lo };
                if (!a_fixed) return .{ .child = nd.a, .child_target = t_hi };
                return null;
            },
            .extract => {
                if (a_fixed) return null;
                const hi: u8 = @intCast(nd.c >> 8);
                const lo: u8 = @intCast(nd.c & 0xff);
                const slice_m = widthMask128(hi - lo + 1) << @intCast(lo);
                const new_a = (va & ~slice_m) | ((target << @intCast(lo)) & slice_m);
                return .{ .child = nd.a, .child_target = new_a & widthMask128(self.widthOf(nd.a)) };
            },
            .zext, .sext => {
                if (a_fixed) return null;
                const wa = self.widthOf(nd.a);
                return .{ .child = nd.a, .child_target = target & widthMask128(wa) };
            },
            .ite => {
                if (va == 1 and !b_fixed) return .{ .child = nd.b, .child_target = target };
                if (va == 0 and self.domains.items[nd.c].isConst() == null) return .{ .child = nd.c, .child_target = target };
                if (!a_fixed) return .{ .child = nd.a, .child_target = va ^ 1 };
                return null;
            },
            .eq, .ne => {
                const want_eq = (nd.op == .eq and target == 1) or (nd.op == .ne and target == 0);
                if (want_eq) {
                    if (!a_fixed and (b_fixed or (rng.next64() & 1) == 0)) return .{ .child = nd.a, .child_target = vb };
                    if (!b_fixed) return .{ .child = nd.b, .child_target = va };
                } else {
                    const w = self.widthOf(nd.a);
                    if (!a_fixed and (b_fixed or (rng.next64() & 1) == 0)) return .{ .child = nd.a, .child_target = (vb +% 1) & widthMask128(w) };
                    if (!b_fixed) return .{ .child = nd.b, .child_target = (va +% 1) & widthMask128(w) };
                }
                return null;
            },
            .ult, .ule => {
                const w = self.widthOf(nd.a);
                const m = widthMask128(w);
                const want_lt = (nd.op == .ult and target == 1);
                const want_le = (nd.op == .ule and target == 1);
                if (want_lt or want_le) {
                    if (!a_fixed and (!want_lt or vb > 0) and (b_fixed or (rng.next64() & 1) == 0)) {
                        const cap = if (want_lt) vb - 1 else vb;
                        return .{ .child = nd.a, .child_target = @min(da.projectValue(free_bits), cap) };
                    }
                    if (!b_fixed and (!want_lt or va < m)) {
                        const flr = if (want_lt) va + 1 else va;
                        return .{ .child = nd.b, .child_target = @max(db.projectValue(free_bits), flr) };
                    }
                } else {
                    const strict_rev = (nd.op == .ule);
                    if (!a_fixed and (!strict_rev or vb < m) and (b_fixed or (rng.next64() & 1) == 0)) {
                        const flr = if (strict_rev) vb + 1 else vb;
                        return .{ .child = nd.a, .child_target = @max(da.projectValue(free_bits), flr) };
                    }
                    if (!b_fixed and (!strict_rev or va > 0)) {
                        const cap = if (strict_rev) va - 1 else va;
                        return .{ .child = nd.b, .child_target = @min(db.projectValue(free_bits), cap) };
                    }
                }
                return null;
            },
            .slt, .sle => {
                const w = self.widthOf(nd.a);
                const sb = sext128(vb, w);
                const sa = sext128(va, w);
                const want_lt = (nd.op == .slt and target == 1);
                const want_le = (nd.op == .sle and target == 1);
                if (want_lt or want_le) {
                    if (!a_fixed and (!want_lt or sb > signMin128(w)) and (b_fixed or (rng.next64() & 1) == 0)) {
                        const cap = if (want_lt) sb - 1 else sb;
                        return .{ .child = nd.a, .child_target = fromSigned128(@max(da.smin, @min(da.smax, cap)), w) };
                    }
                    if (!b_fixed and (!want_lt or sa < signMax128(w))) {
                        const flr = if (want_lt) sa + 1 else sa;
                        return .{ .child = nd.b, .child_target = fromSigned128(@max(db.smin, @min(db.smax, flr)), w) };
                    }
                }
                return null;
            },
        }
    }

    fn tryPropWitness128(self: *BvPropSolver, vals: []u128, max_steps: usize, seed: u64) bool {
        var rng = FastRng128.init(seed);
        for (self.var_nodes.items, 0..) |vid, idx| {
            const dom = self.domains.items[vid];
            if (dom.empty) return false;
            const raw_seed: u128 = if (seed == 0)
                dom.umin
            else if (seed == 1)
                dom.umax
            else
                rng.next128() ^ @as(u128, idx);
            vals[vid] = dom.projectValue(raw_seed);
        }
        self.evalConcreteAll(vals);
        if (self.allAssertionsSat(vals)) return true;

        var unsat_buf: [64]NodeId = undefined;
        var step: usize = 0;
        while (step < max_steps) : (step += 1) {
            self.stats.sls_steps += 1;
            var n_unsat: usize = 0;
            for (self.assertions.items) |aid| {
                if (vals[aid] != 1) {
                    if (n_unsat < unsat_buf.len) {
                        unsat_buf[n_unsat] = aid;
                        n_unsat += 1;
                    }
                }
            }
            if (n_unsat == 0) return true;

            if (step > 0 and (step & 255) == 0) {
                if (self.var_nodes.items.len > 0) {
                    const rvid = self.var_nodes.items[rng.nextBounded(self.var_nodes.items.len)];
                    vals[rvid] = self.domains.items[rvid].projectValue(rng.next128());
                    self.evalConcreteAll(vals);
                    if (self.allAssertionsSat(vals)) return true;
                }
            }

            var cur: NodeId = unsat_buf[rng.nextBounded(n_unsat)];
            var target: u128 = 1;
            var depth: usize = 0;
            var mutated = false;
            while (depth < 64) : (depth += 1) {
                const nd = self.nodes.items[cur];
                if (nd.op == .var_) {
                    vals[cur] = self.domains.items[cur].projectValue(target);
                    mutated = true;
                    break;
                }
                if (self.pickTargetForChild(nd, target, vals, &rng)) |nx| {
                    cur = nx.child;
                    target = nx.child_target;
                } else break;
            }
            if (!mutated and self.var_nodes.items.len > 0) {
                const rvid = self.var_nodes.items[rng.nextBounded(self.var_nodes.items.len)];
                const bit: u7 = @intCast(rng.nextBounded(self.widthOf(rvid)));
                vals[rvid] = self.domains.items[rvid].projectValue(vals[rvid] ^ (@as(u128, 1) << bit));
            }
            self.evalConcreteAll(vals);
            if (self.allAssertionsSat(vals)) return true;
        }
        return false;
    }

    fn extractModelSlice(self: *const BvPropSolver, vals: []const u128) Allocator.Error![]u128 {
        const out = try self.allocator.alloc(u128, self.var_nodes.items.len);
        for (self.var_nodes.items, 0..) |vid, idx| {
            out[idx] = vals[vid] & widthMask128(self.widthOf(vid));
        }
        return out;
    }

    fn chooseBranchVar(self: *const BvPropSolver, live_nodes: ?[]const bool) ?NodeId {
        var best_var: ?NodeId = null;
        var best_span: u128 = std.math.maxInt(u128);
        for (self.var_nodes.items) |vid| {
            if (live_nodes) |lv| {
                if (!lv[vid]) continue;
            }
            const d = self.domains.items[vid];
            if (d.umin < d.umax) {
                const span = d.umax - d.umin;
                if (best_var == null or span < best_span) {
                    best_var = vid;
                    best_span = span;
                }
            }
        }
        return best_var;
    }

    /// Computes the live assertion cone (`live_out`: excluding assertions already universally entailed `[1, 1]`
    /// on the root domain box!) and connected components (`parent`) over live nodes!
    fn buildLiveConeAndComponents(self: *const BvPropSolver, live_out: []bool) Allocator.Error![]u32 {
        const n = self.nodes.items.len;
        const parent = try self.allocator.alloc(u32, n);
        errdefer self.allocator.free(parent);
        for (0..n) |i| parent[i] = @intCast(i);

        if (!self.enable_backjumping) {
            @memset(live_out, true);
            @memset(parent, 0);
            return parent;
        }

        // Bottom-up box evaluation `box_abs` purely from root variable domains `D_root(vars)`!
        const box_abs = try self.allocator.alloc(BvAbsVal, n);
        defer self.allocator.free(box_abs);
        for (0..n) |idx| {
            const nid: NodeId = @intCast(idx);
            box_abs[idx] = if (self.nodes.items[idx].op == .var_)
                self.domains.items[idx]
            else
                self.evalForwardNodeOnSlice(nid, box_abs);
        }

        @memset(live_out, false);
        var stack: std.ArrayList(NodeId) = .empty;
        defer stack.deinit(self.allocator);

        for (self.assertions.items) |aid| {
            const fwd = box_abs[aid];
            // Monotonicity of `BvAbsVal`: if bottom-up `box_abs[aid]` is `[1, 1]` across the entire
            // root variable box, `aid` evaluates to `1` for EVERY concrete point inside the root box!
            if (!fwd.empty and fwd.umin == 1 and fwd.umax == 1) continue;
            if (!live_out[aid]) {
                live_out[aid] = true;
                try stack.append(self.allocator, aid);
            }
        }

        while (stack.pop()) |uid| {
            const nd = self.nodes.items[uid];
            switch (nd.op) {
                .const_, .var_ => {},
                .not_, .neg, .extract, .zext, .sext => {
                    if (!live_out[nd.a]) {
                        live_out[nd.a] = true;
                        try stack.append(self.allocator, nd.a);
                    }
                },
                .ite => {
                    for ([3]NodeId{ nd.a, nd.b, nd.c }) |ch| {
                        if (!live_out[ch]) {
                            live_out[ch] = true;
                            try stack.append(self.allocator, ch);
                        }
                    }
                },
                else => {
                    for ([2]NodeId{ nd.a, nd.b }) |ch| {
                        if (!live_out[ch]) {
                            live_out[ch] = true;
                            try stack.append(self.allocator, ch);
                        }
                    }
                },
            }
        }

        const findRoot = struct {
            fn find(p: []u32, x_in: u32) u32 {
                var x = x_in;
                while (p[x] != x) {
                    p[x] = p[p[x]];
                    x = p[x];
                }
                return x;
            }
            fn unite(p: []u32, a: u32, b: u32) void {
                const ra = find(p, a);
                const rb = find(p, b);
                if (ra != rb) p[rb] = ra;
            }
        };

        for (self.nodes.items, 0..) |nd, idx| {
            if (!live_out[idx]) continue;
            const u: u32 = @intCast(idx);
            switch (nd.op) {
                .const_, .var_ => {},
                .not_, .neg, .extract, .zext, .sext => findRoot.unite(parent, u, nd.a),
                .ite => {
                    findRoot.unite(parent, u, nd.a);
                    findRoot.unite(parent, u, nd.b);
                    findRoot.unite(parent, u, nd.c);
                },
                else => {
                    findRoot.unite(parent, u, nd.a);
                    findRoot.unite(parent, u, nd.b);
                },
            }
        }
        for (0..n) |i| _ = findRoot.find(parent, @intCast(i));
        return parent;
    }

    /// Minimizes `active_decisions` into a small conflict core (`core_out`) and returns the highest
    /// ancestor stack index `< active_decisions.len - 1` appearing in the minimized core (or `null` if unit!).
    fn minimizeAndRecordConflict(
        self: *BvPropSolver,
        active_decisions: []const DecisionBranch,
        comp_of: []const u32,
    ) Allocator.Error!?usize {
        if (active_decisions.len == 0) return null;
        const last_idx = active_decisions.len - 1;
        const last_br = active_decisions[last_idx];
        const target_comp = comp_of[last_br.node];

        var keep = try self.allocator.alloc(bool, active_decisions.len);
        defer self.allocator.free(keep);
        var kept_count: usize = 0;
        for (active_decisions, 0..) |br, idx| {
            if (idx == last_idx or comp_of[br.node] == target_comp) {
                keep[idx] = true;
                kept_count += 1;
            } else {
                keep[idx] = false;
            }
        }

        // QuickXplain greedy elimination of irrelevant ancestor decisions when depth <= 16:
        if (kept_count >= 2 and active_decisions.len <= 16) {
            self.backtrackToLevel(0);
            try self.pushDecisionLevel();
            // Widen `last_br` to prefix `[0, hi]` or suffix `[lo, mask]` if it still conflicts,
            // making the learned bound independent of intermediate tightenings on `last_br.node`!
            var eff_last = last_br;
            {
                const w = self.widthOf(last_br.node);
                const m = widthMask128(w);
                if (last_br.lo > 0 and last_br.hi < m) {
                    // Check if `[0, hi]` alone (with kept ancestors) still conflicts:
                    self.backtrackToLevel(0);
                    try self.pushDecisionLevel();
                    var still_conf = false;
                    for (active_decisions[0..last_idx], 0..) |br, k| {
                        if (!keep[k]) continue;
                        if (!(try self.tightenNode(br.node, BvAbsVal.fromUnsignedRange(self.widthOf(br.node), br.lo, br.hi)))) {
                            still_conf = true;
                            break;
                        }
                    }
                    if (!still_conf) {
                        still_conf = !((try self.tightenNode(last_br.node, BvAbsVal.fromUnsignedRange(w, 0, last_br.hi))) and
                            (try self.propagateFixpoint(8)));
                    }
                    if (still_conf) eff_last.lo = 0;
                }
            }

            var probe_idx: usize = 0;
            while (probe_idx < last_idx) : (probe_idx += 1) {
                if (!keep[probe_idx]) continue;
                keep[probe_idx] = false;
                self.backtrackToLevel(0);
                try self.pushDecisionLevel();
                var conflicted = false;
                for (active_decisions[0..last_idx], 0..) |br, k| {
                    if (!keep[k]) continue;
                    if (!(try self.tightenNode(br.node, BvAbsVal.fromUnsignedRange(self.widthOf(br.node), br.lo, br.hi)))) {
                        conflicted = true;
                        break;
                    }
                }
                if (!conflicted) {
                    const lw = self.widthOf(eff_last.node);
                    conflicted = !((try self.tightenNode(eff_last.node, BvAbsVal.fromUnsignedRange(lw, eff_last.lo, eff_last.hi))) and
                        (try self.propagateFixpoint(8)));
                }
                if (!conflicted) {
                    keep[probe_idx] = true; // Needed for conflict!
                } else {
                    kept_count -= 1;
                }
            }
            self.backtrackToLevel(0);

            if (self.learned_lemmas.items.len < 512) {
                const lits = try self.allocator.alloc(LearnedWordClause.Lit, kept_count);
                errdefer self.allocator.free(lits);
                var out_i: usize = 0;
                var max_anc: ?usize = null;
                for (active_decisions, 0..) |br, idx| {
                    if (!keep[idx]) continue;
                    const use_br = if (idx == last_idx) eff_last else br;
                    if (idx < last_idx) max_anc = idx;
                    lits[out_i] = .{
                        .node = use_br.node,
                        .forbid_lo = use_br.lo,
                        .forbid_hi = use_br.hi,
                    };
                    out_i += 1;
                }
                try self.learned_lemmas.append(self.allocator, .{ .lits = lits });
                self.stats.learned_lemmas += 1;
                return max_anc;
            }
        }

        // Fast fallback using connected-component core `keep`:
        var max_anc: ?usize = null;
        for (0..last_idx) |idx| {
            if (keep[idx]) max_anc = idx;
        }
        if (self.learned_lemmas.items.len < 512) {
            const lits = try self.allocator.alloc(LearnedWordClause.Lit, kept_count);
            errdefer self.allocator.free(lits);
            var out_i: usize = 0;
            for (active_decisions, 0..) |br, idx| {
                if (!keep[idx]) continue;
                lits[out_i] = .{
                    .node = br.node,
                    .forbid_lo = br.lo,
                    .forbid_hi = br.hi,
                };
                out_i += 1;
            }
            try self.learned_lemmas.append(self.allocator, .{ .lits = lits });
            self.stats.learned_lemmas += 1;
        }
        return max_anc;
    }

    pub fn solveAssuming(self: *BvPropSolver, assumptions: []const NodeId) BvPropError!BvPropResult {
        try self.push();
        defer self.pop();
        for (assumptions) |pred| try self.assertTrue(pred);
        return self.solve();
    }

    pub fn solve(self: *BvPropSolver) Allocator.Error!BvPropResult {
        return self.solveWithBudget(4096, 512);
    }

    /// Synthesizes a `ProofChecker`-verifiable `LMPRF005` / `Alethe` `OwnedProofBundle`
    /// for an `UNSAT` word-level `1..128`-bit `BvPropSolver` assertion set!
    pub fn buildProof(self: *const BvPropSolver, allocator: Allocator) Allocator.Error!?proof_io.OwnedProofBundle {
        return word_bv_opt.buildBvPropProof(allocator, self, self.assertions.items);
    }

    pub fn solveWithBudget(self: *BvPropSolver, sls_budget: usize, max_conflicts: u64) Allocator.Error!BvPropResult {
        self.backtrackToLevel(0);
        if (self.nodes.items.len == 0 or self.assertions.items.len == 0) {
            const zeros = try self.allocator.alloc(u128, self.var_nodes.items.len);
            @memset(zeros, 0);
            return .{ .sat = zeros };
        }

        if (!(try self.propagateFixpoint(32))) {
            self.stats.conflicts += 1;
            return .unsat;
        }

        const vals = try self.allocator.alloc(u128, self.nodes.items.len);
        defer self.allocator.free(vals);
        @memset(vals, 0);

        const init_restarts: usize = if (sls_budget >= 512) 4 else 1;
        const per_restart = @max(32, sls_budget / init_restarts);
        for (0..init_restarts) |r_idx| {
            if (self.tryPropWitness128(vals, per_restart, r_idx)) {
                return .{ .sat = try self.extractModelSlice(vals) };
            }
        }

        const live_nodes = try self.allocator.alloc(bool, self.nodes.items.len);
        defer self.allocator.free(live_nodes);
        const comp_of = try self.buildLiveConeAndComponents(live_nodes);
        defer self.allocator.free(comp_of);

        const Frame = struct {
            node: NodeId,
            orig_lo: u128,
            mid: u128,
            orig_hi: u128,
            left_max_anc: ?usize = null,
            tried_right: bool,
        };
        var stack: std.ArrayList(Frame) = .empty;
        defer stack.deinit(self.allocator);
        var active_branches: std.ArrayList(DecisionBranch) = .empty;
        defer active_branches.deinit(self.allocator);
        defer self.backtrackToLevel(0);

        const replayActiveStack = struct {
            fn run(s: *BvPropSolver, branches: []const DecisionBranch) Allocator.Error!bool {
                s.backtrackToLevel(0);
                if (!(try s.propagateFixpoint(12))) return false;
                for (branches) |br| {
                    try s.pushDecisionLevel();
                    const w = s.widthOf(br.node);
                    if (!((try s.tightenNode(br.node, BvAbsVal.fromUnsignedRange(w, br.lo, br.hi))) and
                        (try s.propagateFixpoint(8))))
                    {
                        return false;
                    }
                }
                return true;
            }
        }.run;

        var search_conflicts: u64 = 0;
        while (search_conflicts < max_conflicts) {
            if (self.chooseBranchVar(live_nodes)) |bvar| {
                if (stack.items.len >= 48) {
                    if (self.tryPropWitness128(vals, 64, search_conflicts + 17)) {
                        return .{ .sat = try self.extractModelSlice(vals) };
                    }
                    return .unknown;
                }
                const dom = self.domains.items[bvar];
                const mid = dom.umin + ((dom.umax - dom.umin) >> 1);
                try stack.append(self.allocator, .{
                    .node = bvar,
                    .orig_lo = dom.umin,
                    .mid = mid,
                    .orig_hi = dom.umax,
                    .tried_right = false,
                });
                try active_branches.append(self.allocator, .{
                    .node = bvar,
                    .lo = dom.umin,
                    .hi = mid,
                });
                try self.pushDecisionLevel();
                self.stats.decisions += 1;

                const ok = (try self.tightenNode(bvar, BvAbsVal.fromUnsignedRange(dom.width, dom.umin, mid))) and
                    (try self.propagateFixpoint(12));
                if (ok) {
                    const br_sls = @min(@as(usize, 24), @max(@as(usize, 2), sls_budget / 16));
                    if (self.tryPropWitness128(vals, br_sls, self.stats.decisions + 3)) {
                        return .{ .sat = try self.extractModelSlice(vals) };
                    }
                    continue;
                }
            } else {
                if (self.tryPropWitness128(vals, 4, 0)) {
                    return .{ .sat = try self.extractModelSlice(vals) };
                }
            }

            self.stats.conflicts += 1;
            search_conflicts += 1;
            var cur_anc = try self.minimizeAndRecordConflict(active_branches.items, comp_of);

            var backtracked = false;
            while (stack.items.len > 0) {
                const top_idx = stack.items.len - 1;
                const fr = stack.items[top_idx];
                _ = active_branches.pop();

                if (!fr.tried_right) {
                    stack.items[top_idx].tried_right = true;
                    stack.items[top_idx].left_max_anc = cur_anc;
                    const w = self.widthOf(fr.node);
                    const right_lo = fr.mid + 1;
                    try active_branches.append(self.allocator, .{
                        .node = fr.node,
                        .lo = right_lo,
                        .hi = fr.orig_hi,
                    });
                    self.stats.decisions += 1;

                    if (try replayActiveStack(self, active_branches.items)) {
                        const br_sls = @min(@as(usize, 24), @max(@as(usize, 2), sls_budget / 16));
                        if (self.tryPropWitness128(vals, br_sls, self.stats.decisions + 99)) {
                            return .{ .sat = try self.extractModelSlice(vals) };
                        }
                        backtracked = true;
                        break;
                    } else {
                        self.stats.conflicts += 1;
                        search_conflicts += 1;
                        const right_anc = try self.minimizeAndRecordConflict(active_branches.items, comp_of);
                        // Both `[orig_lo, mid]` and `[mid+1, orig_hi]` conflicted!
                        // If `[orig_lo, orig_hi]` was unconstrained by intermediate levels (`orig_lo == 0` and `orig_hi == mask`),
                        // we can non-chronologically backjump to `max(left_max_anc, right_anc)`!
                        if (!self.enable_backjumping) {
                            _ = active_branches.pop();
                            _ = stack.pop();
                            cur_anc = if (top_idx > 0) top_idx - 1 else null;
                            continue;
                        }
                        const wm = widthMask128(w);
                        const joint_anc: ?usize = if (fr.left_max_anc != null and right_anc != null)
                            @max(fr.left_max_anc.?, right_anc.?)
                        else
                            (fr.left_max_anc orelse right_anc);
                        if (fr.orig_lo == 0 and fr.orig_hi == wm) {
                            _ = active_branches.pop();
                            _ = stack.pop();
                            if (joint_anc == null) {
                                return .unsat;
                            }
                            while (stack.items.len > joint_anc.? + 1) {
                                _ = stack.pop();
                                _ = active_branches.pop();
                                self.stats.backjumps += 1;
                            }
                            cur_anc = joint_anc;
                            continue;
                        } else {
                            // Even when fr was tightened by root/same-component ancestors, any intermediate
                            // frames from strictly disjoint connected components can be safely backjumped over!
                            _ = active_branches.pop();
                            _ = stack.pop();
                            const fcomp = comp_of[fr.node];
                            while (stack.items.len > (if (joint_anc) |ja| ja + 1 else 0) and
                                comp_of[stack.items[stack.items.len - 1].node] != fcomp)
                            {
                                _ = stack.pop();
                                _ = active_branches.pop();
                                self.stats.backjumps += 1;
                            }
                            if (stack.items.len == 0 and joint_anc == null) {
                                return .unsat;
                            }
                            cur_anc = if (stack.items.len > 0) stack.items.len - 1 else null;
                            continue;
                        }
                        _ = active_branches.pop();
                        _ = stack.pop();
                        cur_anc = if (top_idx > 0) top_idx - 1 else null;
                    }
                } else {
                    _ = stack.pop();
                }
            }

            if (!backtracked) {
                return .unsat;
            }
        }

        return .unknown;
    }
};

//! `src/transcendental.zig` — Directed-Rounding IEEE-754 `binary64` Transcendental,
//! Univariate/Multivariate Taylor-Model, and HC4 Branch-and-Prune Enclosure & Optimization
//! Solver (`QF_NRA_TRANS` / `OMT_TRANS`).
//!
//! Zero external dependencies: uses `fp.SoftFloat` IEEE-754-2008 `RTN` (`roundTowardNegative`)
//! and `RTP` (`roundTowardPositive`) directed-rounding `f64` arithmetic with partial-domain
//! definedness guards across `exp`, `log`, `tanh`, `sigmoid`, `silu`, `rsqrt`, `sin`, `cos`,
//! `sqrt`, `abs`, `min`, and `max` (see `docs/safety-advisory-v1.6.md` for binary64 scope & limits).

const std = @import("std");
comptime {
    @setEvalBranchQuota(50_000);
}
const Allocator = std.mem.Allocator;
const fp = @import("fp.zig");

pub const TransError = Allocator.Error || error{
    InvalidExpression,
    UnknownVariable,
    DivisionByZero,
};

// Exact 1-ULP IEEE-754 `f64` brackets for fundamental mathematical constants:
// ln(2) = 0.693147180559945309417232121458176568...
const LN2_LO: f64 = @bitCast(@as(u64, 0x3FE62E42FEFA39EF)); // < ln(2)
const LN2_HI: f64 = @bitCast(@as(u64, 0x3FE62E42FEFA39F0)); // > ln(2)
// Exact 32-bit dyadic leading part of ln(2) = 2977044471 * 2^-32, plus 100-digit verified tail:
const LN2_CW_HEAD: f64 = 2977044471.0 / 4294967296.0;
const LN2_CW_TAIL_LO: f64 = 1.9082149292705875e-10;
const LN2_CW_TAIL_HI: f64 = 1.9082149292705882e-10;

// pi/2 = 1.570796326794896619231321691639751442...
const PIO2_LO: f64 = @bitCast(@as(u64, 0x3FF921FB54442D18)); // < pi/2
const PIO2_HI: f64 = @bitCast(@as(u64, 0x3FF921FB54442D19)); // > pi/2
// Exact 33-bit dyadic leading part of pi/2 = 6746518852 * 2^-32, plus 100-digit verified tail:
const PIO2_CW_HEAD: f64 = 6746518852.0 / 4294967296.0;
const PIO2_CW_TAIL_LO: f64 = 6.0771005065061920e-11;
const PIO2_CW_TAIL_HI: f64 = 6.0771005065061935e-11;

const TWO_PI_LO: f64 = 6.2831853071795862;
// Unique global minimum `x*` of `silu(x) = x / (1 + e^-x)` solving `1 + x* + e^{x*} = 0`:
// x* = -1.2784645427610737951..., silu(x*) = 1 + x* = -0.2784645427610737951...
const SILU_XSTAR_LO: f64 = -1.2784645427610743;
const SILU_XSTAR_HI: f64 = -1.2784645427610733;
const SILU_MIN_VAL_LO: f64 = -0.2784645427610743;

pub inline fn addDown(a: f64, b: f64) f64 {
    if (std.math.isNan(a) or std.math.isNan(b)) return -std.math.inf(f64);
    if (std.math.isInf(a) or std.math.isInf(b)) {
        const s = a + b;
        return if (std.math.isNan(s)) -std.math.inf(f64) else s;
    }
    const s = a + b;
    if (std.math.isFinite(s) and @abs(a) < 1.0e307 and @abs(b) < 1.0e307) {
        // Exact Knuth TwoSum error-free transformation (`a + b == s + err` in exact R!):
        const v = s - a;
        const err = (a - (s - v)) + (b - v);
        const out = if (err < 0.0) nextDown(s) else s;
        return if (out == 0.0) 0.0 else out;
    }
    const bits = fp.SoftFloat.addRm(.rtn, .f64, @bitCast(a), @bitCast(b));
    const v: f64 = @bitCast(bits);
    return if (v == 0.0) 0.0 else v;
}

pub inline fn addUp(a: f64, b: f64) f64 {
    if (std.math.isNan(a) or std.math.isNan(b)) return std.math.inf(f64);
    if (std.math.isInf(a) or std.math.isInf(b)) {
        const s = a + b;
        return if (std.math.isNan(s)) std.math.inf(f64) else s;
    }
    const s = a + b;
    if (std.math.isFinite(s) and @abs(a) < 1.0e307 and @abs(b) < 1.0e307) {
        const v = s - a;
        const err = (a - (s - v)) + (b - v);
        const out = if (err > 0.0) nextUp(s) else s;
        return if (out == 0.0) 0.0 else out;
    }
    const bits = fp.SoftFloat.addRm(.rtp, .f64, @bitCast(a), @bitCast(b));
    const v: f64 = @bitCast(bits);
    return if (v == 0.0) 0.0 else v;
}

pub inline fn subDown(a: f64, b: f64) f64 {
    return addDown(a, -b);
}

pub inline fn subUp(a: f64, b: f64) f64 {
    return addUp(a, -b);
}

pub inline fn mulDown(a: f64, b: f64) f64 {
    if (std.math.isNan(a) or std.math.isNan(b)) return -std.math.inf(f64);
    if ((a == 0.0 and std.math.isInf(b)) or (std.math.isInf(a) and b == 0.0)) return 0.0;
    if (a == 0.0 or b == 0.0) return 0.0;
    if (std.math.isInf(a) or std.math.isInf(b)) return a * b;
    const p = a * b;
    if (std.math.isFinite(p) and @abs(p) >= 1.0e-300 and @abs(a) >= 1.0e-150 and @abs(b) >= 1.0e-150) {
        // Exact hardware FMA residual `err == a * b - p`!
        const err = @mulAdd(f64, a, b, -p);
        const out = if (err < 0.0) nextDown(p) else p;
        return if (out == 0.0) 0.0 else out;
    }
    const bits = fp.SoftFloat.mulRm(.rtn, .f64, @bitCast(a), @bitCast(b));
    const v: f64 = @bitCast(bits);
    return if (v == 0.0) 0.0 else v;
}

pub inline fn mulUp(a: f64, b: f64) f64 {
    if (std.math.isNan(a) or std.math.isNan(b)) return std.math.inf(f64);
    if ((a == 0.0 and std.math.isInf(b)) or (std.math.isInf(a) and b == 0.0)) return 0.0;
    if (a == 0.0 or b == 0.0) return 0.0;
    if (std.math.isInf(a) or std.math.isInf(b)) return a * b;
    const p = a * b;
    if (std.math.isFinite(p) and @abs(p) >= 1.0e-300 and @abs(a) >= 1.0e-150 and @abs(b) >= 1.0e-150) {
        const err = @mulAdd(f64, a, b, -p);
        const out = if (err > 0.0) nextUp(p) else p;
        return if (out == 0.0) 0.0 else out;
    }
    const bits = fp.SoftFloat.mulRm(.rtp, .f64, @bitCast(a), @bitCast(b));
    const v: f64 = @bitCast(bits);
    return if (v == 0.0) 0.0 else v;
}

pub inline fn divDown(a: f64, b: f64) f64 {
    if (b == 0.0 or std.math.isNan(a) or std.math.isNan(b)) return -std.math.inf(f64);
    if (std.math.isInf(a) and std.math.isInf(b)) return -std.math.inf(f64);
    if (a == 0.0) return 0.0;
    if (std.math.isInf(a) or std.math.isInf(b)) return a / b;
    const q = a / b;
    if (std.math.isFinite(q) and @abs(q) >= 1.0e-300 and @abs(a) >= 1.0e-150 and @abs(b) >= 1.0e-150 and @abs(b) <= 1.0e150) {
        // Exact hardware FMA residual `rem == a - q * b`, so `(a / b) - q == rem / b`!
        const rem = @mulAdd(f64, -q, b, a);
        const need_down = (rem < 0.0 and b > 0.0) or (rem > 0.0 and b < 0.0);
        const out = if (need_down) nextDown(q) else q;
        return if (out == 0.0) 0.0 else out;
    }
    const bits = fp.SoftFloat.divRm(.rtn, .f64, @bitCast(a), @bitCast(b));
    const v: f64 = @bitCast(bits);
    return if (v == 0.0) 0.0 else v;
}

pub inline fn divUp(a: f64, b: f64) f64 {
    if (b == 0.0 or std.math.isNan(a) or std.math.isNan(b)) return std.math.inf(f64);
    if (std.math.isInf(a) and std.math.isInf(b)) return std.math.inf(f64);
    if (a == 0.0) return 0.0;
    if (std.math.isInf(a) or std.math.isInf(b)) return a / b;
    const q = a / b;
    if (std.math.isFinite(q) and @abs(q) >= 1.0e-300 and @abs(a) >= 1.0e-150 and @abs(b) >= 1.0e-150 and @abs(b) <= 1.0e150) {
        const rem = @mulAdd(f64, -q, b, a);
        const need_up = (rem > 0.0 and b > 0.0) or (rem < 0.0 and b < 0.0);
        const out = if (need_up) nextUp(q) else q;
        return if (out == 0.0) 0.0 else out;
    }
    const bits = fp.SoftFloat.divRm(.rtp, .f64, @bitCast(a), @bitCast(b));
    const v: f64 = @bitCast(bits);
    return if (v == 0.0) 0.0 else v;
}

pub inline fn sqrtDown(a: f64) f64 {
    if (a <= 0.0) return 0.0;
    if (std.math.isInf(a)) return std.math.inf(f64);
    const r = @sqrt(a);
    if (a >= 1.0e-300 and std.math.isFinite(r)) {
        const rem = @mulAdd(f64, -r, r, a);
        return if (rem < 0.0) nextDown(r) else r;
    }
    const bits = fp.SoftFloat.sqrtRm(.rtn, .f64, @bitCast(a));
    return @bitCast(bits);
}

pub inline fn sqrtUp(a: f64) f64 {
    if (a <= 0.0) return 0.0;
    if (std.math.isInf(a)) return std.math.inf(f64);
    const r = @sqrt(a);
    if (a >= 1.0e-300 and std.math.isFinite(r)) {
        const rem = @mulAdd(f64, -r, r, a);
        return if (rem > 0.0) nextUp(r) else r;
    }
    const bits = fp.SoftFloat.sqrtRm(.rtp, .f64, @bitCast(a));
    return @bitCast(bits);
}

pub inline fn nextDown(x: f64) f64 {
    const neg_inf: f64 = @bitCast(@as(u64, 0xFFF0000000000000));
    if (x != x or x == neg_inf) return x;
    if (x == 0.0) return @bitCast(@as(u64, 0x8000000000000001));
    const bits: u64 = @bitCast(x);
    const res: f64 = @bitCast(if (x > 0.0) bits - 1 else bits + 1);
    return if (res == 0.0) 0.0 else res;
}

pub inline fn nextUp(x: f64) f64 {
    const pos_inf: f64 = @bitCast(@as(u64, 0x7FF0000000000000));
    if (x != x or x == pos_inf) return x;
    if (x == 0.0) return @bitCast(@as(u64, 0x0000000000000001));
    const bits: u64 = @bitCast(x);
    const res: f64 = @bitCast(if (x > 0.0) bits + 1 else bits - 1);
    return if (res == 0.0) 0.0 else res;
}

/// Rigorous IEEE-754 outward-rounded real interval `[lo, hi]`.
pub const RealInterval = struct {
    lo: f64 = -std.math.inf(f64),
    hi: f64 = std.math.inf(f64),
    empty: bool = false,

    pub const empty_set: RealInterval = .{ .lo = 1.0, .hi = -1.0, .empty = true };
    pub const entire: RealInterval = .{ .lo = -std.math.inf(f64), .hi = std.math.inf(f64), .empty = false };
    pub const whole_line = entire;

    pub fn exact(v: f64) RealInterval {
        if (std.math.isNan(v)) return empty_set;
        const clean = if (v == 0.0) 0.0 else v;
        return .{ .lo = clean, .hi = clean, .empty = false };
    }

    pub fn init(lo: f64, hi: f64) RealInterval {
        if (std.math.isNan(lo) or std.math.isNan(hi) or lo > hi) return empty_set;
        return .{
            .lo = if (lo == 0.0) 0.0 else lo,
            .hi = if (hi == 0.0) 0.0 else hi,
            .empty = false,
        };
    }

    pub fn contains(self: RealInterval, x: f64) bool {
        if (self.empty or std.math.isNan(x)) return false;
        return x >= self.lo and x <= self.hi;
    }

    pub fn width(self: RealInterval) f64 {
        if (self.empty) return 0.0;
        if (std.math.isInf(self.lo) or std.math.isInf(self.hi)) return std.math.inf(f64);
        return subUp(self.hi, self.lo);
    }

    pub fn midpoint(self: RealInterval) f64 {
        if (self.empty) return 0.0;
        if (self.lo == -std.math.inf(f64) and self.hi == std.math.inf(f64)) return 0.0;
        if (self.lo == -std.math.inf(f64)) return if (self.hi > 0.0) 0.0 else self.hi - 1.0;
        if (self.hi == std.math.inf(f64)) return if (self.lo < 0.0) 0.0 else self.lo + 1.0;
        return 0.5 * self.lo + 0.5 * self.hi;
    }

    pub fn intersect(a: RealInterval, b: RealInterval) RealInterval {
        if (a.empty or b.empty) return empty_set;
        const lo = @max(a.lo, b.lo);
        const hi = @min(a.hi, b.hi);
        if (lo > hi) return empty_set;
        return init(lo, hi);
    }

    pub fn hull(a: RealInterval, b: RealInterval) RealInterval {
        if (a.empty) return b;
        if (b.empty) return a;
        return init(@min(a.lo, b.lo), @max(a.hi, b.hi));
    }

    pub fn neg(a: RealInterval) RealInterval {
        if (a.empty) return empty_set;
        return init(-a.hi, -a.lo);
    }

    pub fn add(a: RealInterval, b: RealInterval) RealInterval {
        if (a.empty or b.empty) return empty_set;
        return init(addDown(a.lo, b.lo), addUp(a.hi, b.hi));
    }

    pub fn sub(a: RealInterval, b: RealInterval) RealInterval {
        if (a.empty or b.empty) return empty_set;
        return init(subDown(a.lo, b.hi), subUp(a.hi, b.lo));
    }

    pub fn mul(a: RealInterval, b: RealInterval) RealInterval {
        if (a.empty or b.empty) return empty_set;
        const l1 = mulDown(a.lo, b.lo);
        const l2 = mulDown(a.lo, b.hi);
        const l3 = mulDown(a.hi, b.lo);
        const l4 = mulDown(a.hi, b.hi);

        const hi1 = mulUp(a.lo, b.lo);
        const hi2 = mulUp(a.lo, b.hi);
        const hi3 = mulUp(a.hi, b.lo);
        const hi4 = mulUp(a.hi, b.hi);

        return init(
            @min(@min(l1, l2), @min(l3, l4)),
            @max(@max(hi1, hi2), @max(hi3, hi4)),
        );
    }

    pub fn sqr(a: RealInterval) RealInterval {
        if (a.empty) return empty_set;
        if (a.lo >= 0.0) {
            return init(mulDown(a.lo, a.lo), mulUp(a.hi, a.hi));
        }
        if (a.hi <= 0.0) {
            return init(mulDown(a.hi, a.hi), mulUp(a.lo, a.lo));
        }
        const m = @max(-a.lo, a.hi);
        return init(0.0, mulUp(m, m));
    }

    pub fn div(a: RealInterval, b: RealInterval) RealInterval {
        if (a.empty or b.empty) return empty_set;
        if (b.lo == 0.0 and b.hi == 0.0) return empty_set;
        if (b.lo <= 0.0 and b.hi >= 0.0) {
            if (b.lo == 0.0) {
                // `b in (0, b.hi]`
                const lo = if (a.lo >= 0.0) divDown(a.lo, b.hi) else -std.math.inf(f64);
                const hi = if (a.hi <= 0.0) divUp(a.hi, b.hi) else std.math.inf(f64);
                return init(lo, hi);
            }
            if (b.hi == 0.0) {
                // `b in [b.lo, 0)`
                const lo = if (a.hi <= 0.0) divDown(a.hi, b.lo) else -std.math.inf(f64);
                const hi = if (a.lo >= 0.0) divUp(a.lo, b.lo) else std.math.inf(f64);
                return init(lo, hi);
            }
            return entire;
        }
        const l1 = divDown(a.lo, b.lo);
        const l2 = divDown(a.lo, b.hi);
        const l3 = divDown(a.hi, b.lo);
        const l4 = divDown(a.hi, b.hi);

        const hi1 = divUp(a.lo, b.lo);
        const hi2 = divUp(a.lo, b.hi);
        const hi3 = divUp(a.hi, b.lo);
        const hi4 = divUp(a.hi, b.hi);

        return init(
            @min(@min(l1, l2), @min(l3, l4)),
            @max(@max(hi1, hi2), @max(hi3, hi4)),
        );
    }

    pub fn abs(a: RealInterval) RealInterval {
        if (a.empty) return empty_set;
        if (a.lo >= 0.0) return a;
        if (a.hi <= 0.0) return init(-a.hi, -a.lo);
        return init(0.0, @max(-a.lo, a.hi));
    }

    pub fn min(a: RealInterval, b: RealInterval) RealInterval {
        if (a.empty or b.empty) return empty_set;
        return init(@min(a.lo, b.lo), @min(a.hi, b.hi));
    }

    pub fn max(a: RealInterval, b: RealInterval) RealInterval {
        if (a.empty or b.empty) return empty_set;
        return init(@max(a.lo, b.lo), @max(a.hi, b.hi));
    }

    pub fn sqrt(a: RealInterval) RealInterval {
        if (a.empty or a.hi < 0.0) return empty_set;
        const lo_in = @max(0.0, a.lo);
        return init(sqrtDown(lo_in), sqrtUp(a.hi));
    }

    fn powPointInterval(x: f64, k: usize) RealInterval {
        var res = exact(1.0);
        var base = exact(x);
        var e = k;
        while (e > 0) : (e >>= 1) {
            if ((e & 1) != 0) res = mul(res, base);
            if (e > 1) base = mul(base, base);
        }
        return res;
    }

    pub fn powNat(a: RealInterval, k: usize) RealInterval {
        if (a.empty) return empty_set;
        if (k == 0) return exact(1.0);
        if (k == 1) return a;
        if (k == 2) return sqr(a);
        if ((k & 1) == 0) {
            const abs_a = abs(a);
            var res = exact(1.0);
            var base = abs_a;
            var e = k;
            while (e > 0) : (e >>= 1) {
                if ((e & 1) != 0) res = mul(res, base);
                if (e > 1) base = mul(base, base);
            }
            return res;
        } else {
            // Odd power is strictly increasing on R; enclose endpoints via full interval multiplication
            // so intermediate sign flips on negative inputs never round inward!
            const lo_iv = powPointInterval(a.lo, k);
            const hi_iv = if (a.lo == a.hi) lo_iv else powPointInterval(a.hi, k);
            return init(lo_iv.lo, hi_iv.hi);
        }
    }

    /// Exact IEEE-754 directed-rounding `ldexp` toward `-inf` for positive `x >= 0`.
    fn ldexpPosDown(x: f64, k: i32) f64 {
        if (x <= 0.0) return 0.0;
        if (std.math.isInf(x)) return std.math.inf(f64);
        const bits: u64 = @bitCast(x);
        const biased_e: u64 = (bits >> 52) & 0x7FF;
        const frac: u64 = bits & 0x000F_FFFF_FFFF_FFFF;
        var m_norm: u64 = undefined;
        var e_base: i64 = undefined; // exact real `x = m_norm * 2^e_base`, `m_norm in [2^52, 2^53 - 1]`
        if (biased_e == 0) {
            const lz: u6 = @intCast(@clz(frac) - 11);
            m_norm = frac << lz;
            e_base = -1074 - @as(i64, lz);
        } else {
            m_norm = (@as(u64, 1) << 52) | frac;
            e_base = @as(i64, @intCast(biased_e)) - 1075;
        }
        const e_target: i64 = e_base + @as(i64, k);
        if (e_target > 971) return std.math.floatMax(f64);
        if (e_target >= -1074) {
            const out_biased: u64 = @intCast(e_target + 1075);
            const out_bits: u64 = (out_biased << 52) | (m_norm & 0x000F_FFFF_FFFF_FFFF);
            return @bitCast(out_bits);
        }
        const shift_i64: i64 = -1074 - e_target;
        if (shift_i64 >= 53) return 0.0;
        const sh: u6 = @intCast(shift_i64);
        const sub_payload: u64 = m_norm >> sh;
        return @bitCast(sub_payload);
    }

    /// Exact IEEE-754 directed-rounding `ldexp` toward `+inf` for positive `x >= 0`.
    fn ldexpPosUp(x: f64, k: i32) f64 {
        if (x <= 0.0) return 0.0;
        if (std.math.isInf(x)) return std.math.inf(f64);
        const bits: u64 = @bitCast(x);
        const biased_e: u64 = (bits >> 52) & 0x7FF;
        const frac: u64 = bits & 0x000F_FFFF_FFFF_FFFF;
        var m_norm: u64 = undefined;
        var e_base: i64 = undefined;
        if (biased_e == 0) {
            const lz: u6 = @intCast(@clz(frac) - 11);
            m_norm = frac << lz;
            e_base = -1074 - @as(i64, lz);
        } else {
            m_norm = (@as(u64, 1) << 52) | frac;
            e_base = @as(i64, @intCast(biased_e)) - 1075;
        }
        const e_target: i64 = e_base + @as(i64, k);
        if (e_target > 971) return std.math.inf(f64);
        if (e_target >= -1074) {
            const out_biased: u64 = @intCast(e_target + 1075);
            const out_bits: u64 = (out_biased << 52) | (m_norm & 0x000F_FFFF_FFFF_FFFF);
            return @bitCast(out_bits);
        }
        const shift_i64: i64 = -1074 - e_target;
        if (shift_i64 >= 53) return std.math.floatTrueMin(f64);
        const sh: u6 = @intCast(shift_i64);
        const q: u64 = m_norm >> sh;
        const rem_mask: u64 = (@as(u64, 1) << sh) - 1;
        const sub_payload: u64 = if ((m_norm & rem_mask) != 0) q + 1 else q;
        return @bitCast(sub_payload);
    }

    // --- Rigorous Transcendental Enclosures ---

    fn expPoint(x: f64) RealInterval {
        if (x == 0.0) return exact(1.0);
        if (x == -std.math.inf(f64)) return exact(0.0);
        if (x == std.math.inf(f64)) return exact(std.math.inf(f64));
        if (x > 710.0) return init(std.math.floatMax(f64), std.math.inf(f64));
        if (x < -750.0) return init(0.0, std.math.floatTrueMin(f64));

        const kf = @round(x / LN2_LO);
        const k: i32 = @intFromFloat(kf);
        // `r = x - k * ln(2)` using 2-limb Cody-Waite `LN2_CW_HEAD + [LN2_CW_TAIL_LO, LN2_CW_TAIL_HI]`!
        const r_head = sub(exact(x), mul(exact(kf), exact(LN2_CW_HEAD)));
        const r_tail = mul(exact(kf), init(LN2_CW_TAIL_LO, LN2_CW_TAIL_HI));
        const r = sub(r_head, r_tail);

        // Degree-13 Taylor polynomial `sum_{j=0}^{13} r^j / j!` with Lagrange remainder `|r|^14 / 14! * e^{|r|}`!
        var acc = exact(1.0 / 6227020800.0); // 1 / 13!
        const inv_fact = [_]f64{
            1.0,
            1.0,
            1.0 / 2.0,
            1.0 / 6.0,
            1.0 / 24.0,
            1.0 / 120.0,
            1.0 / 720.0,
            1.0 / 5040.0,
            1.0 / 40320.0,
            1.0 / 362880.0,
            1.0 / 3628800.0,
            1.0 / 39916800.0,
            1.0 / 479001600.0,
        };
        var j: usize = inv_fact.len;
        while (j > 0) {
            j -= 1;
            const c_iv = init(nextDown(inv_fact[j]), nextUp(inv_fact[j]));
            acc = add(mul(acc, r), c_iv);
        }

        const r_abs = @max(@abs(r.lo), @abs(r.hi));
        // Upper bound on `r_abs^14 / 14! * 1.5` (`|r| <= 0.35`, `e^0.35 < 1.42 < 1.5`)
        const r2 = mulUp(r_abs, r_abs);
        const r4 = mulUp(r2, r2);
        const r8 = mulUp(r4, r4);
        const r14 = mulUp(mulUp(r8, r4), r2);
        const rem = divUp(mulUp(r14, 1.5), 87178291200.0); // 14! = 87,178,291,200
        const unscaled = init(@max(0.0, subDown(acc.lo, rem)), addUp(acc.hi, rem));

        return init(ldexpPosDown(unscaled.lo, k), ldexpPosUp(unscaled.hi, k));
    }

    pub fn exp(a: RealInterval) RealInterval {
        if (a.empty) return empty_set;
        const lo_iv = expPoint(a.lo);
        const hi_iv = if (a.lo == a.hi) lo_iv else expPoint(a.hi);
        return init(lo_iv.lo, hi_iv.hi);
    }

    fn logPoint(x: f64) RealInterval {
        if (x < 0.0) return empty_set;
        if (x == 0.0) return exact(-std.math.inf(f64));
        if (x == 1.0) return exact(0.0);
        if (x == std.math.inf(f64)) return exact(std.math.inf(f64));

        const fr = std.math.frexp(x);
        var m = fr.significand; // in [0.5, 1.0)
        var e: i32 = fr.exponent;
        // Center `m` into `[sqrt(2)/2, sqrt(2))` (`[0.7071, 1.4142)`) so `|t| = |(m-1)/(m+1)| < 0.1716`!
        if (m < 0.7071067811865475) {
            m *= 2.0; // exact power-of-2 scale!
            e -= 1;
        }
        const m_iv = exact(m);
        const t = div(sub(m_iv, exact(1.0)), add(m_iv, exact(1.0)));
        const t2 = sqr(t);

        // `ln(m) = 2 * t * sum_{k=0}^{9} t^{2k} / (2k + 1) + R`, `|R| <= 2 * |t|^21 / (21 * (1 - t^2))`
        var acc = init(nextDown(1.0 / 19.0), nextUp(1.0 / 19.0));
        var k_odd: usize = 17;
        while (true) {
            const kf: f64 = @floatFromInt(k_odd);
            const c_iv = if (k_odd == 1) exact(1.0) else init(nextDown(1.0 / kf), nextUp(1.0 / kf));
            acc = add(mul(acc, t2), c_iv);
            if (k_odd == 1) break;
            k_odd -= 2;
        }
        const two_t = mul(exact(2.0), t);
        const poly = mul(two_t, acc);

        const t_abs = @max(@abs(t.lo), @abs(t.hi));
        const t2_u = mulUp(t_abs, t_abs);
        const t4_u = mulUp(t2_u, t2_u);
        const t8_u = mulUp(t4_u, t4_u);
        const t16_u = mulUp(t8_u, t8_u);
        const t21_u = mulUp(mulUp(t16_u, t4_u), t_abs);
        const rem = divUp(mulUp(2.0, t21_u), 20.0); // `21 * (1 - 0.172^2) > 20.37 > 20.0`!
        const ln_m = init(subDown(poly.lo, rem), addUp(poly.hi, rem));

        if (e == 0) return ln_m;
        const ef: f64 = @floatFromInt(e);
        const e_ln2 = add(
            mul(exact(ef), exact(LN2_CW_HEAD)),
            mul(exact(ef), init(LN2_CW_TAIL_LO, LN2_CW_TAIL_HI)),
        );
        return add(ln_m, e_ln2);
    }

    pub fn log(a: RealInterval) RealInterval {
        if (a.empty or a.hi <= 0.0) return empty_set;
        const lo_in = @max(0.0, a.lo);
        const lo_iv = if (lo_in == 0.0) RealInterval.init(-std.math.inf(f64), -std.math.inf(f64)) else logPoint(lo_in);
        const hi_iv = if (a.lo == a.hi and lo_in > 0.0) lo_iv else logPoint(a.hi);
        return init(lo_iv.lo, hi_iv.hi);
    }

    fn sigmoidPoint(x: f64) RealInterval {
        if (x == 0.0) return exact(0.5);
        if (x == -std.math.inf(f64)) return exact(0.0);
        if (x == std.math.inf(f64)) return exact(1.0);
        if (x >= 0.0) {
            // Single occurrence of `x`: `1 / (1 + exp(-x))`!
            const em = expPoint(-x);
            const raw = div(exact(1.0), add(exact(1.0), em));
            return init(@max(0.5, raw.lo), @min(1.0, raw.hi));
        } else {
            // Single occurrence of `x`: `1 - 1 / (1 + exp(x))` -> or `1 / (1 + exp(-x))` when `x >= -700`!
            if (x >= -700.0) {
                const ep = expPoint(-x);
                const raw = div(exact(1.0), add(exact(1.0), ep));
                return init(@max(0.0, raw.lo), @min(0.5, raw.hi));
            }
            const ex = expPoint(x);
            const raw = div(ex, add(exact(1.0), ex));
            return init(@max(0.0, raw.lo), @min(0.5, raw.hi));
        }
    }

    pub fn sigmoid(a: RealInterval) RealInterval {
        if (a.empty) return empty_set;
        const lo_iv = sigmoidPoint(a.lo);
        const hi_iv = if (a.lo == a.hi) lo_iv else sigmoidPoint(a.hi);
        return init(lo_iv.lo, hi_iv.hi);
    }

    fn tanhPoint(x: f64) RealInterval {
        if (x == 0.0) return exact(0.0);
        if (x >= 20.0) return init(nextDown(1.0), 1.0);
        if (x <= -20.0) return init(-1.0, nextUp(-1.0));
        if (x > 0.0) {
            // Single-occurrence identity: `tanh(x) = 1 - 2 / (1 + exp(2x))` (`or (1 - exp(-2x))` via `2 / (1 + exp(-2x)) - 1`)!
            const two_x = mul(exact(2.0), exact(x));
            const em2x = exp(neg(two_x));
            const frac = div(exact(2.0), add(exact(1.0), em2x));
            const raw = sub(frac, exact(1.0));
            return init(@max(0.0, raw.lo), @min(1.0, raw.hi));
        } else {
            return neg(tanhPoint(-x));
        }
    }

    pub fn tanh(a: RealInterval) RealInterval {
        if (a.empty) return empty_set;
        const lo_iv = tanhPoint(a.lo);
        const hi_iv = if (a.lo == a.hi) lo_iv else tanhPoint(a.hi);
        return init(lo_iv.lo, hi_iv.hi);
    }

    fn siluPoint(x: f64) RealInterval {
        if (x == 0.0) return exact(0.0);
        if (x == -std.math.inf(f64)) return exact(0.0);
        if (x == std.math.inf(f64)) return exact(std.math.inf(f64));
        if (x < -760.0) return init(-std.math.floatTrueMin(f64), 0.0);
        if (x <= -40.0) {
            // Log-shifted negative tail `x / (1 + e^{-x}) = -e^{x + ln(-x)} / (1 + e^x)`
            // avoids premature subnormal underflow on `[-760, -708]` (e.g. `silu(-746) ~= -7.7456e-322`)!
            const num = exp(add(exact(x), log(exact(-x))));
            const den = add(exact(1.0), expPoint(x));
            return neg(div(num, den));
        }
        return mul(exact(x), sigmoidPoint(x));
    }

    pub fn silu(a: RealInterval) RealInterval {
        if (a.empty) return empty_set;
        if (a.lo == a.hi) return siluPoint(a.lo);
        if (a.lo >= SILU_XSTAR_HI) {
            // Strictly increasing on `[x*, +inf)`!
            return init(siluPoint(a.lo).lo, siluPoint(a.hi).hi);
        }
        if (a.hi <= SILU_XSTAR_LO) {
            // Strictly decreasing on `(-inf, x*]`!
            return init(siluPoint(a.hi).lo, siluPoint(a.lo).hi);
        }
        // `[a.lo, a.hi]` straddles `x*`: exact global minimum `silu(x*) = 1 + x*`!
        const e_lo = siluPoint(a.lo);
        const e_hi = siluPoint(a.hi);
        return init(@min(SILU_MIN_VAL_LO, @min(e_lo.lo, e_hi.lo)), @max(e_lo.hi, e_hi.hi));
    }

    pub fn rsqrt(a: RealInterval) RealInterval {
        if (a.empty or a.hi <= 0.0) return empty_set;
        if (a.lo <= 0.0) {
            const lo = if (std.math.isInf(a.hi)) 0.0 else divDown(1.0, sqrtUp(a.hi));
            return init(lo, std.math.inf(f64));
        }
        const lo = if (std.math.isInf(a.hi)) 0.0 else divDown(1.0, sqrtUp(a.hi));
        const hi = divUp(1.0, sqrtDown(a.lo));
        return init(lo, hi);
    }

    fn sinReduced(r: RealInterval) RealInterval {
        // `sin(r) = r * sum_{k=0}^{6} (-1)^k r^{2k} / (2k + 1)! + [-R, +R]`, `|R| <= |r|^15 / 15!`
        const r2 = sqr(r);
        const facts = [_]f64{
            1.0,
            -1.0 / 6.0,
            1.0 / 120.0,
            -1.0 / 5040.0,
            1.0 / 362880.0,
            -1.0 / 39916800.0,
            1.0 / 6227020800.0,
        };
        var acc = init(nextDown(facts[6]), nextUp(facts[6]));
        var j: usize = 6;
        while (j > 0) {
            j -= 1;
            const c_iv = if (j == 0) exact(1.0) else init(nextDown(facts[j]), nextUp(facts[j]));
            acc = add(mul(acc, r2), c_iv);
        }
        const poly = mul(r, acc);
        const ra = @max(@abs(r.lo), @abs(r.hi));
        const ra2 = mulUp(ra, ra);
        const ra4 = mulUp(ra2, ra2);
        const ra8 = mulUp(ra4, ra4);
        const ra15 = mulUp(mulUp(ra8, ra4), mulUp(ra2, ra));
        const rem = divUp(ra15, 1307674368000.0); // 15!
        return init(@max(-1.0, subDown(poly.lo, rem)), @min(1.0, addUp(poly.hi, rem)));
    }

    fn cosReduced(r: RealInterval) RealInterval {
        // `cos(r) = sum_{k=0}^{7} (-1)^k r^{2k} / (2k)! + [-R, +R]`, `|R| <= |r|^16 / 16!`
        const r2 = sqr(r);
        const facts = [_]f64{
            1.0,
            -1.0 / 2.0,
            1.0 / 24.0,
            -1.0 / 720.0,
            1.0 / 40320.0,
            -1.0 / 3628800.0,
            1.0 / 479001600.0,
            -1.0 / 87178291200.0,
        };
        var acc = init(nextDown(facts[7]), nextUp(facts[7]));
        var j: usize = 7;
        while (j > 0) {
            j -= 1;
            const c_iv = if (j == 0) exact(1.0) else if (j == 1) exact(-0.5) else init(nextDown(facts[j]), nextUp(facts[j]));
            acc = add(mul(acc, r2), c_iv);
        }
        const ra = @max(@abs(r.lo), @abs(r.hi));
        const ra2 = mulUp(ra, ra);
        const ra4 = mulUp(ra2, ra2);
        const ra8 = mulUp(ra4, ra4);
        const ra16 = mulUp(ra8, ra8);
        const rem = divUp(ra16, 20922789888000.0); // 16!
        return init(@max(-1.0, subDown(acc.lo, rem)), @min(1.0, addUp(acc.hi, rem)));
    }

    fn sinCosPoint(x: f64, want_cos: bool) RealInterval {
        if (std.math.isInf(x) or std.math.isNan(x)) return init(-1.0, 1.0);
        if (x == 0.0) return if (want_cos) exact(1.0) else exact(0.0);
        if (@abs(x) > 1.0e7) return init(-1.0, 1.0);

        const qf = @round(x / PIO2_LO);
        const q_i64: i64 = @intFromFloat(qf);
        const r_head = sub(exact(x), mul(exact(qf), exact(PIO2_CW_HEAD)));
        const r_tail = mul(exact(qf), init(PIO2_CW_TAIL_LO, PIO2_CW_TAIL_HI));
        const r = sub(r_head, r_tail);

        const q_mod: i64 = @mod(q_i64 + (if (want_cos) @as(i64, 1) else 0), 4);
        return switch (q_mod) {
            0 => sinReduced(r),
            1 => cosReduced(r),
            2 => neg(sinReduced(r)),
            3 => neg(cosReduced(r)),
            else => unreachable,
        };
    }

    pub fn sin(a: RealInterval) RealInterval {
        if (a.empty) return empty_set;
        if (std.math.isInf(a.lo) or std.math.isInf(a.hi) or subUp(a.hi, a.lo) >= TWO_PI_LO) {
            return init(-1.0, 1.0);
        }
        if (a.lo == a.hi) return sinCosPoint(a.lo, false);
        var res = hull(sinCosPoint(a.lo, false), sinCosPoint(a.hi, false));
        if (@abs(a.lo) > 1.0e7 or @abs(a.hi) > 1.0e7) return init(-1.0, 1.0);

        const k_min: i64 = @intFromFloat(@floor(divDown(a.lo, PIO2_HI)) - 1.0);
        const k_max: i64 = @intFromFloat(@ceil(divUp(a.hi, PIO2_LO)) + 1.0);
        if (k_max - k_min > 16) return init(-1.0, 1.0);
        var k = k_min;
        while (k <= k_max) : (k += 1) {
            const rem4 = @mod(k, 4);
            if (rem4 != 1 and rem4 != 3) continue;
            const kf: f64 = @floatFromInt(k);
            const crit = mul(exact(kf), init(PIO2_LO, PIO2_HI));
            if (!intersect(a, crit).empty) {
                if (rem4 == 1) res.hi = 1.0 else res.lo = -1.0;
            }
        }
        return res;
    }

    pub fn cos(a: RealInterval) RealInterval {
        if (a.empty) return empty_set;
        if (std.math.isInf(a.lo) or std.math.isInf(a.hi) or subUp(a.hi, a.lo) >= TWO_PI_LO) {
            return init(-1.0, 1.0);
        }
        if (a.lo == a.hi) return sinCosPoint(a.lo, true);
        var res = hull(sinCosPoint(a.lo, true), sinCosPoint(a.hi, true));
        if (@abs(a.lo) > 1.0e7 or @abs(a.hi) > 1.0e7) return init(-1.0, 1.0);

        const k_min: i64 = @intFromFloat(@floor(divDown(a.lo, PIO2_HI)) - 1.0);
        const k_max: i64 = @intFromFloat(@ceil(divUp(a.hi, PIO2_LO)) + 1.0);
        if (k_max - k_min > 16) return init(-1.0, 1.0);
        var k = k_min;
        while (k <= k_max) : (k += 1) {
            const rem4 = @mod(k, 4);
            if (rem4 != 0 and rem4 != 2) continue;
            const kf: f64 = @floatFromInt(k);
            const crit = mul(exact(kf), init(PIO2_LO, PIO2_HI));
            if (!intersect(a, crit).empty) {
                if (rem4 == 0) res.hi = 1.0 else res.lo = -1.0;
            }
        }
        return res;
    }
};

// ===========================================================================
// Rigorous Outward-Rounded Degree-6 Univariate Taylor-Model + Chebyshev Enclosure
// ===========================================================================

/// Represents `f(x) in sum_{k=0}^{deg} coeffs[k] * (x - center)^k + rem` for all `x in domain`!
/// Every coefficient rounding error and truncated high-order term `(x - center)^m` (`m > deg`)
/// is rigorously absorbed into the outward-rounded remainder interval `rem`.
pub const TaylorModel1D = struct {
    pub const deg: usize = 6;

    domain: RealInterval,
    center: f64,
    radius: f64,
    coeffs: [deg + 1]f64 = [_]f64{0.0} ** (deg + 1),
    rem: RealInterval = RealInterval.exact(0.0),

    pub fn constant(dom: RealInterval, val: RealInterval) TaylorModel1D {
        const c = dom.midpoint();
        const rad = @max(subUp(c, dom.lo), subUp(dom.hi, c));
        const mid_v = val.midpoint();
        return .{
            .domain = dom,
            .center = c,
            .radius = rad,
            .coeffs = .{ mid_v, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0 },
            .rem = RealInterval.sub(val, RealInterval.exact(mid_v)),
        };
    }

    pub fn identity(dom: RealInterval) TaylorModel1D {
        const c = dom.midpoint();
        const rad = @max(subUp(c, dom.lo), subUp(dom.hi, c));
        // `x = c + 1 * (x - c)` (absorb any float subtraction rounding in `x - c` via `[0, 0]` since `t = x - c` is exact real variable!)
        return .{
            .domain = dom,
            .center = c,
            .radius = rad,
            .coeffs = .{ c, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0 },
            .rem = RealInterval.exact(0.0),
        };
    }

    fn centeredSpan(self: TaylorModel1D) RealInterval {
        return RealInterval.sub(self.domain, RealInterval.exact(self.center));
    }

    /// Evaluates a rigorous range enclosure over `self.domain` using Chebyshev-economized / quadratic-vertex
    /// exact extremum bounding on `c_0 + c_1 t + c_2 t^2` plus centered outward bounds on `k = 3..6`!
    pub fn encloseRange(self: TaylorModel1D) RealInterval {
        if (self.domain.empty or self.rem.empty) return RealInterval.empty_set;
        if (!std.math.isFinite(self.radius)) return RealInterval.entire;

        const t_span = self.centeredSpan();
        // Exact extremum of quadratic part `q(t) = c_0 + c_1 t + c_2 t^2` on `[t_span.lo, t_span.hi]`!
        const evalQuad = struct {
            fn at(c0: f64, c1: f64, c2: f64, t: f64) RealInterval {
                const tv = RealInterval.exact(t);
                return RealInterval.add(
                    RealInterval.exact(c0),
                    RealInterval.mul(tv, RealInterval.add(RealInterval.exact(c1), RealInterval.mul(RealInterval.exact(c2), tv))),
                );
            }
        }.at;

        var quad_iv = RealInterval.hull(
            evalQuad(self.coeffs[0], self.coeffs[1], self.coeffs[2], t_span.lo),
            evalQuad(self.coeffs[0], self.coeffs[1], self.coeffs[2], t_span.hi),
        );
        if (@abs(self.coeffs[2]) > 0.0) {
            const v_iv = RealInterval.div(RealInterval.exact(-self.coeffs[1]), RealInterval.mul(RealInterval.exact(2.0), RealInterval.exact(self.coeffs[2])));
            const hit = RealInterval.intersect(t_span, v_iv);
            if (!hit.empty) {
                const q_v = RealInterval.add(
                    RealInterval.exact(self.coeffs[0]),
                    RealInterval.mul(hit, RealInterval.add(RealInterval.exact(self.coeffs[1]), RealInterval.mul(RealInterval.exact(self.coeffs[2]), hit))),
                );
                quad_iv = RealInterval.hull(quad_iv, q_v);
            }
        }

        // High-order tail `sum_{k=3}^6 c_k * t^k`:
        var tail = RealInterval.exact(0.0);
        for (3..(deg + 1)) |k| {
            if (self.coeffs[k] == 0.0) continue;
            const tk = t_span.powNat(k);
            tail = RealInterval.add(tail, RealInterval.mul(RealInterval.exact(self.coeffs[k]), tk));
        }
        return RealInterval.add(RealInterval.add(quad_iv, tail), self.rem);
    }

    pub fn neg(a: TaylorModel1D) TaylorModel1D {
        var out = a;
        for (&out.coeffs) |*c| c.* = if (c.* == 0.0) 0.0 else -c.*;
        out.rem = RealInterval.neg(a.rem);
        return out;
    }

    pub fn add(a: TaylorModel1D, b: TaylorModel1D) TaylorModel1D {
        var out: TaylorModel1D = .{
            .domain = a.domain,
            .center = a.center,
            .radius = a.radius,
            .rem = RealInterval.add(a.rem, b.rem),
        };
        const t_span = out.centeredSpan();
        for (0..(deg + 1)) |k| {
            const sum_iv = RealInterval.add(RealInterval.exact(a.coeffs[k]), RealInterval.exact(b.coeffs[k]));
            const c_mid = sum_iv.midpoint();
            out.coeffs[k] = c_mid;
            const err_iv = RealInterval.sub(sum_iv, RealInterval.exact(c_mid));
            if (err_iv.lo != 0.0 or err_iv.hi != 0.0) {
                out.rem = RealInterval.add(out.rem, RealInterval.mul(err_iv, t_span.powNat(k)));
            }
        }
        return out;
    }

    pub fn sub(a: TaylorModel1D, b: TaylorModel1D) TaylorModel1D {
        return add(a, neg(b));
    }

    pub fn mul(a: TaylorModel1D, b: TaylorModel1D) TaylorModel1D {
        var out: TaylorModel1D = .{
            .domain = a.domain,
            .center = a.center,
            .radius = a.radius,
            .rem = RealInterval.exact(0.0),
        };
        const t_span = out.centeredSpan();

        // Accumulate interval polynomial product `sum_{i+j = m} a_i * b_j`
        var prod_iv: [2 * deg + 1]RealInterval = [_]RealInterval{RealInterval.exact(0.0)} ** (2 * deg + 1);
        for (0..(deg + 1)) |i| {
            if (a.coeffs[i] == 0.0) continue;
            for (0..(deg + 1)) |j| {
                if (b.coeffs[j] == 0.0) continue;
                const p = RealInterval.mul(RealInterval.exact(a.coeffs[i]), RealInterval.exact(b.coeffs[j]));
                prod_iv[i + j] = RealInterval.add(prod_iv[i + j], p);
            }
        }

        for (0..(deg + 1)) |k| {
            const c_mid = prod_iv[k].midpoint();
            out.coeffs[k] = c_mid;
            const err_iv = RealInterval.sub(prod_iv[k], RealInterval.exact(c_mid));
            if (err_iv.lo != 0.0 or err_iv.hi != 0.0) {
                out.rem = RealInterval.add(out.rem, RealInterval.mul(err_iv, t_span.powNat(k)));
            }
        }
        for ((deg + 1)..(2 * deg + 1)) |m| {
            if (prod_iv[m].lo == 0.0 and prod_iv[m].hi == 0.0) continue;
            out.rem = RealInterval.add(out.rem, RealInterval.mul(prod_iv[m], t_span.powNat(m)));
        }

        // Cross remainder terms: `P_a(t) * rem_b + P_b(t) * rem_a + rem_a * rem_b`!
        var pa_only = a;
        pa_only.rem = RealInterval.exact(0.0);
        var pb_only = b;
        pb_only.rem = RealInterval.exact(0.0);
        const range_pa = pa_only.encloseRange();
        const range_pb = pb_only.encloseRange();

        out.rem = RealInterval.add(out.rem, RealInterval.mul(range_pa, b.rem));
        out.rem = RealInterval.add(out.rem, RealInterval.mul(range_pb, a.rem));
        out.rem = RealInterval.add(out.rem, RealInterval.mul(a.rem, b.rem));
        return out;
    }

    /// Composes `u(x) = u_0 + delta(x)` (`where delta(center) == 0`) with a univariate series
    /// `g(u) in sum_{j=0}^{deg} d_j * (u - u_0)^j + lagrange_rem`!
    fn composeSeries(u: TaylorModel1D, d_coeffs: [deg + 1]RealInterval, lagrange_rem: RealInterval) TaylorModel1D {
        var delta = u;
        delta.coeffs[0] = 0.0;
        // Horner evaluation in TaylorModel algebra:
        var acc = constant(u.domain, d_coeffs[deg]);
        var j: usize = deg;
        while (j > 0) {
            j -= 1;
            acc = add(mul(acc, delta), constant(u.domain, d_coeffs[j]));
        }
        acc.rem = RealInterval.add(acc.rem, lagrange_rem);
        return acc;
    }

    pub fn reciprocal(u: TaylorModel1D) TaylorModel1D {
        const u_range = u.encloseRange();
        if (u_range.empty or (u_range.lo <= 0.0 and u_range.hi >= 0.0)) {
            return constant(u.domain, RealInterval.div(RealInterval.exact(1.0), u_range));
        }
        const c0_val = u.coeffs[0];
        if (c0_val == 0.0) return constant(u.domain, RealInterval.div(RealInterval.exact(1.0), u_range));

        // `1 / (c0_val + d) = (1/c0_val) * sum_{j=0}^6 (-d / c0_val)^j + (-d)^7 / (u_xi^8)`!
        var d_coeffs: [deg + 1]RealInterval = undefined;
        var cur = RealInterval.div(RealInterval.exact(1.0), RealInterval.exact(c0_val));
        const neg_inv_u0 = RealInterval.neg(cur);
        for (0..(deg + 1)) |j| {
            d_coeffs[j] = cur;
            cur = RealInterval.mul(cur, neg_inv_u0);
        }
        var delta_tm = u;
        delta_tm.coeffs[0] = 0.0;
        const d_iv = delta_tm.encloseRange();
        const d7 = d_iv.powNat(deg + 1);
        const xi8 = u_range.powNat(deg + 2);
        const lagrange = RealInterval.neg(RealInterval.div(d7, xi8));
        const tm = composeSeries(u, d_coeffs, lagrange);
        if (!std.math.isFinite(tm.rem.lo) or !std.math.isFinite(tm.rem.hi)) {
            return constant(u.domain, RealInterval.div(RealInterval.exact(1.0), u_range));
        }
        return tm;
    }

    pub fn div(a: TaylorModel1D, b: TaylorModel1D) TaylorModel1D {
        return mul(a, reciprocal(b));
    }

    pub fn exp(u: TaylorModel1D) TaylorModel1D {
        const u_range = u.encloseRange();
        if (!std.math.isFinite(u_range.lo) or !std.math.isFinite(u_range.hi)) {
            return constant(u.domain, RealInterval.exp(u_range));
        }
        const c0_val = u.coeffs[0];
        const eu0 = RealInterval.exp(RealInterval.exact(c0_val));
        const inv_facts = [_]f64{
            1.0,
            1.0,
            1.0 / 2.0,
            1.0 / 6.0,
            1.0 / 24.0,
            1.0 / 120.0,
            1.0 / 720.0,
        };
        var d_coeffs: [deg + 1]RealInterval = undefined;
        for (0..(deg + 1)) |j| {
            const fj = if (j <= 2) RealInterval.exact(inv_facts[j]) else RealInterval.init(nextDown(inv_facts[j]), nextUp(inv_facts[j]));
            d_coeffs[j] = RealInterval.mul(eu0, fj);
        }
        var delta_tm = u;
        delta_tm.coeffs[0] = 0.0;
        const d_iv = delta_tm.encloseRange();
        const exp_xi = RealInterval.exp(RealInterval.hull(RealInterval.exact(c0_val), u_range));
        const f7 = RealInterval.init(nextDown(1.0 / 5040.0), nextUp(1.0 / 5040.0));
        const lagrange = RealInterval.mul(RealInterval.mul(exp_xi, f7), d_iv.powNat(deg + 1));
        return composeSeries(u, d_coeffs, lagrange);
    }

    pub fn log(u: TaylorModel1D) TaylorModel1D {
        const u_range = u.encloseRange();
        if (u_range.empty or u_range.lo <= 0.0 or !std.math.isFinite(u_range.hi)) {
            return constant(u.domain, RealInterval.log(u_range));
        }
        const c0_val = u.coeffs[0];
        if (c0_val <= 0.0) return constant(u.domain, RealInterval.log(u_range));

        var d_coeffs: [deg + 1]RealInterval = undefined;
        d_coeffs[0] = RealInterval.log(RealInterval.exact(c0_val));
        const inv_u0 = RealInterval.div(RealInterval.exact(1.0), RealInterval.exact(c0_val));
        var pow_inv = inv_u0;
        for (1..(deg + 1)) |j| {
            const jf: f64 = @floatFromInt(j);
            const sign: f64 = if ((j & 1) == 1) 1.0 else -1.0;
            d_coeffs[j] = RealInterval.div(RealInterval.mul(RealInterval.exact(sign), pow_inv), RealInterval.exact(jf));
            pow_inv = RealInterval.mul(pow_inv, inv_u0);
        }
        var delta_tm = u;
        delta_tm.coeffs[0] = 0.0;
        const d_iv = delta_tm.encloseRange();
        const xi_hull = RealInterval.hull(RealInterval.exact(c0_val), u_range);
        const lagrange = RealInterval.div(d_iv.powNat(deg + 1), RealInterval.mul(RealInterval.exact(7.0), xi_hull.powNat(deg + 1)));
        return composeSeries(u, d_coeffs, lagrange);
    }

    pub fn sin(u: TaylorModel1D) TaylorModel1D {
        const u_range = u.encloseRange();
        if (!std.math.isFinite(u_range.lo) or !std.math.isFinite(u_range.hi)) {
            return constant(u.domain, RealInterval.sin(u_range));
        }
        const c0_val = u.coeffs[0];
        const s0 = RealInterval.sin(RealInterval.exact(c0_val));
        const c0 = RealInterval.cos(RealInterval.exact(c0_val));
        const inv_facts = [_]f64{
            1.0,
            1.0,
            1.0 / 2.0,
            1.0 / 6.0,
            1.0 / 24.0,
            1.0 / 120.0,
            1.0 / 720.0,
        };
        var d_coeffs: [deg + 1]RealInterval = undefined;
        for (0..(deg + 1)) |j| {
            const base_trig = switch (j % 4) {
                0 => s0,
                1 => c0,
                2 => RealInterval.neg(s0),
                3 => RealInterval.neg(c0),
                else => unreachable,
            };
            const fj = if (j <= 2) RealInterval.exact(inv_facts[j]) else RealInterval.init(nextDown(inv_facts[j]), nextUp(inv_facts[j]));
            d_coeffs[j] = RealInterval.mul(base_trig, fj);
        }
        var delta_tm = u;
        delta_tm.coeffs[0] = 0.0;
        const d_iv = delta_tm.encloseRange();
        const f7 = RealInterval.init(nextDown(1.0 / 5040.0), nextUp(1.0 / 5040.0));
        const lagrange = RealInterval.mul(RealInterval.init(-1.0, 1.0), RealInterval.mul(f7, d_iv.powNat(deg + 1)));
        return composeSeries(u, d_coeffs, lagrange);
    }

    pub fn cos(u: TaylorModel1D) TaylorModel1D {
        const u_range = u.encloseRange();
        if (!std.math.isFinite(u_range.lo) or !std.math.isFinite(u_range.hi)) {
            return constant(u.domain, RealInterval.cos(u_range));
        }
        const c0_val = u.coeffs[0];
        const s0 = RealInterval.sin(RealInterval.exact(c0_val));
        const c0 = RealInterval.cos(RealInterval.exact(c0_val));
        const inv_facts = [_]f64{
            1.0,
            1.0,
            1.0 / 2.0,
            1.0 / 6.0,
            1.0 / 24.0,
            1.0 / 120.0,
            1.0 / 720.0,
        };
        var d_coeffs: [deg + 1]RealInterval = undefined;
        for (0..(deg + 1)) |j| {
            const base_trig = switch (j % 4) {
                0 => c0,
                1 => RealInterval.neg(s0),
                2 => RealInterval.neg(c0),
                3 => s0,
                else => unreachable,
            };
            const fj = if (j <= 2) RealInterval.exact(inv_facts[j]) else RealInterval.init(nextDown(inv_facts[j]), nextUp(inv_facts[j]));
            d_coeffs[j] = RealInterval.mul(base_trig, fj);
        }
        var delta_tm = u;
        delta_tm.coeffs[0] = 0.0;
        const d_iv = delta_tm.encloseRange();
        const f7 = RealInterval.init(nextDown(1.0 / 5040.0), nextUp(1.0 / 5040.0));
        const lagrange = RealInterval.mul(RealInterval.init(-1.0, 1.0), RealInterval.mul(f7, d_iv.powNat(deg + 1)));
        return composeSeries(u, d_coeffs, lagrange);
    }

    pub fn sqrt(u: TaylorModel1D) TaylorModel1D {
        const u_range = u.encloseRange();
        if (u_range.empty or u_range.lo <= 0.0 or !std.math.isFinite(u_range.hi)) {
            return constant(u.domain, RealInterval.sqrt(u_range));
        }
        const c0_val = u.coeffs[0];
        if (c0_val <= 0.0) return constant(u.domain, RealInterval.sqrt(u_range));

        // Generalized binomial series `(c0_val + d)^{1/2} = sqrt(c0_val) * sum_{j=0}^6 binom(1/2, j) (d / c0_val)^j`!
        var d_coeffs: [deg + 1]RealInterval = undefined;
        d_coeffs[0] = RealInterval.sqrt(RealInterval.exact(c0_val));
        const inv_u0 = RealInterval.div(RealInterval.exact(1.0), RealInterval.exact(c0_val));
        var cur_c = d_coeffs[0];
        for (1..(deg + 1)) |j| {
            // `c_j = c_{j-1} * (3 - 2j) / (2j * u0)`!
            const num: f64 = @floatFromInt(@as(i64, 3) - 2 * @as(i64, @intCast(j)));
            const den: f64 = @floatFromInt(2 * j);
            cur_c = RealInterval.mul(cur_c, RealInterval.mul(RealInterval.div(RealInterval.exact(num), RealInterval.exact(den)), inv_u0));
            d_coeffs[j] = cur_c;
        }
        var delta_tm = u;
        delta_tm.coeffs[0] = 0.0;
        const d_iv = delta_tm.encloseRange();
        const xi_hull = RealInterval.hull(RealInterval.exact(c0_val), u_range);
        // `|binom(1/2, 7)| = 33 / 2048` and `xi^{-13/2} = 1 / (xi^6 * sqrt(xi))`!
        const bin7 = RealInterval.div(RealInterval.exact(33.0), RealInterval.exact(2048.0));
        const denom_xi = RealInterval.mul(xi_hull.powNat(6), RealInterval.sqrt(xi_hull));
        const lagrange = RealInterval.mul(RealInterval.init(-1.0, 1.0), RealInterval.mul(bin7, RealInterval.div(d_iv.powNat(7), denom_xi)));
        return composeSeries(u, d_coeffs, lagrange);
    }

    pub fn rsqrt(u: TaylorModel1D) TaylorModel1D {
        return reciprocal(sqrt(u));
    }

    pub fn sigmoid(u: TaylorModel1D) TaylorModel1D {
        const one = constant(u.domain, RealInterval.exact(1.0));
        return div(one, add(one, exp(neg(u))));
    }

    pub fn tanh(u: TaylorModel1D) TaylorModel1D {
        const one = constant(u.domain, RealInterval.exact(1.0));
        const two = constant(u.domain, RealInterval.exact(2.0));
        return sub(div(two, add(one, exp(mul(constant(u.domain, RealInterval.exact(-2.0)), u)))), one);
    }

    pub fn silu(u: TaylorModel1D) TaylorModel1D {
        return mul(u, sigmoid(u));
    }
};

// ===========================================================================
// Multivariate Quadratic `TaylorModelND` (`2D`–`6D` + Outward Bernstein Hull)
// ===========================================================================

pub const TaylorModelND = struct {
    pub const max_dim: usize = 6;

    dim: u8,
    domain: [max_dim]RealInterval,
    c0: f64,
    lin: [max_dim]f64,
    /// Upper-triangular quadratic coefficients `quad[i][j]` (`0 <= i <= j < dim`) for `z_i * z_j`.
    quad: [max_dim][max_dim]f64,
    /// Rigorous outward-rounded IEEE-754 interval remainder enclosing all degree >= 3 truncation & rounding errors.
    rem: RealInterval,

    pub fn zero(domains: []const RealInterval) TaylorModelND {
        const d: usize = @min(domains.len, max_dim);
        var dom_arr: [max_dim]RealInterval = [_]RealInterval{RealInterval.exact(0.0)} ** max_dim;
        for (0..d) |i| dom_arr[i] = domains[i];
        return .{
            .dim = @intCast(d),
            .domain = dom_arr,
            .c0 = 0.0,
            .lin = [_]f64{0.0} ** max_dim,
            .quad = [_][max_dim]f64{[_]f64{0.0} ** max_dim} ** max_dim,
            .rem = RealInterval.exact(0.0),
        };
    }

    pub fn constant(domains: []const RealInterval, iv: RealInterval) TaylorModelND {
        var out = zero(domains);
        if (iv.empty or !std.math.isFinite(iv.lo) or !std.math.isFinite(iv.hi)) {
            out.rem = iv;
            return out;
        }
        const mid = iv.midpoint();
        out.c0 = mid;
        out.rem = RealInterval.init(subDown(iv.lo, mid), subUp(iv.hi, mid));
        return out;
    }

    pub fn variable(domains: []const RealInterval, var_idx: usize) TaylorModelND {
        if (var_idx >= domains.len) return constant(domains, RealInterval.entire);
        const d: usize = @min(domains.len, max_dim);
        // Sound interval-remainder fallback when `var_idx >= max_dim` (`>= 7` independent variables):
        if (var_idx >= d) return constant(domains, domains[var_idx]);
        const dom = domains[var_idx];
        if (dom.empty or !std.math.isFinite(dom.lo) or !std.math.isFinite(dom.hi)) {
            return constant(domains, dom);
        }
        var out = zero(domains);
        const center = dom.midpoint();
        const r_lo = subDown(dom.lo, center);
        const r_hi = subUp(dom.hi, center);
        const rad = @max(-r_lo, r_hi);
        out.c0 = center;
        out.lin[var_idx] = rad;
        return out;
    }

    fn assignCoeffSigned(rem: *RealInterval, iv: RealInterval) f64 {
        if (iv.empty or !std.math.isFinite(iv.lo) or !std.math.isFinite(iv.hi)) {
            rem.* = RealInterval.whole_line;
            return 0.0;
        }
        const m = iv.midpoint();
        const err_mag = @max(subUp(m, iv.lo), subUp(iv.hi, m));
        rem.* = RealInterval.add(rem.*, RealInterval.init(-err_mag, err_mag));
        return m;
    }

    fn assignCoeffNonNegBasis(rem: *RealInterval, iv: RealInterval) f64 {
        if (iv.empty or !std.math.isFinite(iv.lo) or !std.math.isFinite(iv.hi)) {
            rem.* = RealInterval.whole_line;
            return 0.0;
        }
        const m = iv.midpoint();
        const d_lo = subDown(iv.lo, m);
        const d_hi = subUp(iv.hi, m);
        // Basis `z_i^2 in [0, 1]`: `[d_lo, d_hi] * [0, 1] = [min(0, d_lo), max(0, d_hi)]`.
        rem.* = RealInterval.add(rem.*, RealInterval.init(@min(0.0, d_lo), @max(0.0, d_hi)));
        return m;
    }

    pub fn encloseLinearPart(self: *const TaylorModelND) RealInterval {
        const d: usize = self.dim;
        var mag: f64 = 0.0;
        for (0..d) |i| {
            mag = addUp(mag, @abs(self.lin[i]));
        }
        return RealInterval.init(-mag, mag);
    }

    pub fn encloseQuadPart(self: *const TaylorModelND) RealInterval {
        const d: usize = self.dim;
        var lo: f64 = 0.0;
        var hi: f64 = 0.0;
        for (0..d) |i| {
            const qii = self.quad[i][i];
            if (qii >= 0.0) {
                hi = addUp(hi, qii);
            } else {
                lo = addDown(lo, qii);
            }
            for ((i + 1)..d) |j| {
                const aq = @abs(self.quad[i][j]);
                lo = subDown(lo, aq);
                hi = addUp(hi, aq);
            }
        }
        return RealInterval.init(lo, hi);
    }

    /// Computes a tight outward-rounded enclosure of `T(z)` over `z in [-1, 1]^dim` by intersecting:
    ///   1. Completed-square exact diagonal quadratics + off-diagonal cross bounds (`all dim <= 6`), and
    ///   2. Exact multivariate degree-2 Bernstein control-point convex hull (`for dim <= 4`, `3^dim <= 81` points!),
    /// then adding the outward interval remainder `self.rem`!
    pub fn encloseRange(self: *const TaylorModelND) RealInterval {
        if (self.rem.empty) return RealInterval.empty_set;
        if (!std.math.isFinite(self.rem.lo) or !std.math.isFinite(self.rem.hi)) {
            return RealInterval.whole_line;
        }
        const d: usize = self.dim;

        // 1. Completed-square bound on each coordinate `c_i * z_i + q_{ii} * z_i^2` over `[-1, 1]` + cross terms!
        var sq_iv = RealInterval.exact(self.c0);
        for (0..d) |i| {
            const ci = self.lin[i];
            const qii = self.quad[i][i];
            const v_m1 = RealInterval.add(RealInterval.exact(-ci), RealInterval.exact(qii));
            const v_p1 = RealInterval.add(RealInterval.exact(ci), RealInterval.exact(qii));
            var d_iv = RealInterval.hull(v_m1, v_p1);
            if (qii != 0.0) {
                const two_q = RealInterval.mul(RealInterval.exact(2.0), RealInterval.exact(qii));
                const z_star = RealInterval.div(RealInterval.exact(-ci), two_q);
                const in_unit = RealInterval.intersect(z_star, RealInterval.init(-1.0, 1.0));
                if (!in_unit.empty) {
                    const four_q = RealInterval.mul(RealInterval.exact(4.0), RealInterval.exact(qii));
                    const v_star = RealInterval.div(RealInterval.neg(RealInterval.sqr(RealInterval.exact(ci))), four_q);
                    d_iv = RealInterval.hull(d_iv, v_star);
                }
            }
            sq_iv = RealInterval.add(sq_iv, d_iv);
            for ((i + 1)..d) |j| {
                const aq = @abs(self.quad[i][j]);
                sq_iv = RealInterval.add(sq_iv, RealInterval.init(-aq, aq));
            }
        }

        // 2. Exact tensorized degree-2 Bernstein control net on `[-1, 1]^d` (`d in 1..4`: `3^d <= 81` points)!
        //    Every Bernstein basis weight `w_1(a) in {-1, 0, +1}` and `w_2(a) in {+1, -1, +1}` is a pure sign,
        //    so each control point needs ZERO floating-point multiplications — only exact sign flips + `addDown`/`addUp`!
        var poly_iv = sq_iv;
        if (d >= 1 and d <= 4) {
            var num_pts: usize = 1;
            for (0..d) |_| num_pts *= 3;

            var bern_lo: f64 = std.math.inf(f64);
            var bern_hi: f64 = -std.math.inf(f64);

            for (0..num_pts) |p_idx| {
                var code = p_idx;
                var alpha: [4]u8 = .{ 0, 0, 0, 0 };
                for (0..d) |i| {
                    alpha[i] = @intCast(code % 3);
                    code /= 3;
                }
                var b_lo = self.c0;
                var b_hi = self.c0;
                for (0..d) |i| {
                    const ai = alpha[i];
                    // Linear weight `w_1`: `-1` (0), `0` (1), `+1` (2)
                    if (ai == 0) {
                        b_lo = addDown(b_lo, -self.lin[i]);
                        b_hi = addUp(b_hi, -self.lin[i]);
                    } else if (ai == 2) {
                        b_lo = addDown(b_lo, self.lin[i]);
                        b_hi = addUp(b_hi, self.lin[i]);
                    }
                    // Diagonal quadratic weight `w_2`: `+1` (0), `-1` (1), `+1` (2)
                    const q_diag = if (ai == 1) -self.quad[i][i] else self.quad[i][i];
                    b_lo = addDown(b_lo, q_diag);
                    b_hi = addUp(b_hi, q_diag);

                    // Cross quadratic weight `w_1(ai) * w_1(aj)` (`non-zero iff both != 1`)
                    if (ai != 1) {
                        const si: f64 = if (ai == 0) -1.0 else 1.0;
                        for ((i + 1)..d) |j| {
                            const aj = alpha[j];
                            if (aj != 1) {
                                const sj: f64 = if (aj == 0) -1.0 else 1.0;
                                const term = (si * sj) * self.quad[i][j];
                                b_lo = addDown(b_lo, term);
                                b_hi = addUp(b_hi, term);
                            }
                        }
                    }
                }
                if (b_lo < bern_lo) bern_lo = b_lo;
                if (b_hi > bern_hi) bern_hi = b_hi;
            }
            poly_iv = RealInterval.intersect(poly_iv, RealInterval.init(bern_lo, bern_hi));
        }

        return RealInterval.add(poly_iv, self.rem);
    }

    pub fn neg(a: TaylorModelND) TaylorModelND {
        var out = a;
        out.c0 = -a.c0;
        for (0..a.dim) |i| {
            out.lin[i] = -a.lin[i];
            for (i..a.dim) |j| out.quad[i][j] = -a.quad[i][j];
        }
        out.rem = RealInterval.neg(a.rem);
        return out;
    }

    pub fn add(a: TaylorModelND, b: TaylorModelND) TaylorModelND {
        const d: usize = a.dim;
        var out = zero(a.domain[0..d]);
        out.rem = RealInterval.add(a.rem, b.rem);
        const c0_iv = RealInterval.add(RealInterval.exact(a.c0), RealInterval.exact(b.c0));
        out.c0 = c0_iv.midpoint();
        out.rem = RealInterval.add(out.rem, RealInterval.init(subDown(c0_iv.lo, out.c0), subUp(c0_iv.hi, out.c0)));

        for (0..d) |i| {
            const l_iv = RealInterval.add(RealInterval.exact(a.lin[i]), RealInterval.exact(b.lin[i]));
            out.lin[i] = assignCoeffSigned(&out.rem, l_iv);
            const qd_iv = RealInterval.add(RealInterval.exact(a.quad[i][i]), RealInterval.exact(b.quad[i][i]));
            out.quad[i][i] = assignCoeffNonNegBasis(&out.rem, qd_iv);
            for ((i + 1)..d) |j| {
                const qc_iv = RealInterval.add(RealInterval.exact(a.quad[i][j]), RealInterval.exact(b.quad[i][j]));
                out.quad[i][j] = assignCoeffSigned(&out.rem, qc_iv);
            }
        }
        return out;
    }

    pub fn sub(a: TaylorModelND, b: TaylorModelND) TaylorModelND {
        return add(a, neg(b));
    }

    pub fn scaleIv(a: TaylorModelND, sc: RealInterval) TaylorModelND {
        const d: usize = a.dim;
        if (sc.empty or !std.math.isFinite(sc.lo) or !std.math.isFinite(sc.hi)) {
            return constant(a.domain[0..d], RealInterval.mul(a.encloseRange(), sc));
        }
        var out = zero(a.domain[0..d]);
        out.rem = RealInterval.mul(a.rem, sc);
        const c0_iv = RealInterval.mul(RealInterval.exact(a.c0), sc);
        out.c0 = c0_iv.midpoint();
        out.rem = RealInterval.add(out.rem, RealInterval.init(subDown(c0_iv.lo, out.c0), subUp(c0_iv.hi, out.c0)));

        for (0..d) |i| {
            out.lin[i] = assignCoeffSigned(&out.rem, RealInterval.mul(RealInterval.exact(a.lin[i]), sc));
            out.quad[i][i] = assignCoeffNonNegBasis(&out.rem, RealInterval.mul(RealInterval.exact(a.quad[i][i]), sc));
            for ((i + 1)..d) |j| {
                out.quad[i][j] = assignCoeffSigned(&out.rem, RealInterval.mul(RealInterval.exact(a.quad[i][j]), sc));
            }
        }
        return out;
    }

    pub fn mul(a: TaylorModelND, b: TaylorModelND) TaylorModelND {
        const d: usize = a.dim;
        const ra = a.encloseRange();
        const rb = b.encloseRange();
        if (!std.math.isFinite(ra.lo) or !std.math.isFinite(ra.hi) or !std.math.isFinite(rb.lo) or !std.math.isFinite(rb.hi)) {
            return constant(a.domain[0..d], RealInterval.mul(ra, rb));
        }

        var out = zero(a.domain[0..d]);
        const ca = RealInterval.exact(a.c0);
        const cb = RealInterval.exact(b.c0);

        const c0_iv = RealInterval.mul(ca, cb);
        out.c0 = c0_iv.midpoint();
        out.rem = RealInterval.init(subDown(c0_iv.lo, out.c0), subUp(c0_iv.hi, out.c0));

        for (0..d) |i| {
            const ai = RealInterval.exact(a.lin[i]);
            const bi = RealInterval.exact(b.lin[i]);
            const l_iv = RealInterval.add(RealInterval.mul(ca, bi), RealInterval.mul(cb, ai));
            out.lin[i] = assignCoeffSigned(&out.rem, l_iv);

            const qd_iv = RealInterval.add(
                RealInterval.add(RealInterval.mul(ca, RealInterval.exact(b.quad[i][i])), RealInterval.mul(cb, RealInterval.exact(a.quad[i][i]))),
                RealInterval.mul(ai, bi),
            );
            out.quad[i][i] = assignCoeffNonNegBasis(&out.rem, qd_iv);

            for ((i + 1)..d) |j| {
                const aj = RealInterval.exact(a.lin[j]);
                const bj = RealInterval.exact(b.lin[j]);
                const cross_lin = RealInterval.add(RealInterval.mul(ai, bj), RealInterval.mul(aj, bi));
                const cross_q = RealInterval.add(
                    RealInterval.mul(ca, RealInterval.exact(b.quad[i][j])),
                    RealInterval.mul(cb, RealInterval.exact(a.quad[i][j])),
                );
                out.quad[i][j] = assignCoeffSigned(&out.rem, RealInterval.add(cross_q, cross_lin));
            }
        }

        // Enclose cubic (`L_A * Q_B + Q_A * L_B`), quartic (`Q_A * Q_B`), and interval remainder cross-terms!
        const la = a.encloseLinearPart();
        const qa = a.encloseQuadPart();
        const lb = b.encloseLinearPart();
        const qb = b.encloseQuadPart();

        var pa_only = a;
        pa_only.rem = RealInterval.exact(0.0);
        const pa_range = pa_only.encloseRange();

        const deg34 = RealInterval.add(
            RealInterval.add(RealInterval.mul(la, qb), RealInterval.mul(qa, lb)),
            RealInterval.mul(qa, qb),
        );
        const rem_cross = RealInterval.add(RealInterval.mul(pa_range, b.rem), RealInterval.mul(a.rem, rb));
        out.rem = RealInterval.add(out.rem, RealInterval.add(deg34, rem_cross));
        return out;
    }

    pub fn composeSeries2(
        u: TaylorModelND,
        d0: RealInterval,
        d1: RealInterval,
        d2: RealInterval,
        lagrange3: RealInterval,
    ) TaylorModelND {
        const d: usize = u.dim;
        var delta = u;
        delta.c0 = 0.0;
        const delta_sq = mul(delta, delta);
        const t0 = constant(u.domain[0..d], d0);
        const t1 = scaleIv(delta, d1);
        const t2 = scaleIv(delta_sq, d2);
        var out = add(t0, add(t1, t2));
        out.rem = RealInterval.add(out.rem, lagrange3);
        return out;
    }

    pub fn reciprocal(u: TaylorModelND) TaylorModelND {
        const d: usize = u.dim;
        const u_range = u.encloseRange();
        if (u_range.empty or u_range.contains(0.0) or !std.math.isFinite(u_range.lo) or !std.math.isFinite(u_range.hi)) {
            return constant(u.domain[0..d], RealInterval.div(RealInterval.exact(1.0), u_range));
        }
        if (u.c0 == 0.0) return constant(u.domain[0..d], RealInterval.div(RealInterval.exact(1.0), u_range));
        const inv0 = RealInterval.div(RealInterval.exact(1.0), RealInterval.exact(u.c0));
        const d1 = RealInterval.neg(RealInterval.sqr(inv0));
        const d2 = inv0.powNat(3);
        var delta = u;
        delta.c0 = 0.0;
        const d_iv = delta.encloseRange();
        const xi = RealInterval.hull(RealInterval.exact(u.c0), u_range);
        if (xi.contains(0.0)) return constant(u.domain[0..d], RealInterval.div(RealInterval.exact(1.0), u_range));
        // `g'''(xi) / 6 = -1 / xi^4`
        const lag3 = RealInterval.neg(RealInterval.div(d_iv.powNat(3), xi.powNat(4)));
        return composeSeries2(u, inv0, d1, d2, lag3);
    }

    pub fn div(a: TaylorModelND, b: TaylorModelND) TaylorModelND {
        const b_range = b.encloseRange();
        if (b_range.empty or b_range.contains(0.0)) {
            return constant(a.domain[0..a.dim], RealInterval.div(a.encloseRange(), b_range));
        }
        return mul(a, reciprocal(b));
    }

    pub fn exp(u: TaylorModelND) TaylorModelND {
        const d: usize = u.dim;
        const u_range = u.encloseRange();
        if (u_range.empty or !std.math.isFinite(u_range.lo) or !std.math.isFinite(u_range.hi) or u_range.hi > 600.0) {
            return constant(u.domain[0..d], RealInterval.exp(u_range));
        }
        const e0 = RealInterval.exp(RealInterval.exact(u.c0));
        const half = RealInterval.exact(0.5);
        const f6_iv = RealInterval.init(nextDown(1.0 / 6.0), nextUp(1.0 / 6.0));
        var delta = u;
        delta.c0 = 0.0;
        const d_iv = delta.encloseRange();
        const xi = RealInterval.hull(RealInterval.exact(u.c0), u_range);
        const lag3 = RealInterval.mul(RealInterval.mul(RealInterval.exp(xi), f6_iv), d_iv.powNat(3));
        return composeSeries2(u, e0, e0, RealInterval.mul(e0, half), lag3);
    }

    pub fn log(u: TaylorModelND) TaylorModelND {
        const d: usize = u.dim;
        const u_range = u.encloseRange();
        if (u_range.empty or u_range.lo <= 0.0 or !std.math.isFinite(u_range.hi) or u.c0 <= 0.0) {
            return constant(u.domain[0..d], RealInterval.log(u_range));
        }
        const l0 = RealInterval.log(RealInterval.exact(u.c0));
        const inv0 = RealInterval.div(RealInterval.exact(1.0), RealInterval.exact(u.c0));
        const d2 = RealInterval.mul(RealInterval.exact(-0.5), RealInterval.sqr(inv0));
        var delta = u;
        delta.c0 = 0.0;
        const d_iv = delta.encloseRange();
        const xi = RealInterval.hull(RealInterval.exact(u.c0), u_range);
        const f3_iv = RealInterval.init(nextDown(1.0 / 3.0), nextUp(1.0 / 3.0));
        const lag3 = RealInterval.mul(f3_iv, RealInterval.div(d_iv.powNat(3), xi.powNat(3)));
        return composeSeries2(u, l0, inv0, d2, lag3);
    }

    pub fn sin(u: TaylorModelND) TaylorModelND {
        const d: usize = u.dim;
        const u_range = u.encloseRange();
        if (u_range.empty or !std.math.isFinite(u_range.lo) or !std.math.isFinite(u_range.hi)) {
            return constant(u.domain[0..d], RealInterval.sin(u_range));
        }
        const s0 = RealInterval.sin(RealInterval.exact(u.c0));
        const c0 = RealInterval.cos(RealInterval.exact(u.c0));
        const d2 = RealInterval.mul(RealInterval.exact(-0.5), s0);
        var delta = u;
        delta.c0 = 0.0;
        const d_iv = delta.encloseRange();
        const xi = RealInterval.hull(RealInterval.exact(u.c0), u_range);
        const f6_iv = RealInterval.init(nextDown(1.0 / 6.0), nextUp(1.0 / 6.0));
        const lag3 = RealInterval.mul(RealInterval.neg(RealInterval.cos(xi)), RealInterval.mul(f6_iv, d_iv.powNat(3)));
        return composeSeries2(u, s0, c0, d2, lag3);
    }

    pub fn cos(u: TaylorModelND) TaylorModelND {
        const d: usize = u.dim;
        const u_range = u.encloseRange();
        if (u_range.empty or !std.math.isFinite(u_range.lo) or !std.math.isFinite(u_range.hi)) {
            return constant(u.domain[0..d], RealInterval.cos(u_range));
        }
        const s0 = RealInterval.sin(RealInterval.exact(u.c0));
        const c0 = RealInterval.cos(RealInterval.exact(u.c0));
        const d1 = RealInterval.neg(s0);
        const d2 = RealInterval.mul(RealInterval.exact(-0.5), c0);
        var delta = u;
        delta.c0 = 0.0;
        const d_iv = delta.encloseRange();
        const xi = RealInterval.hull(RealInterval.exact(u.c0), u_range);
        const f6_iv = RealInterval.init(nextDown(1.0 / 6.0), nextUp(1.0 / 6.0));
        const lag3 = RealInterval.mul(RealInterval.sin(xi), RealInterval.mul(f6_iv, d_iv.powNat(3)));
        return composeSeries2(u, c0, d1, d2, lag3);
    }

    pub fn sqrt(u: TaylorModelND) TaylorModelND {
        const d: usize = u.dim;
        const u_range = u.encloseRange();
        if (u_range.empty or u_range.lo <= 0.0 or !std.math.isFinite(u_range.hi) or u.c0 <= 0.0) {
            return constant(u.domain[0..d], RealInterval.sqrt(u_range));
        }
        const s0 = RealInterval.sqrt(RealInterval.exact(u.c0));
        const d1 = RealInterval.div(RealInterval.exact(0.5), s0);
        const d2 = RealInterval.div(RealInterval.exact(-0.125), RealInterval.mul(RealInterval.exact(u.c0), s0));
        var delta = u;
        delta.c0 = 0.0;
        const d_iv = delta.encloseRange();
        const xi = RealInterval.hull(RealInterval.exact(u.c0), u_range);
        // `g'''(xi) / 6 = (3/8 * xi^{-5/2}) / 6 = (1/16) / (xi^2 * sqrt(xi))`
        const denom = RealInterval.mul(xi.powNat(2), RealInterval.sqrt(xi));
        const lag3 = RealInterval.mul(RealInterval.exact(0.0625), RealInterval.div(d_iv.powNat(3), denom));
        return composeSeries2(u, s0, d1, d2, lag3);
    }

    pub fn rsqrt(u: TaylorModelND) TaylorModelND {
        const d: usize = u.dim;
        const u_range = u.encloseRange();
        if (u_range.empty or u_range.lo <= 0.0 or !std.math.isFinite(u_range.hi) or u.c0 <= 0.0) {
            return constant(u.domain[0..d], RealInterval.rsqrt(u_range));
        }
        const r0 = RealInterval.rsqrt(RealInterval.exact(u.c0));
        const d1 = RealInterval.mul(RealInterval.exact(-0.5), r0.powNat(3));
        const d2 = RealInterval.mul(RealInterval.exact(0.375), r0.powNat(5));
        var delta = u;
        delta.c0 = 0.0;
        const d_iv = delta.encloseRange();
        const xi = RealInterval.hull(RealInterval.exact(u.c0), u_range);
        const r_xi = RealInterval.rsqrt(xi);
        // `g'''(xi) / 6 = (-15/8 * xi^{-7/2}) / 6 = -5/16 * rsqrt(xi)^7`
        const lag3 = RealInterval.mul(RealInterval.exact(-0.3125), RealInterval.mul(r_xi.powNat(7), d_iv.powNat(3)));
        return composeSeries2(u, r0, d1, d2, lag3);
    }

    pub fn sigmoid(u: TaylorModelND) TaylorModelND {
        const d: usize = u.dim;
        const u_range = u.encloseRange();
        if (u_range.empty or !std.math.isFinite(u_range.lo) or !std.math.isFinite(u_range.hi)) {
            return constant(u.domain[0..d], RealInterval.sigmoid(u_range));
        }
        const s0 = RealInterval.sigmoid(RealInterval.exact(u.c0));
        const one = RealInterval.exact(1.0);
        const d1 = RealInterval.mul(s0, RealInterval.sub(one, s0));
        const d2 = RealInterval.mul(RealInterval.exact(0.5), RealInterval.mul(d1, RealInterval.sub(one, RealInterval.mul(RealInterval.exact(2.0), s0))));
        var delta = u;
        delta.c0 = 0.0;
        const d_iv = delta.encloseRange();
        const xi = RealInterval.hull(RealInterval.exact(u.c0), u_range);
        const s_xi = RealInterval.sigmoid(xi);
        const sp_xi = RealInterval.mul(s_xi, RealInterval.sub(one, s_xi));
        const poly_s = RealInterval.add(
            RealInterval.sub(one, RealInterval.mul(RealInterval.exact(6.0), s_xi)),
            RealInterval.mul(RealInterval.exact(6.0), RealInterval.sqr(s_xi)),
        );
        const f6_iv = RealInterval.init(nextDown(1.0 / 6.0), nextUp(1.0 / 6.0));
        const lag3 = RealInterval.mul(f6_iv, RealInterval.mul(RealInterval.mul(sp_xi, poly_s), d_iv.powNat(3)));
        return composeSeries2(u, s0, d1, d2, lag3);
    }

    pub fn tanh(u: TaylorModelND) TaylorModelND {
        const d: usize = u.dim;
        const u_range = u.encloseRange();
        if (u_range.empty or !std.math.isFinite(u_range.lo) or !std.math.isFinite(u_range.hi)) {
            return constant(u.domain[0..d], RealInterval.tanh(u_range));
        }
        const t0 = RealInterval.tanh(RealInterval.exact(u.c0));
        const one = RealInterval.exact(1.0);
        const sech2_0 = RealInterval.sub(one, RealInterval.sqr(t0));
        const d1 = sech2_0;
        const d2 = RealInterval.neg(RealInterval.mul(t0, sech2_0));
        var delta = u;
        delta.c0 = 0.0;
        const d_iv = delta.encloseRange();
        const xi = RealInterval.hull(RealInterval.exact(u.c0), u_range);
        const t_xi = RealInterval.tanh(xi);
        const sech2_xi = RealInterval.sub(one, RealInterval.sqr(t_xi));
        const factor = RealInterval.sub(RealInterval.mul(RealInterval.exact(3.0), RealInterval.sqr(t_xi)), one);
        const f3_iv = RealInterval.init(nextDown(1.0 / 3.0), nextUp(1.0 / 3.0));
        // `tanh'''(xi) / 6 = -2 * sech^2 * (1 - 3*t^2) / 6 = (1/3) * sech^2 * (3*t^2 - 1)`
        const lag3 = RealInterval.mul(f3_iv, RealInterval.mul(RealInterval.mul(sech2_xi, factor), d_iv.powNat(3)));
        return composeSeries2(u, t0, d1, d2, lag3);
    }

    pub fn silu(u: TaylorModelND) TaylorModelND {
        return mul(u, sigmoid(u));
    }
};
// ===========================================================================
// Symbolic `QF_NRA_TRANS` DAG, Exact Derivative/MVT Contractor, & Adaptive Solver
// ===========================================================================

pub const TransNodeId = u32;

pub const UnaryOp = enum(u8) {
    neg,
    abs,
    sqrt,
    exp,
    log,
    tanh,
    sigmoid,
    silu,
    rsqrt,
    sin,
    cos,
};

pub const BinaryOp = enum(u8) {
    add,
    sub,
    mul,
    div,
    min,
    max,
};

pub const BinaryPayload = struct {
    lhs: TransNodeId,
    rhs: TransNodeId,
};

pub const TransNode = union(enum) {
    constant: RealInterval,
    variable: u32,
    unary: struct {
        op: UnaryOp,
        arg: TransNodeId,
    },
    binary: struct {
        op: BinaryOp,
        lhs: TransNodeId,
        rhs: TransNodeId,
    },
};

pub const CmpKind = enum(u8) {
    le, // expr <= 0
    lt, // expr < 0
    eq, // expr == 0
    ne, // expr != 0
};

pub const TransAtom = struct {
    expr: TransNodeId,
    kind: CmpKind,
    req_node: ?TransNodeId = null,
};

/// Exact derivative enclosure `f'(I)` for Mean-Value / Lipschitz difference tightening!
pub fn evalUnaryDeriv(op: UnaryOp, arg_iv: RealInterval) RealInterval {
    if (arg_iv.empty) return RealInterval.empty_set;
    return switch (op) {
        .neg => RealInterval.exact(-1.0),
        .abs => if (arg_iv.lo >= 0.0)
            RealInterval.exact(1.0)
        else if (arg_iv.hi <= 0.0)
            RealInterval.exact(-1.0)
        else
            RealInterval.init(-1.0, 1.0),
        .sqrt => blk: {
            if (arg_iv.lo <= 0.0) break :blk RealInterval.init(0.0, std.math.inf(f64));
            break :blk RealInterval.div(RealInterval.exact(0.5), RealInterval.sqrt(arg_iv));
        },
        .exp => RealInterval.exp(arg_iv),
        .log => if (arg_iv.lo <= 0.0)
            RealInterval.init(0.0, std.math.inf(f64))
        else
            RealInterval.div(RealInterval.exact(1.0), arg_iv),
        .tanh => blk: {
            // `tanh'(x) = 1 - tanh(x)^2 in [0, 1]` (single occurrence of `tanh`!)
            const t_iv = RealInterval.tanh(arg_iv);
            const raw = RealInterval.sub(RealInterval.exact(1.0), RealInterval.sqr(t_iv));
            break :blk RealInterval.init(@max(0.0, raw.lo), @min(1.0, raw.hi));
        },
        .sigmoid => blk: {
            // `sigmoid'(x) = s(1 - s) = 0.25 - (s - 0.5)^2 in [0, 0.25]` (single occurrence of `s`!)
            const s_iv = RealInterval.sigmoid(arg_iv);
            const centered = RealInterval.sub(s_iv, RealInterval.exact(0.5));
            const raw = RealInterval.sub(RealInterval.exact(0.25), RealInterval.sqr(centered));
            break :blk RealInterval.init(@max(0.0, raw.lo), @min(0.25, raw.hi));
        },
        .silu => blk: {
            // `silu'(x) = s(x) + x * s(x) * s(-x)`:
            // Unique global extrema at `+-x_c` (`x_c = 2.3993572805...`) with `silu'(+-x_c) in [-0.09983933, +1.09983933]`!
            const XC_LO: f64 = 2.399357280;
            const XC_HI: f64 = 2.399357282;
            const D_MAX_HI: f64 = 1.099839321;
            const D_MIN_LO: f64 = -0.099839321;
            const evalPt = struct {
                fn at(x: f64) RealInterval {
                    if (x == -std.math.inf(f64)) return RealInterval.exact(0.0);
                    if (x == std.math.inf(f64)) return RealInterval.exact(1.0);
                    if (x == 0.0) return RealInterval.exact(0.5);
                    if (x < -760.0) return RealInterval.init(-std.math.floatTrueMin(f64), 0.0);
                    if (x > 760.0) return RealInterval.init(1.0, nextUp(1.0));
                    if (x < -40.0) {
                        // Exact log-shifted negative tail `silu'(x) = (e^{2x} - e^{x + ln(-1 - x)}) / (1 + e^x)^2`!
                        const m1mx = RealInterval.sub(RealInterval.exact(-1.0), RealInterval.exact(x));
                        const e_neg_term = RealInterval.exp(RealInterval.add(RealInterval.exact(x), RealInterval.log(m1mx)));
                        const ex = RealInterval.exp(RealInterval.exact(x));
                        const e2x = RealInterval.sqr(ex);
                        const denom = RealInterval.sqr(RealInterval.add(RealInterval.exact(1.0), ex));
                        return RealInterval.div(RealInterval.sub(e2x, e_neg_term), denom);
                    }
                    const s_pos = RealInterval.sigmoid(RealInterval.exact(x));
                    const s_neg = RealInterval.sigmoid(RealInterval.exact(-x));
                    if (x < 0.0) {
                        return RealInterval.mul(
                            s_pos,
                            RealInterval.add(RealInterval.exact(1.0), RealInterval.mul(RealInterval.exact(x), s_neg)),
                        );
                    }
                    // Cancellation-free positive form: `1 + (x * s(x) - 1) * s(-x)`!
                    return RealInterval.add(
                        RealInterval.exact(1.0),
                        RealInterval.mul(
                            RealInterval.sub(RealInterval.mul(RealInterval.exact(x), s_pos), RealInterval.exact(1.0)),
                            s_neg,
                        ),
                    );
                }
            }.at;
            var res = RealInterval.hull(evalPt(arg_iv.lo), evalPt(arg_iv.hi));
            if (!RealInterval.intersect(arg_iv, RealInterval.init(XC_LO, XC_HI)).empty) {
                res.hi = @max(res.hi, D_MAX_HI);
            }
            if (!RealInterval.intersect(arg_iv, RealInterval.init(-XC_HI, -XC_LO)).empty) {
                res.lo = @min(res.lo, D_MIN_LO);
            }
            res.lo = @max(res.lo, D_MIN_LO);
            res.hi = @min(res.hi, D_MAX_HI);
            break :blk res;
        },
        .rsqrt => blk: {
            if (arg_iv.lo <= 0.0) break :blk RealInterval.init(-std.math.inf(f64), 0.0);
            const r = RealInterval.rsqrt(arg_iv);
            break :blk RealInterval.mul(RealInterval.exact(-0.5), r.powNat(3));
        },
        .sin => RealInterval.cos(arg_iv),
        .cos => RealInterval.neg(RealInterval.sin(arg_iv)),
    };
}

pub const BoundCheckResult = struct {
    proved: bool,
    enclosure: RealInterval,
};

pub const OptDirection = enum(u8) {
    minimize,
    maximize,
};

pub const OptStatus = enum(u8) {
    /// At least one concrete witness point was proved to satisfy all constraints; `opt_bounds` soundly brackets `f*`.
    sat,
    /// Every region of the search domain was proved to violate at least one constraint (`empty feasible set`).
    unsat,
    /// Neither proved feasible nor proved infeasible within subdivision budget / interval precision.
    unknown,
};

pub const OptTransResult = struct {
    status: OptStatus = .unknown,
    /// True iff `status == .sat` (a verified feasible witness point exists).
    feasible: bool = false,
    /// True iff unsplit/budget-limited regions remained or `opt_bounds.width() > tol`.
    incomplete: bool = false,
    /// When `status == .sat`, rigorous outward bracket `[lo, hi]` guaranteed to contain `f*`.
    /// When `status == .unsat`, `RealInterval.empty_set`.
    /// When `status == .unknown`, outward hull over unrefuted regions (unverified conditional range, NOT a certified optimum).
    opt_bounds: RealInterval,
    /// Best verified feasible witness point (`caller frees if witness.len > 0`).
    witness: []f64 = &.{},
    boxes_explored: usize = 0,

    pub fn deinit(self: *OptTransResult, allocator: Allocator) void {
        if (self.witness.len > 0) allocator.free(self.witness);
        self.witness = &.{};
    }
};

pub const TransResult = union(enum) {
    sat: []f64,
    unsat,
    unknown,

    pub fn deinit(self: *TransResult, allocator: Allocator) void {
        switch (self.*) {
            .sat => |vals| if (vals.len > 0) allocator.free(vals),
            .unsat, .unknown => {},
        }
    }
};

pub const TransSolver = struct {
    allocator: Allocator,
    var_names: std.ArrayList([]u8) = .empty,
    var_domains: std.ArrayList(RealInterval) = .empty,
    nodes: std.ArrayList(TransNode) = .empty,
    /// Conjunction of DNF clauses (each clause is a disjunction of `TransAtom`s; unit clauses are pure conjunctions!).
    clauses: std.ArrayList([]TransAtom) = .empty,
    /// Partial/transcendental nodes bound inside active assertions (e.g. `let`-bound `(log x)` or `(/ 1 x)`
    /// that algebraically cancel in `y - y`), which MUST remain defined on every feasible box and witness!
    required_defined_nodes: std.ArrayList(TransNodeId) = .empty,
    max_boxes: usize = 4096,

    pub fn init(allocator: Allocator) TransSolver {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *TransSolver) void {
        for (self.var_names.items) |nm| if (nm.len > 0) self.allocator.free(nm);
        self.var_names.deinit(self.allocator);
        self.var_domains.deinit(self.allocator);
        self.nodes.deinit(self.allocator);
        for (self.clauses.items) |cl| if (cl.len > 0) self.allocator.free(cl);
        self.clauses.deinit(self.allocator);
        self.required_defined_nodes.deinit(self.allocator);
    }

    pub fn addRequiredDefinedNode(self: *TransSolver, nid: TransNodeId) Allocator.Error!void {
        for (self.required_defined_nodes.items) |existing| {
            if (existing == nid) return;
        }
        try self.required_defined_nodes.append(self.allocator, nid);
    }

    pub fn addVar(self: *TransSolver, name: []const u8, domain: RealInterval) Allocator.Error!u32 {
        for (self.var_names.items, 0..) |existing, idx| {
            if (std.mem.eql(u8, existing, name)) {
                self.var_domains.items[idx] = RealInterval.intersect(self.var_domains.items[idx], domain);
                return @intCast(idx);
            }
        }
        const id: u32 = @intCast(self.var_names.items.len);
        const nm = try self.allocator.dupe(u8, name);
        var owns_nm = true;
        errdefer if (owns_nm and nm.len > 0) self.allocator.free(nm);
        try self.var_names.append(self.allocator, nm);
        owns_nm = false;
        errdefer {
            const p = self.var_names.pop().?;
            if (p.len > 0) self.allocator.free(p);
        }
        try self.var_domains.append(self.allocator, domain);
        return id;
    }

    pub fn mkConst(self: *TransSolver, v: f64) Allocator.Error!TransNodeId {
        return self.mkConstInterval(RealInterval.exact(v));
    }

    pub fn mkConstInterval(self: *TransSolver, iv: RealInterval) Allocator.Error!TransNodeId {
        for (self.nodes.items, 0..) |nd, idx| {
            if (nd == .constant and !nd.constant.empty and !iv.empty and nd.constant.lo == iv.lo and nd.constant.hi == iv.hi) {
                return @intCast(idx);
            }
        }
        const id: TransNodeId = @intCast(self.nodes.items.len);
        try self.nodes.append(self.allocator, .{ .constant = iv });
        return id;
    }

    pub fn mkVar(self: *TransSolver, var_id: u32) Allocator.Error!TransNodeId {
        for (self.nodes.items, 0..) |nd, idx| {
            if (nd == .variable and nd.variable == var_id) return @intCast(idx);
        }
        const id: TransNodeId = @intCast(self.nodes.items.len);
        try self.nodes.append(self.allocator, .{ .variable = var_id });
        return id;
    }

    pub fn mkUnary(self: *TransSolver, op: UnaryOp, arg: TransNodeId) Allocator.Error!TransNodeId {
        const arg_nd = self.nodes.items[arg];
        if (arg_nd == .constant) {
            const c = arg_nd.constant;
            const folded = switch (op) {
                .neg => RealInterval.neg(c),
                .abs => RealInterval.abs(c),
                .sqrt => RealInterval.sqrt(c),
                .exp => RealInterval.exp(c),
                .log => RealInterval.log(c),
                .tanh => RealInterval.tanh(c),
                .sigmoid => RealInterval.sigmoid(c),
                .silu => RealInterval.silu(c),
                .rsqrt => RealInterval.rsqrt(c),
                .sin => RealInterval.sin(c),
                .cos => RealInterval.cos(c),
            };
            return self.mkConstInterval(folded);
        }
        if (op == .neg and arg_nd == .unary and arg_nd.unary.op == .neg) {
            return arg_nd.unary.arg;
        }
        for (self.nodes.items, 0..) |nd, idx| {
            if (nd == .unary and nd.unary.op == op and nd.unary.arg == arg) return @intCast(idx);
        }
        const id: TransNodeId = @intCast(self.nodes.items.len);
        try self.nodes.append(self.allocator, .{ .unary = .{ .op = op, .arg = arg } });
        return id;
    }

    pub fn mkBinary(self: *TransSolver, op: BinaryOp, lhs_in: TransNodeId, rhs_in: TransNodeId) Allocator.Error!TransNodeId {
        var lhs = lhs_in;
        var rhs = rhs_in;

        // Canonicalize commutative operands `(add, mul, min, max)`!
        if ((op == .add or op == .mul or op == .min or op == .max) and lhs > rhs) {
            std.mem.swap(TransNodeId, &lhs, &rhs);
        }

        const nl = self.nodes.items[lhs];
        const nr = self.nodes.items[rhs];

        if (nl == .constant and nr == .constant) {
            const cl = nl.constant;
            const cr = nr.constant;
            const folded = switch (op) {
                .add => RealInterval.add(cl, cr),
                .sub => RealInterval.sub(cl, cr),
                .mul => RealInterval.mul(cl, cr),
                .div => RealInterval.div(cl, cr),
                .min => RealInterval.min(cl, cr),
                .max => RealInterval.max(cl, cr),
            };
            return self.mkConstInterval(folded);
        }

        // Exact algebraic canonicalizations (only applied when cancelled subterms are total & finite everywhere on R^n!):
        switch (op) {
            .add => {
                if (nl == .constant and nl.constant.lo == 0.0 and nl.constant.hi == 0.0) return rhs;
                if (nr == .constant and nr.constant.lo == 0.0 and nr.constant.hi == 0.0) return lhs;
                if (lhs == rhs) {
                    const two = try self.mkConst(2.0);
                    return self.mkBinary(.mul, two, lhs);
                }
                // `a + (-a) -> 0`
                if (nl == .unary and nl.unary.op == .neg and nl.unary.arg == rhs and self.isTotalEverywhere(rhs)) return self.mkConst(0.0);
                if (nr == .unary and nr.unary.op == .neg and nr.unary.arg == lhs and self.isTotalEverywhere(lhs)) return self.mkConst(0.0);

                // Telescoping difference cancellation `(A - B) + B -> A`, `(A - B) + (B - C) -> A - C`
                // (preserving total-domain preconditions on cancelled subterms!):
                if (nl == .binary and nl.binary.op == .sub) {
                    if (nl.binary.rhs == rhs and self.isTotalEverywhere(rhs)) return nl.binary.lhs;
                    if (nr == .binary and nr.binary.op == .sub) {
                        if (nl.binary.rhs == nr.binary.lhs and self.isTotalEverywhere(nl.binary.rhs)) {
                            return self.mkBinary(.sub, nl.binary.lhs, nr.binary.rhs);
                        }
                        if (nl.binary.lhs == nr.binary.rhs and self.isTotalEverywhere(nl.binary.lhs)) {
                            return self.mkBinary(.sub, nr.binary.lhs, nl.binary.rhs);
                        }
                    }
                }
                if (nr == .binary and nr.binary.op == .sub and nr.binary.rhs == lhs and self.isTotalEverywhere(lhs)) {
                    return nr.binary.lhs;
                }

                // Common-denominator fraction fusion `(A / D) + (B / D) -> (A + B) / D`!
                if (nl == .binary and nl.binary.op == .div and nr == .binary and nr.binary.op == .div and nl.binary.rhs == nr.binary.rhs) {
                    const num_sum = try self.mkBinary(.add, nl.binary.lhs, nr.binary.lhs);
                    return self.mkBinary(.div, num_sum, nl.binary.rhs);
                }

                // Pythagorean identity `sin(u)^2 + cos(u)^2 -> 1`!
                if (self.matchTrigSq(lhs)) |tl| {
                    if (self.matchTrigSq(rhs)) |tr| {
                        if (tl.arg == tr.arg and tl.is_cos != tr.is_cos and self.isTotalEverywhere(tl.arg)) {
                            return self.mkConst(1.0);
                        }
                    }
                }
                // Rotational norm `(x*cos(t) - y*sin(t))^2 + (x*sin(t) + y*cos(t))^2 -> x^2 + y^2`!
                if (try self.trySimplifyRotationNorm(lhs, rhs)) |rot_norm| {
                    return rot_norm;
                }
            },
            .sub => {
                if (lhs == rhs and self.isTotalEverywhere(lhs)) return self.mkConst(0.0);
                if (nr == .constant and nr.constant.lo == 0.0 and nr.constant.hi == 0.0) return lhs;
                if (nl == .constant and nl.constant.lo == 0.0 and nl.constant.hi == 0.0) return self.mkUnary(.neg, rhs);
                // `(A + B) - B -> A`, `(A + B) - A -> B`
                if (nl == .binary and nl.binary.op == .add) {
                    if (nl.binary.lhs == rhs and self.isTotalEverywhere(rhs)) return nl.binary.rhs;
                    if (nl.binary.rhs == rhs and self.isTotalEverywhere(rhs)) return nl.binary.lhs;
                }
                if (nl == .binary and nl.binary.op == .div and nr == .binary and nr.binary.op == .div and nl.binary.rhs == nr.binary.rhs) {
                    const num_diff = try self.mkBinary(.sub, nl.binary.lhs, nr.binary.lhs);
                    return self.mkBinary(.div, num_diff, nl.binary.rhs);
                }
            },
            .mul => {
                if (nl == .constant and nl.constant.lo == 1.0 and nl.constant.hi == 1.0) return rhs;
                if (nr == .constant and nr.constant.lo == 1.0 and nr.constant.hi == 1.0) return lhs;
                if (nl == .constant and nl.constant.lo == -1.0 and nl.constant.hi == -1.0) return self.mkUnary(.neg, rhs);
                if (nr == .constant and nr.constant.lo == -1.0 and nr.constant.hi == -1.0) return self.mkUnary(.neg, lhs);
                // Exact exponential product law `exp(A) * exp(B) -> exp(A + B)`!
                if (nl == .unary and nl.unary.op == .exp and nr == .unary and nr.unary.op == .exp) {
                    const arg_sum = try self.mkBinary(.add, nl.unary.arg, nr.unary.arg);
                    return self.mkUnary(.exp, arg_sum);
                }
                // Distribute `exp(C) * (A + B)` when `A, B` are `exp`-sums (`(exp(x0 - m1) + exp(x1 - m1)) * exp(m1 - m2)`)!
                if (nl == .unary and nl.unary.op == .exp and nr == .binary and nr.binary.op == .add and
                    self.isExpSumNode(nr.binary.lhs) and self.isExpSumNode(nr.binary.rhs))
                {
                    const p1 = try self.mkBinary(.mul, lhs, nr.binary.lhs);
                    const p2 = try self.mkBinary(.mul, lhs, nr.binary.rhs);
                    return self.mkBinary(.add, p1, p2);
                }
                if (nr == .unary and nr.unary.op == .exp and nl == .binary and nl.binary.op == .add and
                    self.isExpSumNode(nl.binary.lhs) and self.isExpSumNode(nl.binary.rhs))
                {
                    const p1 = try self.mkBinary(.mul, nl.binary.lhs, rhs);
                    const p2 = try self.mkBinary(.mul, nl.binary.rhs, rhs);
                    return self.mkBinary(.add, p1, p2);
                }
                // Canonicalize `u * sigmoid(u) -> silu(u)` so SiLU extremum & derivative theorems apply automatically!
                if (nr == .unary and nr.unary.op == .sigmoid and nr.unary.arg == lhs) {
                    return self.mkUnary(.silu, lhs);
                }
                if (nl == .unary and nl.unary.op == .sigmoid and nl.unary.arg == rhs) {
                    return self.mkUnary(.silu, rhs);
                }
            },
            .div => {
                if (nr == .constant and nr.constant.lo == 1.0 and nr.constant.hi == 1.0) return lhs;
                // Strictly positive `D / D -> 1` when `D` is a finite sum of `exp(...)`!
                if (lhs == rhs and self.isExpSumNode(lhs) and self.isTotalEverywhere(lhs)) return self.mkConst(1.0);
                // Exact exponential quotient `exp(A) / exp(B) -> exp(A - B)`!
                if (nl == .unary and nl.unary.op == .exp and nr == .unary and nr.unary.op == .exp) {
                    const arg_diff = try self.mkBinary(.sub, nl.unary.arg, nr.unary.arg);
                    return self.mkUnary(.exp, arg_diff);
                }
                // Canonicalize `1.0 / sqrt(u) -> rsqrt(u)`!
                if (nl == .constant and nl.constant.lo == 1.0 and nl.constant.hi == 1.0 and nr == .unary and nr.unary.op == .sqrt) {
                    return self.mkUnary(.rsqrt, nr.unary.arg);
                }
                // Canonicalize `u / (1 + exp(-u)) -> silu(u)` and `1 / (1 + exp(-u)) -> sigmoid(u)`!
                if (self.matchOnePlusExpNeg(rhs)) |sig_arg| {
                    if (nl == .constant and nl.constant.lo == 1.0 and nl.constant.hi == 1.0) {
                        return self.mkUnary(.sigmoid, sig_arg);
                    }
                    if (lhs == sig_arg) {
                        return self.mkUnary(.silu, sig_arg);
                    }
                }
            },
            .min, .max => if (lhs == rhs) return lhs,
        }

        for (self.nodes.items, 0..) |nd, idx| {
            if (nd == .binary and nd.binary.op == op and nd.binary.lhs == lhs and nd.binary.rhs == rhs) {
                return @intCast(idx);
            }
        }
        const id: TransNodeId = @intCast(self.nodes.items.len);
        try self.nodes.append(self.allocator, .{ .binary = .{ .op = op, .lhs = lhs, .rhs = rhs } });
        return id;
    }

    /// Returns true iff `nid` is defined and finite for every finite real assignment to all variables
    /// (excluding partial operations `log`, `sqrt`, `rsqrt`, and divisions whose denominator may touch 0).
    pub fn isTotalEverywhere(self: *const TransSolver, nid: TransNodeId) bool {
        return switch (self.nodes.items[nid]) {
            .constant => |c| !c.empty and std.math.isFinite(c.lo) and std.math.isFinite(c.hi),
            .variable => true,
            .unary => |u| switch (u.op) {
                .log, .sqrt, .rsqrt => false,
                .neg, .abs, .exp, .tanh, .sigmoid, .silu, .sin, .cos => self.isTotalEverywhere(u.arg),
            },
            .binary => |b| switch (b.op) {
                .add, .sub, .mul, .min, .max => self.isTotalEverywhere(b.lhs) and self.isTotalEverywhere(b.rhs),
                .div => blk: {
                    if (!self.isTotalEverywhere(b.lhs) or !self.isTotalEverywhere(b.rhs)) break :blk false;
                    const rn = self.nodes.items[b.rhs];
                    if (rn == .constant and !rn.constant.empty and (rn.constant.lo > 0.0 or rn.constant.hi < 0.0)) break :blk true;
                    if (self.isExpSumNode(b.rhs)) break :blk true;
                    if (self.matchOnePlusExpNeg(b.rhs) != null) break :blk true;
                    break :blk false;
                },
            },
        };
    }

    fn isExpSumNode(self: *const TransSolver, nid: TransNodeId) bool {
        const nd = self.nodes.items[nid];
        if (nd == .unary and nd.unary.op == .exp) return true;
        if (nd == .binary and nd.binary.op == .add) {
            return self.isExpSumNode(nd.binary.lhs) and self.isExpSumNode(nd.binary.rhs);
        }
        return false;
    }

    fn matchTrigSq(self: *const TransSolver, nid: TransNodeId) ?struct { arg: TransNodeId, is_cos: bool } {
        const nd = self.nodes.items[nid];
        if (nd != .binary or nd.binary.op != .mul or nd.binary.lhs != nd.binary.rhs) return null;
        const inner = self.nodes.items[nd.binary.lhs];
        if (inner != .unary) return null;
        if (inner.unary.op == .sin) return .{ .arg = inner.unary.arg, .is_cos = false };
        if (inner.unary.op == .cos) return .{ .arg = inner.unary.arg, .is_cos = true };
        return null;
    }

    fn matchOnePlusExpNeg(self: *const TransSolver, nid: TransNodeId) ?TransNodeId {
        const nd = self.nodes.items[nid];
        if (nd != .binary or nd.binary.op != .add) return null;
        for ([_]struct { a: TransNodeId, b: TransNodeId }{
            .{ .a = nd.binary.lhs, .b = nd.binary.rhs },
            .{ .a = nd.binary.rhs, .b = nd.binary.lhs },
        }) |pair| {
            const na = self.nodes.items[pair.a];
            const nb = self.nodes.items[pair.b];
            if (na == .constant and na.constant.lo == 1.0 and na.constant.hi == 1.0 and nb == .unary and nb.unary.op == .exp) {
                const exp_arg = self.nodes.items[nb.unary.arg];
                if (exp_arg == .unary and exp_arg.unary.op == .neg) return exp_arg.unary.arg;
            }
        }
        return null;
    }

    /// Recognizes `(a*cos(t) - b*sin(t))^2 + (a*sin(t) + b*cos(t))^2 -> a^2 + b^2`!
    fn trySimplifyRotationNorm(self: *TransSolver, n1: TransNodeId, n2: TransNodeId) Allocator.Error!?TransNodeId {
        const sq1 = self.nodes.items[n1];
        const sq2 = self.nodes.items[n2];
        if (sq1 != .binary or sq1.binary.op != .mul or sq1.binary.lhs != sq1.binary.rhs) return null;
        if (sq2 != .binary or sq2.binary.op != .mul or sq2.binary.lhs != sq2.binary.rhs) return null;

        for ([_]struct { sub_id: TransNodeId, add_id: TransNodeId }{
            .{ .sub_id = sq1.binary.lhs, .add_id = sq2.binary.lhs },
            .{ .sub_id = sq2.binary.lhs, .add_id = sq1.binary.lhs },
        }) |cand| {
            const d_nd = self.nodes.items[cand.sub_id];
            const s_nd = self.nodes.items[cand.add_id];
            if (d_nd != .binary or d_nd.binary.op != .sub) continue;
            if (s_nd != .binary or s_nd.binary.op != .add) continue;
            if (self.matchFactorTrig(d_nd.binary.lhs)) |p1| {
                if (self.matchFactorTrig(d_nd.binary.rhs)) |p2| {
                    if (p1.is_cos and !p2.is_cos and p1.theta == p2.theta) {
                        const a_id = p1.factor;
                        const b_id = p2.factor;
                        const theta = p1.theta;
                        // Check `s_nd` is `a*sin(theta) + b*cos(theta)` (in either order)
                        if ((self.matchAddRotPair(s_nd.binary.lhs, s_nd.binary.rhs, a_id, b_id, theta) or
                            self.matchAddRotPair(s_nd.binary.rhs, s_nd.binary.lhs, a_id, b_id, theta)) and
                            self.isTotalEverywhere(a_id) and self.isTotalEverywhere(b_id) and self.isTotalEverywhere(theta))
                        {
                            const a2 = try self.mkBinary(.mul, a_id, a_id);
                            const b2 = try self.mkBinary(.mul, b_id, b_id);
                            return try self.mkBinary(.add, a2, b2);
                        }
                    }
                }
            }
        }
        return null;
    }

    fn matchFactorTrig(self: *const TransSolver, nid: TransNodeId) ?struct { factor: TransNodeId, theta: TransNodeId, is_cos: bool } {
        const nd = self.nodes.items[nid];
        if (nd != .binary or nd.binary.op != .mul) return null;
        for ([_]struct { f: TransNodeId, t: TransNodeId }{
            .{ .f = nd.binary.lhs, .t = nd.binary.rhs },
            .{ .f = nd.binary.rhs, .t = nd.binary.lhs },
        }) |p| {
            const tn = self.nodes.items[p.t];
            if (tn == .unary and (tn.unary.op == .cos or tn.unary.op == .sin)) {
                return .{ .factor = p.f, .theta = tn.unary.arg, .is_cos = (tn.unary.op == .cos) };
            }
        }
        return null;
    }

    fn matchAddRotPair(self: *const TransSolver, t1: TransNodeId, t2: TransNodeId, a_id: TransNodeId, b_id: TransNodeId, theta: TransNodeId) bool {
        const m1 = self.matchFactorTrig(t1) orelse return false;
        const m2 = self.matchFactorTrig(t2) orelse return false;
        return (!m1.is_cos and m1.factor == a_id and m1.theta == theta and
            m2.is_cos and m2.factor == b_id and m2.theta == theta);
    }

    pub fn addClause(self: *TransSolver, atoms: []const TransAtom) Allocator.Error!void {
        const dup: []TransAtom = if (atoms.len > 0) try self.allocator.dupe(TransAtom, atoms) else &.{};
        errdefer if (dup.len > 0) self.allocator.free(dup);
        try self.clauses.append(self.allocator, dup);
    }

    pub fn addUnitAtom(self: *TransSolver, expr_id: TransNodeId, kind: CmpKind) Allocator.Error!void {
        try self.addClause(&.{.{ .expr = expr_id, .kind = kind }});
    }
    /// Evaluates every DAG node over `box` into `vals_out[0 .. nodes.len]`, tightening correlated
    /// differences `f(u) - f(v)` (`Mean-Value Theorem`), quotients `D / D == 1` (`when 0 not in D`),
    /// and single-variable expressions (`Degree-6 TaylorModel1D`)!
    pub fn evalAllOnBox(
        self: *const TransSolver,
        box: []const RealInterval,
        vals_out: []RealInterval,
    ) void {
        for (self.nodes.items, 0..) |nd, idx| {
            vals_out[idx] = switch (nd) {
                .constant => |c| c,
                .variable => |v| if (v < box.len) box[v] else RealInterval.entire,
                .unary => |u| blk: {
                    const a = vals_out[u.arg];
                    break :blk switch (u.op) {
                        .neg => RealInterval.neg(a),
                        .abs => RealInterval.abs(a),
                        .sqrt => RealInterval.sqrt(a),
                        .exp => RealInterval.exp(a),
                        .log => RealInterval.log(a),
                        .tanh => RealInterval.tanh(a),
                        .sigmoid => RealInterval.sigmoid(a),
                        .silu => RealInterval.silu(a),
                        .rsqrt => RealInterval.rsqrt(a),
                        .sin => RealInterval.sin(a),
                        .cos => RealInterval.cos(a),
                    };
                },
                .binary => |b| blk: {
                    const lv = vals_out[b.lhs];
                    const rv = vals_out[b.rhs];
                    var raw = switch (b.op) {
                        .add => RealInterval.add(lv, rv),
                        .sub => RealInterval.sub(lv, rv),
                        .mul => if (b.lhs == b.rhs) RealInterval.sqr(lv) else RealInterval.mul(lv, rv),
                        .div => div_blk: {
                            // If `lhs == rhs` AND `0.0 not in rv`, `x / x == [1.0, 1.0]`!
                            if (b.lhs == b.rhs and !rv.empty and (rv.lo > 0.0 or rv.hi < 0.0) and
                                std.math.isFinite(rv.lo) and std.math.isFinite(rv.hi))
                            {
                                break :div_blk RealInterval.exact(1.0);
                            }
                            // Monotone single-occurrence ratio `A / (A + B)` when `A >= 0, B > 0`:
                            // `A / (A + B) = 1 / (1 + B / A)` -> tight `[0, 1]` enclosure (`e.g. softmax_i` and `RMSNorm`)!
                            const r_nd = self.nodes.items[b.rhs];
                            if (r_nd == .binary and r_nd.binary.op == .add) {
                                const other_opt: ?TransNodeId = if (r_nd.binary.lhs == b.lhs)
                                    r_nd.binary.rhs
                                else if (r_nd.binary.rhs == b.lhs)
                                    r_nd.binary.lhs
                                else
                                    null;
                                if (other_opt) |other_id| {
                                    const ov = vals_out[other_id];
                                    if (!lv.empty and !ov.empty and lv.lo >= 0.0 and ov.lo >= 0.0 and (lv.lo > 0.0 or ov.lo > 0.0)) {
                                        const lo_r = if (lv.lo == 0.0)
                                            0.0
                                        else if (ov.hi == 0.0)
                                            1.0
                                        else
                                            divDown(lv.lo, addUp(lv.lo, ov.hi));
                                        const hi_r = if (lv.hi == 0.0)
                                            0.0
                                        else if (ov.lo == 0.0)
                                            1.0
                                        else
                                            divUp(lv.hi, addDown(lv.hi, ov.lo));
                                        break :div_blk RealInterval.intersect(RealInterval.div(lv, rv), RealInterval.init(@max(0.0, lo_r), @min(1.0, hi_r)));
                                    }
                                }
                            }
                            break :div_blk RealInterval.div(lv, rv);
                        },
                        .min => RealInterval.min(lv, rv),
                        .max => RealInterval.max(lv, rv),
                    };

                    // Mean-Value Theorem tightening on `f(u) - f(v)` (when `f` is continuous on `hull(U, V)`):
                    if (b.op == .sub) {
                        const nl = self.nodes.items[b.lhs];
                        const nr = self.nodes.items[b.rhs];
                        if (nl == .unary and nr == .unary and nl.unary.op == nr.unary.op) {
                            const u_iv = vals_out[nl.unary.arg];
                            const v_iv = vals_out[nr.unary.arg];
                            const op_u = nl.unary.op;
                            const domain_ok = !u_iv.empty and !v_iv.empty and switch (op_u) {
                                .log, .rsqrt => u_iv.lo > 0.0 and v_iv.lo > 0.0,
                                .sqrt => u_iv.lo >= 0.0 and v_iv.lo >= 0.0,
                                else => true,
                            };
                            if (domain_ok) {
                                const diff_uv = self.encloseLinearDiff(nl.unary.arg, nr.unary.arg, box, vals_out);
                                const d_iv = evalUnaryDeriv(op_u, RealInterval.hull(u_iv, v_iv));
                                const mvt = RealInterval.mul(d_iv, diff_uv);
                                raw = RealInterval.intersect(raw, mvt);
                            }
                        }
                        if (self.tightenLipschitzDiff(b.lhs, b.rhs, vals_out)) |lip_iv| {
                            raw = RealInterval.intersect(raw, lip_iv);
                        }
                    }
                    break :blk raw;
                },
            };
        }
    }

    fn matchAbsUnaryDiff(self: *const TransSolver, nid: TransNodeId) ?struct { op: UnaryOp, u_arg: TransNodeId, v_arg: TransNodeId } {
        const n_abs = self.nodes.items[nid];
        if (n_abs != .unary or n_abs.unary.op != .abs) return null;
        const n_sub = self.nodes.items[n_abs.unary.arg];
        if (n_sub != .binary or n_sub.binary.op != .sub) return null;
        const nl = self.nodes.items[n_sub.binary.lhs];
        const nr = self.nodes.items[n_sub.binary.rhs];
        if (nl == .unary and nr == .unary and nl.unary.op == nr.unary.op and nl.unary.op != .abs) {
            return .{ .op = nl.unary.op, .u_arg = nl.unary.arg, .v_arg = nr.unary.arg };
        }
        return null;
    }

    fn matchScaledAbsDiff(
        self: *const TransSolver,
        nid: TransNodeId,
        u_arg: TransNodeId,
        v_arg: TransNodeId,
        vals_out: []const RealInterval,
    ) ?struct { scale: RealInterval, abs_uv_id: TransNodeId } {
        const nd = self.nodes.items[nid];
        if (nd == .unary and nd.unary.op == .abs) {
            const sub_nd = self.nodes.items[nd.unary.arg];
            if (sub_nd == .binary and sub_nd.binary.op == .sub) {
                if ((sub_nd.binary.lhs == u_arg and sub_nd.binary.rhs == v_arg) or
                    (sub_nd.binary.lhs == v_arg and sub_nd.binary.rhs == u_arg))
                {
                    return .{ .scale = RealInterval.exact(1.0), .abs_uv_id = nid };
                }
            }
            return null;
        }
        if (nd == .binary and nd.binary.op == .mul) {
            if (self.matchScaledAbsDiff(nd.binary.rhs, u_arg, v_arg, vals_out)) |m| {
                const sc = vals_out[nd.binary.lhs];
                if (!sc.empty and std.math.isFinite(sc.lo) and std.math.isFinite(sc.hi)) {
                    return .{ .scale = RealInterval.mul(sc, m.scale), .abs_uv_id = m.abs_uv_id };
                }
            }
            if (self.matchScaledAbsDiff(nd.binary.lhs, u_arg, v_arg, vals_out)) |m| {
                const sc = vals_out[nd.binary.rhs];
                if (!sc.empty and std.math.isFinite(sc.lo) and std.math.isFinite(sc.hi)) {
                    return .{ .scale = RealInterval.mul(sc, m.scale), .abs_uv_id = m.abs_uv_id };
                }
            }
        }
        return null;
    }

    /// Sound Mean-Value Theorem factorization on correlated Lipschitz expressions:
    /// Since `|f(u) - f(v)| = |f'(xi)| * |u - v|` for some `xi in hull(U, V)` whenever `f'` is
    /// continuous/finite on `hull(U, V)`, we have pointwise:
    /// - `|f(u) - f(v)| - C * |u - v| = (|f'(xi)| - C) * |u - v|`
    /// - `C * |u - v| - |f(u) - f(v)| = (C - |f'(xi)|) * |u - v|`
    fn tightenLipschitzDiff(
        self: *const TransSolver,
        lhs_id: TransNodeId,
        rhs_id: TransNodeId,
        vals_out: []const RealInterval,
    ) ?RealInterval {
        if (self.matchAbsUnaryDiff(lhs_id)) |fd| {
            if (self.matchScaledAbsDiff(rhs_id, fd.u_arg, fd.v_arg, vals_out)) |sd| {
                const u_iv = vals_out[fd.u_arg];
                const v_iv = vals_out[fd.v_arg];
                if (!u_iv.empty and !v_iv.empty) {
                    const d_iv = evalUnaryDeriv(fd.op, RealInterval.hull(u_iv, v_iv));
                    if (!d_iv.empty and std.math.isFinite(d_iv.lo) and std.math.isFinite(d_iv.hi)) {
                        const abs_d = RealInterval.abs(d_iv);
                        return RealInterval.mul(RealInterval.sub(abs_d, sd.scale), vals_out[sd.abs_uv_id]);
                    }
                }
            }
        }
        if (self.matchAbsUnaryDiff(rhs_id)) |fd| {
            if (self.matchScaledAbsDiff(lhs_id, fd.u_arg, fd.v_arg, vals_out)) |sd| {
                const u_iv = vals_out[fd.u_arg];
                const v_iv = vals_out[fd.v_arg];
                if (!u_iv.empty and !v_iv.empty) {
                    const d_iv = evalUnaryDeriv(fd.op, RealInterval.hull(u_iv, v_iv));
                    if (!d_iv.empty and std.math.isFinite(d_iv.lo) and std.math.isFinite(d_iv.hi)) {
                        const abs_d = RealInterval.abs(d_iv);
                        return RealInterval.mul(RealInterval.sub(sd.scale, abs_d), vals_out[sd.abs_uv_id]);
                    }
                }
            }
        }
        return null;
    }

    fn encloseLinearDiff(
        self: *const TransSolver,
        a_id: TransNodeId,
        b_id: TransNodeId,
        box: []const RealInterval,
        vals: []const RealInterval,
    ) RealInterval {
        if (a_id == b_id and self.isTotalEverywhere(a_id) and !vals[a_id].empty) return RealInterval.exact(0.0);
        // Check if `a_id` and `b_id` share a single variable (`TaylorModel1D` cancels correlated difference)!
        if (self.singleVarOfSubtree(a_id, b_id)) |vid| {
            const dom = box[vid];
            if (!dom.empty and std.math.isFinite(dom.lo) and std.math.isFinite(dom.hi)) {
                const tm_a = self.evalTaylor1D(a_id, vid, dom);
                const tm_b = self.evalTaylor1D(b_id, vid, dom);
                return RealInterval.intersect(RealInterval.sub(vals[a_id], vals[b_id]), TaylorModel1D.sub(tm_a, tm_b).encloseRange());
            }
        }
        return RealInterval.sub(vals[a_id], vals[b_id]);
    }

    fn collectSubtreeVar(self: *const TransSolver, nid: TransNodeId, found: *?u32, multi: *bool) void {
        if (multi.*) return;
        switch (self.nodes.items[nid]) {
            .constant => {},
            .variable => |v| {
                if (found.*) |fv| {
                    if (fv != v) multi.* = true;
                } else {
                    found.* = v;
                }
            },
            .unary => |u| self.collectSubtreeVar(u.arg, found, multi),
            .binary => |b| {
                self.collectSubtreeVar(b.lhs, found, multi);
                self.collectSubtreeVar(b.rhs, found, multi);
            },
        }
    }

    fn singleVarOfNode(self: *const TransSolver, nid: TransNodeId) ?u32 {
        var found: ?u32 = null;
        var multi = false;
        self.collectSubtreeVar(nid, &found, &multi);
        if (multi) return null;
        return found;
    }

    fn singleVarOfSubtree(self: *const TransSolver, a_id: TransNodeId, b_id: TransNodeId) ?u32 {
        var found: ?u32 = null;
        var multi = false;
        self.collectSubtreeVar(a_id, &found, &multi);
        self.collectSubtreeVar(b_id, &found, &multi);
        if (multi) return null;
        return found;
    }

    pub fn evalTaylor1D(self: *const TransSolver, nid: TransNodeId, var_id: u32, dom: RealInterval) TaylorModel1D {
        switch (self.nodes.items[nid]) {
            .constant => |c| return TaylorModel1D.constant(dom, c),
            .variable => |v| {
                if (v == var_id) return TaylorModel1D.identity(dom);
                return TaylorModel1D.constant(dom, self.var_domains.items[v]);
            },
            .unary => |u| {
                const sub_tm = self.evalTaylor1D(u.arg, var_id, dom);
                return switch (u.op) {
                    .neg => TaylorModel1D.neg(sub_tm),
                    .abs => blk: {
                        const r = sub_tm.encloseRange();
                        if (r.lo >= 0.0) break :blk sub_tm;
                        if (r.hi <= 0.0) break :blk TaylorModel1D.neg(sub_tm);
                        break :blk TaylorModel1D.constant(dom, RealInterval.abs(r));
                    },
                    .sqrt => TaylorModel1D.sqrt(sub_tm),
                    .exp => TaylorModel1D.exp(sub_tm),
                    .log => TaylorModel1D.log(sub_tm),
                    .tanh => TaylorModel1D.tanh(sub_tm),
                    .sigmoid => TaylorModel1D.sigmoid(sub_tm),
                    .silu => TaylorModel1D.silu(sub_tm),
                    .rsqrt => TaylorModel1D.rsqrt(sub_tm),
                    .sin => TaylorModel1D.sin(sub_tm),
                    .cos => TaylorModel1D.cos(sub_tm),
                };
            },
            .binary => |b| {
                const lt = self.evalTaylor1D(b.lhs, var_id, dom);
                const rt = if (b.lhs == b.rhs) lt else self.evalTaylor1D(b.rhs, var_id, dom);
                return switch (b.op) {
                    .add => TaylorModel1D.add(lt, rt),
                    .sub => TaylorModel1D.sub(lt, rt),
                    .mul => TaylorModel1D.mul(lt, rt),
                    .div => TaylorModel1D.div(lt, rt),
                    .min => blk: {
                        const lr = lt.encloseRange();
                        const rr = rt.encloseRange();
                        if (lr.hi <= rr.lo) break :blk lt;
                        if (rr.hi <= lr.lo) break :blk rt;
                        break :blk TaylorModel1D.constant(dom, RealInterval.min(lr, rr));
                    },
                    .max => blk: {
                        const lr = lt.encloseRange();
                        const rr = rt.encloseRange();
                        if (lr.lo >= rr.hi) break :blk lt;
                        if (rr.lo >= lr.hi) break :blk rt;
                        break :blk TaylorModel1D.constant(dom, RealInterval.max(lr, rr));
                    },
                };
            },
        }
    }

    fn collectActiveVarsND(
        self: *const TransSolver,
        nid: TransNodeId,
        vars_out: *[TaylorModelND.max_dim]u32,
        count: *usize,
    ) bool {
        switch (self.nodes.items[nid]) {
            .constant => return true,
            .variable => |v| {
                for (vars_out[0..count.*]) |ev| {
                    if (ev == v) return true;
                }
                if (count.* >= TaylorModelND.max_dim) return false;
                vars_out[count.*] = v;
                count.* += 1;
                return true;
            },
            .unary => |u| return self.collectActiveVarsND(u.arg, vars_out, count),
            .binary => |b| {
                if (!self.collectActiveVarsND(b.lhs, vars_out, count)) return false;
                if (b.lhs == b.rhs) return true;
                return self.collectActiveVarsND(b.rhs, vars_out, count);
            },
        }
    }

    pub fn evalTaylorND(
        self: *const TransSolver,
        nid: TransNodeId,
        active_vars: []const u32,
        sub_domains: []const RealInterval,
        full_box: []const RealInterval,
    ) TaylorModelND {
        switch (self.nodes.items[nid]) {
            .constant => |c| return TaylorModelND.constant(sub_domains, c),
            .variable => |v| {
                for (active_vars, 0..) |av, idx| {
                    if (av == v) return TaylorModelND.variable(sub_domains, idx);
                }
                return TaylorModelND.constant(sub_domains, full_box[v]);
            },
            .unary => |u| {
                const sub_tm = self.evalTaylorND(u.arg, active_vars, sub_domains, full_box);
                return switch (u.op) {
                    .neg => TaylorModelND.neg(sub_tm),
                    .abs => blk: {
                        const r = sub_tm.encloseRange();
                        if (r.lo >= 0.0) break :blk sub_tm;
                        if (r.hi <= 0.0) break :blk TaylorModelND.neg(sub_tm);
                        break :blk TaylorModelND.constant(sub_domains, RealInterval.abs(r));
                    },
                    .sqrt => TaylorModelND.sqrt(sub_tm),
                    .exp => TaylorModelND.exp(sub_tm),
                    .log => TaylorModelND.log(sub_tm),
                    .tanh => TaylorModelND.tanh(sub_tm),
                    .sigmoid => TaylorModelND.sigmoid(sub_tm),
                    .silu => TaylorModelND.silu(sub_tm),
                    .rsqrt => TaylorModelND.rsqrt(sub_tm),
                    .sin => TaylorModelND.sin(sub_tm),
                    .cos => TaylorModelND.cos(sub_tm),
                };
            },
            .binary => |b| {
                const lt = self.evalTaylorND(b.lhs, active_vars, sub_domains, full_box);
                const rt = if (b.lhs == b.rhs) lt else self.evalTaylorND(b.rhs, active_vars, sub_domains, full_box);
                return switch (b.op) {
                    .add => TaylorModelND.add(lt, rt),
                    .sub => TaylorModelND.sub(lt, rt),
                    .mul => TaylorModelND.mul(lt, rt),
                    .div => TaylorModelND.div(lt, rt),
                    .min => blk: {
                        const lr = lt.encloseRange();
                        const rr = rt.encloseRange();
                        if (lr.hi <= rr.lo) break :blk lt;
                        if (rr.hi <= lr.lo) break :blk rt;
                        break :blk TaylorModelND.constant(sub_domains, RealInterval.min(lr, rr));
                    },
                    .max => blk: {
                        const lr = lt.encloseRange();
                        const rr = rt.encloseRange();
                        if (lr.lo >= rr.hi) break :blk lt;
                        if (rr.lo >= lr.hi) break :blk rt;
                        break :blk TaylorModelND.constant(sub_domains, RealInterval.max(lr, rr));
                    },
                };
            },
        }
    }

    /// Evaluates tightest enclosure of `nid` on `box` combining `evalAllOnBox` + `TaylorModel1D` (1D) + `TaylorModelND` (2D–6D)!
    pub fn encloseNodeOnBox(
        self: *const TransSolver,
        nid: TransNodeId,
        box: []const RealInterval,
        vals_scratch: []RealInterval,
    ) RealInterval {
        self.evalAllOnBox(box, vals_scratch);
        var iv = vals_scratch[nid];
        if (iv.empty) return iv;
        if (self.singleVarOfNode(nid)) |vid| {
            const dom = box[vid];
            if (!dom.empty and std.math.isFinite(dom.lo) and std.math.isFinite(dom.hi) and subUp(dom.hi, dom.lo) <= 8.0) {
                const tm = self.evalTaylor1D(nid, vid, dom);
                iv = RealInterval.intersect(iv, tm.encloseRange());
            }
            return iv;
        }

        var active_vars: [TaylorModelND.max_dim]u32 = undefined;
        var active_cnt: usize = 0;
        if (self.collectActiveVarsND(nid, &active_vars, &active_cnt) and active_cnt >= 2 and active_cnt <= TaylorModelND.max_dim) {
            var sub_doms: [TaylorModelND.max_dim]RealInterval = undefined;
            var all_bounded = true;
            for (0..active_cnt) |k| {
                const dom = box[active_vars[k]];
                if (dom.empty or !std.math.isFinite(dom.lo) or !std.math.isFinite(dom.hi) or subUp(dom.hi, dom.lo) > 12.0) {
                    all_bounded = false;
                    break;
                }
                sub_doms[k] = dom;
            }
            if (all_bounded) {
                const tm_nd = self.evalTaylorND(nid, active_vars[0..active_cnt], sub_doms[0..active_cnt], box);
                const nd_iv = tm_nd.encloseRange();
                if (!nd_iv.empty) {
                    iv = RealInterval.intersect(iv, nd_iv);
                }

                // Mean-Value `TaylorModelND` contraction for `g(u) - g(v)` (`cancels shared linear/quadratic terms in u - v!`):
                const top_nd = self.nodes.items[nid];
                if (top_nd == .binary and top_nd.binary.op == .sub) {
                    const nl = self.nodes.items[top_nd.binary.lhs];
                    const nr = self.nodes.items[top_nd.binary.rhs];
                    if (nl == .unary and nr == .unary and nl.unary.op == nr.unary.op) {
                        const u_iv = vals_scratch[nl.unary.arg];
                        const v_iv = vals_scratch[nr.unary.arg];
                        const hull_uv = RealInterval.hull(u_iv, v_iv);
                        if (!hull_uv.empty) {
                            if (encloseUnaryDeriv(nl.unary.op, hull_uv)) |deriv_iv| {
                                const tm_u = self.evalTaylorND(nl.unary.arg, active_vars[0..active_cnt], sub_doms[0..active_cnt], box);
                                const tm_v = self.evalTaylorND(nr.unary.arg, active_vars[0..active_cnt], sub_doms[0..active_cnt], box);
                                const diff_iv = TaylorModelND.sub(tm_u, tm_v).encloseRange();
                                const mvt_iv = RealInterval.mul(deriv_iv, diff_iv);
                                if (!mvt_iv.empty) {
                                    iv = RealInterval.intersect(iv, mvt_iv);
                                }
                            }
                        }
                    }
                }
            }
        }
        return iv;
    }

    fn encloseUnaryDeriv(op: UnaryOp, h: RealInterval) ?RealInterval {
        if (h.empty) return null;
        return switch (op) {
            .neg => RealInterval.exact(-1.0),
            .abs => RealInterval.init(-1.0, 1.0),
            .exp => RealInterval.exp(h),
            .log => if (h.lo > 0.0) RealInterval.div(RealInterval.exact(1.0), h) else null,
            .sin => RealInterval.cos(h),
            .cos => RealInterval.neg(RealInterval.sin(h)),
            .sqrt => if (h.lo > 0.0) RealInterval.div(RealInterval.exact(0.5), RealInterval.sqrt(h)) else null,
            .rsqrt => if (h.lo > 0.0) RealInterval.mul(RealInterval.exact(-0.5), RealInterval.rsqrt(h).powNat(3)) else null,
            .sigmoid => blk: {
                const s = RealInterval.sigmoid(h);
                var d_iv = RealInterval.hull(
                    RealInterval.mul(RealInterval.exact(s.lo), RealInterval.sub(RealInterval.exact(1.0), RealInterval.exact(s.lo))),
                    RealInterval.mul(RealInterval.exact(s.hi), RealInterval.sub(RealInterval.exact(1.0), RealInterval.exact(s.hi))),
                );
                if (s.contains(0.5)) d_iv = RealInterval.hull(d_iv, RealInterval.exact(0.25));
                break :blk RealInterval.intersect(d_iv, RealInterval.init(0.0, 0.25));
            },
            .tanh => blk: {
                const t = RealInterval.tanh(h);
                break :blk RealInterval.intersect(
                    RealInterval.sub(RealInterval.exact(1.0), RealInterval.sqr(t)),
                    RealInterval.init(0.0, 1.0),
                );
            },
            .silu => evalUnaryDeriv(.silu, h),
        };
    }

    fn isSplittableInterval(b: RealInterval) bool {
        if (b.empty) return false;
        if (!std.math.isFinite(b.lo) or !std.math.isFinite(b.hi)) return b.lo < b.hi;
        if (b.lo >= b.hi) return false;
        const mid = b.midpoint();
        if (mid <= b.lo or mid >= b.hi) return false;
        const scale = @max(std.math.floatTrueMin(f64), @max(@abs(b.lo), @abs(b.hi)) * std.math.floatEps(f64));
        return subUp(b.hi, b.lo) > 4.0 * scale;
    }

    // --- HC4 Forward-Backward Monotone Contractor ---

    fn contractBackward(
        self: *const TransSolver,
        nid: TransNodeId,
        target_in: RealInterval,
        box: []RealInterval,
        vals: []RealInterval,
    ) bool {
        const cur = RealInterval.intersect(vals[nid], target_in);
        if (cur.empty) return false;
        vals[nid] = cur;

        switch (self.nodes.items[nid]) {
            .constant => return true,
            .variable => |v| {
                const next_b = RealInterval.intersect(box[v], cur);
                if (next_b.empty) return false;
                box[v] = next_b;
                return true;
            },
            .unary => |u| {
                const arg_target: RealInterval = switch (u.op) {
                    .neg => RealInterval.neg(cur),
                    .abs => if (vals[u.arg].lo >= 0.0)
                        cur
                    else if (vals[u.arg].hi <= 0.0)
                        RealInterval.neg(cur)
                    else
                        RealInterval.init(-cur.hi, cur.hi),
                    .sqrt => blk: {
                        const pos = RealInterval.intersect(cur, RealInterval.init(0.0, std.math.inf(f64)));
                        if (pos.empty) return false;
                        break :blk RealInterval.sqr(pos);
                    },
                    .exp => blk: {
                        const pos = RealInterval.intersect(cur, RealInterval.init(0.0, std.math.inf(f64)));
                        if (pos.empty) return false;
                        if (pos.hi == 0.0) return false; // `exp(x) > 0` for all finite reals!
                        break :blk RealInterval.log(pos);
                    },
                    .log => RealInterval.exp(cur),
                    .sigmoid => blk: {
                        // `s in [0, 1]`; `sigmoid(x) in (0, 1)` strictly for finite `x`!
                        const clamped = RealInterval.intersect(cur, RealInterval.init(0.0, 1.0));
                        if (clamped.empty) return false;
                        if (clamped.lo == 1.0 or clamped.hi == 0.0) return false;
                        const lo_x = if (clamped.lo <= 0.0)
                            -std.math.inf(f64)
                        else
                            RealInterval.log(RealInterval.div(RealInterval.exact(clamped.lo), RealInterval.sub(RealInterval.exact(1.0), RealInterval.exact(clamped.lo)))).lo;
                        const hi_x = if (clamped.hi >= 1.0)
                            std.math.inf(f64)
                        else
                            RealInterval.log(RealInterval.div(RealInterval.exact(clamped.hi), RealInterval.sub(RealInterval.exact(1.0), RealInterval.exact(clamped.hi)))).hi;
                        break :blk RealInterval.init(lo_x, hi_x);
                    },
                    .tanh => blk: {
                        const clamped = RealInterval.intersect(cur, RealInterval.init(-1.0, 1.0));
                        if (clamped.empty) return false;
                        if (clamped.lo == 1.0 or clamped.hi == -1.0) return false;
                        // `atanh(y) = 0.5 * log((1 + y) / (1 - y))`!
                        const lo_x = if (clamped.lo <= -1.0)
                            -std.math.inf(f64)
                        else
                            mulDown(0.5, RealInterval.log(RealInterval.div(RealInterval.add(RealInterval.exact(1.0), RealInterval.exact(clamped.lo)), RealInterval.sub(RealInterval.exact(1.0), RealInterval.exact(clamped.lo)))).lo);
                        const hi_x = if (clamped.hi >= 1.0)
                            std.math.inf(f64)
                        else
                            mulUp(0.5, RealInterval.log(RealInterval.div(RealInterval.add(RealInterval.exact(1.0), RealInterval.exact(clamped.hi)), RealInterval.sub(RealInterval.exact(1.0), RealInterval.exact(clamped.hi)))).hi);
                        break :blk RealInterval.init(lo_x, hi_x);
                    },
                    .silu => blk: {
                        if (cur.hi < SILU_MIN_VAL_LO) return false;
                        break :blk vals[u.arg];
                    },
                    .rsqrt => blk: {
                        const pos = RealInterval.intersect(cur, RealInterval.init(0.0, std.math.inf(f64)));
                        if (pos.empty or pos.hi == 0.0) return false;
                        break :blk RealInterval.div(RealInterval.exact(1.0), RealInterval.sqr(pos));
                    },
                    .sin, .cos => blk: {
                        if (RealInterval.intersect(cur, RealInterval.init(-1.0, 1.0)).empty) return false;
                        break :blk vals[u.arg];
                    },
                };
                return self.contractBackward(u.arg, arg_target, box, vals);
            },
            .binary => |b| {
                switch (b.op) {
                    .add => {
                        if (!self.contractBackward(b.lhs, RealInterval.sub(cur, vals[b.rhs]), box, vals)) return false;
                        if (!self.contractBackward(b.rhs, RealInterval.sub(cur, vals[b.lhs]), box, vals)) return false;
                        return true;
                    },
                    .sub => {
                        if (!self.contractBackward(b.lhs, RealInterval.add(cur, vals[b.rhs]), box, vals)) return false;
                        if (!self.contractBackward(b.rhs, RealInterval.sub(vals[b.lhs], cur), box, vals)) return false;
                        return true;
                    },
                    .mul => {
                        if (b.lhs == b.rhs) {
                            const pos = RealInterval.intersect(cur, RealInterval.init(0.0, std.math.inf(f64)));
                            if (pos.empty) return false;
                            const rt = RealInterval.sqrt(pos);
                            const tgt = if (vals[b.lhs].lo >= 0.0)
                                rt
                            else if (vals[b.lhs].hi <= 0.0)
                                RealInterval.neg(rt)
                            else
                                RealInterval.init(-rt.hi, rt.hi);
                            return self.contractBackward(b.lhs, tgt, box, vals);
                        }
                        if (vals[b.rhs].lo > 0.0 or vals[b.rhs].hi < 0.0) {
                            if (!self.contractBackward(b.lhs, RealInterval.div(cur, vals[b.rhs]), box, vals)) return false;
                        }
                        if (vals[b.lhs].lo > 0.0 or vals[b.lhs].hi < 0.0) {
                            if (!self.contractBackward(b.rhs, RealInterval.div(cur, vals[b.lhs]), box, vals)) return false;
                        }
                        return true;
                    },
                    .div => {
                        if (vals[b.rhs].lo == 0.0 and vals[b.rhs].hi == 0.0) return false;
                        if (!self.contractBackward(b.lhs, RealInterval.mul(cur, vals[b.rhs]), box, vals)) return false;
                        if (cur.lo > 0.0 or cur.hi < 0.0) {
                            if (!self.contractBackward(b.rhs, RealInterval.div(vals[b.lhs], cur), box, vals)) return false;
                        }
                        return true;
                    },
                    .min => {
                        if (vals[b.lhs].lo > cur.hi and vals[b.rhs].lo > cur.hi) return false;
                        if (vals[b.rhs].lo > cur.hi) return self.contractBackward(b.lhs, cur, box, vals);
                        if (vals[b.lhs].lo > cur.hi) return self.contractBackward(b.rhs, cur, box, vals);
                        return true;
                    },
                    .max => {
                        if (vals[b.lhs].hi < cur.lo and vals[b.rhs].hi < cur.lo) return false;
                        if (vals[b.rhs].hi < cur.lo) return self.contractBackward(b.lhs, cur, box, vals);
                        if (vals[b.lhs].hi < cur.lo) return self.contractBackward(b.rhs, cur, box, vals);
                        return true;
                    },
                }
            },
        }
    }

    const AtomEval = enum(u8) {
        definitely_true,
        definitely_false,
        indeterminate,
    };

    fn evalAtomInterval(iv: RealInterval, kind: CmpKind) AtomEval {
        if (iv.empty) return .definitely_false;
        return switch (kind) {
            .le => if (iv.hi <= 0.0) .definitely_true else if (iv.lo > 0.0) .definitely_false else .indeterminate,
            .lt => if (iv.hi < 0.0) .definitely_true else if (iv.lo >= 0.0) .definitely_false else .indeterminate,
            .eq => if (iv.lo == 0.0 and iv.hi == 0.0) .definitely_true else if (iv.lo > 0.0 or iv.hi < 0.0) .definitely_false else .indeterminate,
            .ne => if (iv.lo > 0.0 or iv.hi < 0.0) .definitely_true else if (iv.lo == 0.0 and iv.hi == 0.0) .definitely_false else .indeterminate,
        };
    }

    fn contractBoxHC4(self: *const TransSolver, box: []RealInterval, vals: []RealInterval) bool {
        for (0..3) |_| {
            for (box) |b| if (b.empty) return false;
            for (self.required_defined_nodes.items) |req_nid| {
                const req_iv = self.encloseNodeOnBox(req_nid, box, vals);
                if (req_iv.empty) return false;
                if (!self.contractBackward(req_nid, RealInterval.entire, box, vals)) return false;
            }
            for (self.clauses.items) |cl| {
                if (cl.len == 0) return false;
                if (cl.len == 1) {
                    const a = cl[0];
                    if (a.req_node) |rn| {
                        const rn_iv = self.encloseNodeOnBox(rn, box, vals);
                        if (rn_iv.empty) return false;
                        if (!self.contractBackward(rn, RealInterval.entire, box, vals)) return false;
                    }
                    const iv = self.encloseNodeOnBox(a.expr, box, vals);
                    if (evalAtomInterval(iv, a.kind) == .definitely_false) return false;
                    const tgt: ?RealInterval = switch (a.kind) {
                        .le, .lt => RealInterval.init(-std.math.inf(f64), 0.0),
                        .eq => RealInterval.exact(0.0),
                        .ne => null,
                    };
                    if (tgt) |t_iv| {
                        if (!self.contractBackward(a.expr, t_iv, box, vals)) return false;
                    }
                } else {
                    self.evalAllOnBox(box, vals);
                    var active_count: usize = 0;
                    var last_active: TransAtom = undefined;
                    var satisfied = false;
                    for (cl) |a| {
                        if (a.req_node) |rn| {
                            if (vals[rn].empty) continue;
                            if (!self.isSubtreeTotallyDefinedOnBox(rn, vals)) {
                                if (evalAtomInterval(vals[a.expr], a.kind) != .definitely_false) {
                                    active_count += 1;
                                    last_active = a;
                                }
                                continue;
                            }
                        }
                        const st = evalAtomInterval(vals[a.expr], a.kind);
                        if (st == .definitely_true) {
                            satisfied = true;
                            break;
                        }
                        if (st == .indeterminate) {
                            active_count += 1;
                            last_active = a;
                        }
                    }
                    if (!satisfied) {
                        if (active_count == 0) return false;
                        if (active_count == 1) {
                            if (last_active.req_node) |rn| {
                                if (!self.contractBackward(rn, RealInterval.entire, box, vals)) return false;
                            }
                            const tgt: ?RealInterval = switch (last_active.kind) {
                                .le, .lt => RealInterval.init(-std.math.inf(f64), 0.0),
                                .eq => RealInterval.exact(0.0),
                                .ne => null,
                            };
                            if (tgt) |t_iv| {
                                if (!self.contractBackward(last_active.expr, t_iv, box, vals)) return false;
                            }
                        }
                    }
                }
            }
        }
        return true;
    }

    pub fn isSubtreeTotallyDefinedOnBox(self: *const TransSolver, nid: TransNodeId, vals: []const RealInterval) bool {
        if (vals[nid].empty) return false;
        return switch (self.nodes.items[nid]) {
            .constant, .variable => true,
            .unary => |u| switch (u.op) {
                .log, .rsqrt => !vals[u.arg].empty and vals[u.arg].lo > 0.0 and self.isSubtreeTotallyDefinedOnBox(u.arg, vals),
                .sqrt => !vals[u.arg].empty and vals[u.arg].lo >= 0.0 and self.isSubtreeTotallyDefinedOnBox(u.arg, vals),
                else => self.isSubtreeTotallyDefinedOnBox(u.arg, vals),
            },
            .binary => |b| switch (b.op) {
                .div => !vals[b.rhs].empty and !(vals[b.rhs].lo <= 0.0 and vals[b.rhs].hi >= 0.0) and
                    self.isSubtreeTotallyDefinedOnBox(b.lhs, vals) and self.isSubtreeTotallyDefinedOnBox(b.rhs, vals),
                else => self.isSubtreeTotallyDefinedOnBox(b.lhs, vals) and self.isSubtreeTotallyDefinedOnBox(b.rhs, vals),
            },
        };
    }

    const isSubtreeDefinedAtPoint = isSubtreeTotallyDefinedOnBox;

    fn isAtomTotallyDefinedOnBox(self: *const TransSolver, a: TransAtom, vals: []const RealInterval) bool {
        if (a.req_node) |rn| {
            if (!self.isSubtreeTotallyDefinedOnBox(rn, vals)) return false;
        }
        return self.isSubtreeTotallyDefinedOnBox(a.expr, vals);
    }

    fn isAtomEmptyOnBox(a: TransAtom, vals: []const RealInterval) bool {
        if (a.req_node) |rn| {
            if (vals[rn].empty) return true;
        }
        return vals[a.expr].empty;
    }

    fn areRequiredNodesTotallyDefinedOnBox(self: *const TransSolver, vals: []const RealInterval) bool {
        for (self.required_defined_nodes.items) |req_nid| {
            if (!self.isSubtreeTotallyDefinedOnBox(req_nid, vals)) return false;
        }
        return true;
    }

    fn checkConcretePoint(
        self: *const TransSolver,
        pt: []const f64,
        pt_box_scratch: []RealInterval,
        vals_scratch: []RealInterval,
    ) bool {
        for (pt, 0..) |v, i| {
            if (!self.var_domains.items[i].contains(v)) return false;
            pt_box_scratch[i] = RealInterval.exact(v);
        }
        self.evalAllOnBox(pt_box_scratch, vals_scratch);
        if (!self.areRequiredNodesTotallyDefinedOnBox(vals_scratch)) return false;
        for (self.clauses.items) |cl| {
            var clause_ok = false;
            for (cl) |a| {
                if (self.isAtomTotallyDefinedOnBox(a, vals_scratch) and
                    evalAtomInterval(vals_scratch[a.expr], a.kind) == .definitely_true)
                {
                    clause_ok = true;
                    break;
                }
            }
            if (!clause_ok) return false;
        }
        return true;
    }

    /// Adaptive outward-rounded Taylor-Model + HC4 Branch-and-Prune `QF_NRA_TRANS` solver!
    pub fn solve(self: *const TransSolver) TransError!TransResult {
        const n = self.var_domains.items.len;
        const vals_scratch = try self.allocator.alloc(RealInterval, self.nodes.items.len);
        defer if (vals_scratch.len > 0) self.allocator.free(vals_scratch);

        if (n == 0) {
            self.evalAllOnBox(&.{}, vals_scratch);
            for (self.required_defined_nodes.items) |req_nid| {
                if (vals_scratch[req_nid].empty) return .unsat;
                if (!self.isSubtreeDefinedAtPoint(req_nid, vals_scratch)) return .unknown;
            }
            var any_indet = false;
            for (self.clauses.items) |cl| {
                var sat_c = false;
                var indet_c = false;
                for (cl) |a| {
                    if (!self.isAtomTotallyDefinedOnBox(a, vals_scratch)) {
                        if (!isAtomEmptyOnBox(a, vals_scratch)) indet_c = true;
                        continue;
                    }
                    switch (evalAtomInterval(vals_scratch[a.expr], a.kind)) {
                        .definitely_true => {
                            sat_c = true;
                            break;
                        },
                        .indeterminate => indet_c = true,
                        .definitely_false => {},
                    }
                }
                if (!sat_c) {
                    if (!indet_c) return .unsat;
                    any_indet = true;
                }
            }
            if (!any_indet) return .{ .sat = &.{} };
            return .unknown;
        }

        for (self.var_domains.items) |d| {
            if (d.empty) return .unsat;
        }

        const pt_cand = try self.allocator.alloc(f64, n);
        defer self.allocator.free(pt_cand);
        const pt_box = try self.allocator.alloc(RealInterval, n);
        defer self.allocator.free(pt_box);

        // Worklist of sub-boxes (`each entry is []RealInterval of length n`):
        var stack: std.ArrayList([]RealInterval) = .empty;
        defer {
            for (stack.items) |b| self.allocator.free(b);
            stack.deinit(self.allocator);
        }

        const root_box = try self.allocator.dupe(RealInterval, self.var_domains.items);
        {
            errdefer self.allocator.free(root_box);
            try stack.append(self.allocator, root_box);
        }

        var explored: usize = 0;
        var unresolved_leaves: usize = 0;

        while (stack.items.len > 0) {
            const box = stack.pop().?;
            defer self.allocator.free(box);

            explored += 1;
            if (explored > self.max_boxes) {
                unresolved_leaves += 1;
                break;
            }

            if (!self.contractBoxHC4(box, vals_scratch)) {
                continue; // Certified UNSAT on this sub-box!
            }

            // Check clause enclosures on the contracted sub-box, then require concrete point verification!
            var all_clauses_true = true;
            var box_refuted = false;
            for (self.clauses.items) |cl| {
                var c_true = false;
                var c_any_possible = false;
                for (cl) |a| {
                    if (a.req_node) |rn| {
                        const rn_iv = self.encloseNodeOnBox(rn, box, vals_scratch);
                        if (rn_iv.empty) continue;
                        if (!self.isSubtreeTotallyDefinedOnBox(rn, vals_scratch)) {
                            const iv0 = self.encloseNodeOnBox(a.expr, box, vals_scratch);
                            if (evalAtomInterval(iv0, a.kind) != .definitely_false) c_any_possible = true;
                            continue;
                        }
                    }
                    const iv = self.encloseNodeOnBox(a.expr, box, vals_scratch);
                    switch (evalAtomInterval(iv, a.kind)) {
                        .definitely_true => {
                            c_true = true;
                            c_any_possible = true;
                            break;
                        },
                        .indeterminate => c_any_possible = true,
                        .definitely_false => {},
                    }
                }
                if (!c_any_possible) {
                    box_refuted = true;
                    break;
                }
                if (!c_true) all_clauses_true = false;
            }
            if (box_refuted) continue;

            // Every returned witness MUST pass `checkConcretePoint` (total definedness + point satisfaction)!
            for (0..n) |i| pt_cand[i] = box[i].midpoint();
            if (self.checkConcretePoint(pt_cand, pt_box, vals_scratch)) {
                const witness = try self.allocator.dupe(f64, pt_cand);
                return .{ .sat = witness };
            }

            // Probe interior/unit/boundary candidates on early iterations or when `all_clauses_true` hit an isolated pole (e.g. `x = 0.0` in `[-1, 1]`)!
            if (explored <= 16 or all_clauses_true) {
                for ([_]f64{ 0.0, 1.0, -1.0, 0.5, -0.5 }) |probe_v| {
                    for (0..n) |i| {
                        pt_cand[i] = if (box[i].contains(probe_v)) probe_v else box[i].midpoint();
                    }
                    if (self.checkConcretePoint(pt_cand, pt_box, vals_scratch)) {
                        const witness = try self.allocator.dupe(f64, pt_cand);
                        return .{ .sat = witness };
                    }
                }
                for ([_]bool{ false, true }) |use_hi| {
                    for (0..n) |i| {
                        const ep = if (use_hi) box[i].hi else box[i].lo;
                        pt_cand[i] = if (std.math.isFinite(ep)) ep else box[i].midpoint();
                    }
                    if (self.checkConcretePoint(pt_cand, pt_box, vals_scratch)) {
                        const witness = try self.allocator.dupe(f64, pt_cand);
                        return .{ .sat = witness };
                    }
                }
            }

            // Select variable to split (preferring infinite intervals first, then widest splittable span)!
            var split_v: ?usize = null;
            var best_w: f64 = 0.0;
            for (0..n) |i| {
                const b = box[i];
                if (!isSplittableInterval(b)) continue;
                if (!std.math.isFinite(b.lo) or !std.math.isFinite(b.hi)) {
                    split_v = i;
                    best_w = std.math.inf(f64);
                    break;
                }
                const w = b.width();
                if (w > best_w) {
                    best_w = w;
                    split_v = i;
                }
            }

            const sv = split_v orelse {
                unresolved_leaves += 1;
                continue;
            };

            const cur_b = box[sv];
            const split_pt: f64 = blk: {
                if (cur_b.lo == -std.math.inf(f64) and cur_b.hi == std.math.inf(f64)) break :blk 0.0;
                if (cur_b.lo == -std.math.inf(f64)) break :blk if (cur_b.hi > -1.0) @min(0.0, cur_b.hi - 4.0) else cur_b.hi * 2.0;
                if (cur_b.hi == std.math.inf(f64)) break :blk if (cur_b.lo < 1.0) @max(0.0, cur_b.lo + 4.0) else cur_b.lo * 2.0;
                // Prefer splitting at `0.0` if `0.0` lies well inside `[lo, hi]` (separates signs cleanly for `abs`/`silu`/MVT!):
                const w = cur_b.hi - cur_b.lo;
                if (cur_b.lo < -0.1 * w and cur_b.hi > 0.1 * w) break :blk 0.0;
                break :blk cur_b.midpoint();
            };

            if (split_pt <= cur_b.lo or split_pt >= cur_b.hi) {
                unresolved_leaves += 1;
                continue;
            }

            const left_box = try self.allocator.dupe(RealInterval, box);
            var owns_left = true;
            errdefer if (owns_left) self.allocator.free(left_box);
            left_box[sv] = RealInterval.init(cur_b.lo, split_pt);

            const right_box = try self.allocator.dupe(RealInterval, box);
            var owns_right = true;
            errdefer if (owns_right) self.allocator.free(right_box);
            right_box[sv] = RealInterval.init(split_pt, cur_b.hi);

            try stack.append(self.allocator, right_box);
            owns_right = false;
            try stack.append(self.allocator, left_box);
            owns_left = false;
        }

        if (unresolved_leaves == 0 and stack.items.len == 0) {
            return .unsat;
        }
        return .unknown;
    }

    /// Computes a certified rigorous outward enclosure `[out_lo, out_hi]` of `expr_id` over all feasible
    /// points satisfying `self.clauses` (subdividing up to `subdiv_budget` boxes for tight Taylor-Model bounds!),
    /// AND formally verifies whether `expr_id in [lo_bound, hi_bound]`!
    pub const encloseBound = verifyAndEncloseBound;

    const AdaptiveEnclosure = struct {
        infeasible_domain: bool,
        has_undefined: bool,
        hull: RealInterval,
    };

    pub fn verifyAndEncloseBound(
        self: *TransSolver,
        expr_id: TransNodeId,
        lo_bound: f64,
        hi_bound: f64,
        subdiv_budget: usize,
    ) TransError!BoundCheckResult {
        // 0. Fast O(1) root-box HC4 + TaylorModel1D check before subdividing!
        const ae_root = try self.computeAdaptiveEnclosure(expr_id, 1);
        if (ae_root.infeasible_domain) {
            return .{ .proved = true, .enclosure = RealInterval.empty_set };
        }
        if (!ae_root.has_undefined and !ae_root.hull.empty and ae_root.hull.lo >= lo_bound and ae_root.hull.hi <= hi_bound) {
            return .{ .proved = true, .enclosure = ae_root.hull };
        }
        // 1. Compute tight outward range hull across up to `subdiv_budget` adaptive sub-boxes:
        const ae = if (subdiv_budget > 1) try self.computeAdaptiveEnclosure(expr_id, subdiv_budget) else ae_root;
        if (ae.infeasible_domain) {
            return .{ .proved = true, .enclosure = RealInterval.empty_set };
        }
        if (ae.has_undefined or ae.hull.empty) {
            // Distinguish genuinely infeasible constraints from an undefined expression on a feasible box!
            var feas = try self.solve();
            defer feas.deinit(self.allocator);
            if (feas == .unsat) {
                return .{ .proved = true, .enclosure = RealInterval.empty_set };
            }
            return .{ .proved = false, .enclosure = ae.hull };
        }
        const enc = ae.hull;
        if (enc.lo >= lo_bound and enc.hi <= hi_bound) {
            return .{ .proved = true, .enclosure = enc };
        }

        // 2. If coarse enclosure slightly exceeded `[lo_bound, hi_bound]`, run exact refutation queries
        //    `expr < lo_bound` (`lo_bound - expr > 0`) and `expr > hi_bound` (`expr - hi_bound > 0`)!
        var tight_lo = enc.lo;
        var tight_hi = enc.hi;
        const base_clauses_len = self.clauses.items.len;
        defer {
            while (self.clauses.items.len > base_clauses_len) {
                const popped = self.clauses.pop().?;
                if (popped.len > 0) self.allocator.free(popped);
            }
        }

        var lo_ok = (enc.lo >= lo_bound);
        if (!lo_ok and std.math.isFinite(lo_bound)) {
            const lb_node = try self.mkConst(lo_bound);
            // Violating lower bound: `expr - lo_bound < 0`!
            const viol_lo = try self.mkBinary(.sub, expr_id, lb_node);
            try self.addUnitAtom(viol_lo, .lt);
            var r_lo = try self.solve();
            defer r_lo.deinit(self.allocator);
            const popped = self.clauses.pop().?;
            if (popped.len > 0) self.allocator.free(popped);
            if (r_lo == .unsat) {
                lo_ok = true;
                tight_lo = @max(tight_lo, lo_bound);
            }
        }

        var hi_ok = (enc.hi <= hi_bound);
        if (lo_ok and !hi_ok and std.math.isFinite(hi_bound)) {
            const hb_node = try self.mkConst(hi_bound);
            // Violating upper bound: `hi_bound - expr < 0`!
            const viol_hi = try self.mkBinary(.sub, hb_node, expr_id);
            try self.addUnitAtom(viol_hi, .lt);
            var r_hi = try self.solve();
            defer r_hi.deinit(self.allocator);
            const popped = self.clauses.pop().?;
            if (popped.len > 0) self.allocator.free(popped);
            if (r_hi == .unsat) {
                hi_ok = true;
                tight_hi = @min(tight_hi, hi_bound);
            }
        }

        return .{
            .proved = (lo_ok and hi_ok),
            .enclosure = RealInterval.init(tight_lo, tight_hi),
        };
    }

    fn markNodeVars(self: *const TransSolver, nid: TransNodeId, mask: []bool) void {
        switch (self.nodes.items[nid]) {
            .constant => {},
            .variable => |v| if (v < mask.len) {
                mask[v] = true;
            },
            .unary => |u| self.markNodeVars(u.arg, mask),
            .binary => |b| {
                self.markNodeVars(b.lhs, mask);
                self.markNodeVars(b.rhs, mask);
            },
        }
    }

    fn computeAdaptiveEnclosure(self: *const TransSolver, expr_id: TransNodeId, budget: usize) TransError!AdaptiveEnclosure {
        const n = self.var_domains.items.len;
        const vals_scratch = try self.allocator.alloc(RealInterval, self.nodes.items.len);
        defer if (vals_scratch.len > 0) self.allocator.free(vals_scratch);

        if (n == 0) {
            self.evalAllOnBox(&.{}, vals_scratch);
            for (self.required_defined_nodes.items) |req_nid| {
                if (vals_scratch[req_nid].empty) {
                    return .{ .infeasible_domain = true, .has_undefined = false, .hull = RealInterval.empty_set };
                }
                if (!self.isSubtreeTotallyDefinedOnBox(req_nid, vals_scratch)) {
                    return .{ .infeasible_domain = false, .has_undefined = true, .hull = vals_scratch[expr_id] };
                }
            }
            for (self.clauses.items) |cl| {
                var any_possible = false;
                for (cl) |a| {
                    if (!isAtomEmptyOnBox(a, vals_scratch) and evalAtomInterval(vals_scratch[a.expr], a.kind) != .definitely_false) {
                        any_possible = true;
                        break;
                    }
                }
                if (!any_possible) {
                    return .{ .infeasible_domain = true, .has_undefined = false, .hull = RealInterval.empty_set };
                }
            }
            const v_iv = vals_scratch[expr_id];
            const undef = v_iv.empty or !self.isSubtreeTotallyDefinedOnBox(expr_id, vals_scratch);
            return .{ .infeasible_domain = false, .has_undefined = undef, .hull = v_iv };
        }
        for (self.var_domains.items) |d| {
            if (d.empty) return .{ .infeasible_domain = true, .has_undefined = false, .hull = RealInterval.empty_set };
        }

        // Track variables directly referenced by `expr_id` (plus coupled constraint variables) so
        // unrelated variables in scope (`e.g. y, vx, vy, th`) are NEVER needlessly subdivided!
        const rel_vars = try self.allocator.alloc(bool, n);
        defer self.allocator.free(rel_vars);
        @memset(rel_vars, false);
        self.markNodeVars(expr_id, rel_vars);
        for (self.required_defined_nodes.items) |req_nid| self.markNodeVars(req_nid, rel_vars);
        const cl_vars = try self.allocator.alloc(bool, n);
        defer self.allocator.free(cl_vars);
        for (0..2) |_| {
            for (self.clauses.items) |cl| {
                @memset(cl_vars, false);
                for (cl) |a| {
                    self.markNodeVars(a.expr, cl_vars);
                    if (a.req_node) |rn| self.markNodeVars(rn, cl_vars);
                }
                var touches = false;
                var cnt: usize = 0;
                for (0..n) |vi| {
                    if (cl_vars[vi]) {
                        cnt += 1;
                        if (rel_vars[vi]) touches = true;
                    }
                }
                if (touches and cnt > 1) {
                    for (0..n) |vi| if (cl_vars[vi]) {
                        rel_vars[vi] = true;
                    };
                }
            }
        }

        const QItem = struct {
            box: []RealInterval,
            enc: RealInterval,
            has_undef: bool,
        };
        var queue: std.ArrayList(QItem) = .empty;
        defer {
            for (queue.items) |it| self.allocator.free(it.box);
            queue.deinit(self.allocator);
        }

        const root = try self.allocator.dupe(RealInterval, self.var_domains.items);
        if (!self.contractBoxHC4(root, vals_scratch)) {
            self.allocator.free(root);
            return .{ .infeasible_domain = true, .has_undefined = false, .hull = RealInterval.empty_set };
        }
        const root_enc = self.encloseNodeOnBox(expr_id, root, vals_scratch);
        const root_undef = root_enc.empty or !self.isSubtreeTotallyDefinedOnBox(expr_id, vals_scratch) or !self.areRequiredNodesTotallyDefinedOnBox(vals_scratch);
        {
            errdefer self.allocator.free(root);
            try queue.append(self.allocator, .{ .box = root, .enc = root_enc, .has_undef = root_undef });
        }

        var splits: usize = 0;
        var settled_hull = RealInterval.empty_set;
        var has_undefined = false;

        while (splits < budget and queue.items.len > 0) {
            var worst_i: usize = 0;
            var worst_w: f64 = -1.0;
            for (queue.items, 0..) |it, qi| {
                const w = if (it.enc.empty or it.has_undef) std.math.inf(f64) else it.enc.width();
                if (w > worst_w) {
                    worst_w = w;
                    worst_i = qi;
                }
            }
            if (worst_w <= 1.0e-12) break;

            const cur = queue.swapRemove(worst_i);
            defer self.allocator.free(cur.box);

            var split_v: ?usize = null;
            var best_bw: f64 = 0.0;
            for (0..n) |i| {
                if (!rel_vars[i]) continue;
                if (!isSplittableInterval(cur.box[i])) continue;
                if (!std.math.isFinite(cur.box[i].lo) or !std.math.isFinite(cur.box[i].hi)) {
                    split_v = i;
                    break;
                }
                const bw = cur.box[i].width();
                if (bw > best_bw) {
                    best_bw = bw;
                    split_v = i;
                }
            }
            const sv = split_v orelse {
                if (cur.enc.empty or cur.has_undef) has_undefined = true;
                settled_hull = RealInterval.hull(settled_hull, cur.enc);
                continue;
            };

            const cb = cur.box[sv];
            const mid = if (!std.math.isFinite(cb.lo) and !std.math.isFinite(cb.hi))
                0.0
            else if (!std.math.isFinite(cb.lo))
                (if (cb.hi > 0.0) 0.0 else cb.hi - 4.0)
            else if (!std.math.isFinite(cb.hi))
                (if (cb.lo < 0.0) 0.0 else cb.lo + 4.0)
            else
                cb.midpoint();

            if (mid <= cb.lo or mid >= cb.hi) {
                if (cur.enc.empty or cur.has_undef) has_undefined = true;
                settled_hull = RealInterval.hull(settled_hull, cur.enc);
                continue;
            }

            const lb = try self.allocator.dupe(RealInterval, cur.box);
            lb[sv] = RealInterval.init(cb.lo, mid);
            if (self.contractBoxHC4(lb, vals_scratch)) {
                const l_enc = self.encloseNodeOnBox(expr_id, lb, vals_scratch);
                const l_undef = l_enc.empty or !self.isSubtreeTotallyDefinedOnBox(expr_id, vals_scratch) or !self.areRequiredNodesTotallyDefinedOnBox(vals_scratch);
                errdefer self.allocator.free(lb);
                try queue.append(self.allocator, .{ .box = lb, .enc = l_enc, .has_undef = l_undef });
            } else {
                self.allocator.free(lb);
            }

            const rb = try self.allocator.dupe(RealInterval, cur.box);
            rb[sv] = RealInterval.init(mid, cb.hi);
            if (self.contractBoxHC4(rb, vals_scratch)) {
                const r_enc = self.encloseNodeOnBox(expr_id, rb, vals_scratch);
                const r_undef = r_enc.empty or !self.isSubtreeTotallyDefinedOnBox(expr_id, vals_scratch) or !self.areRequiredNodesTotallyDefinedOnBox(vals_scratch);
                errdefer self.allocator.free(rb);
                try queue.append(self.allocator, .{ .box = rb, .enc = r_enc, .has_undef = r_undef });
            } else {
                self.allocator.free(rb);
            }
            splits += 1;
        }

        for (queue.items) |it| {
            if (it.enc.empty or it.has_undef) has_undefined = true;
            settled_hull = RealInterval.hull(settled_hull, it.enc);
        }
        return .{
            .infeasible_domain = (settled_hull.empty and !has_undefined),
            .has_undefined = has_undefined,
            .hull = settled_hull,
        };
    }

    /// Global Transcendental Optimization (`OMT_TRANS`) with rigorous tri-state status (`sat` / `unsat` / `unknown`):
    /// - `status == .sat` (`feasible == true`) ONLY when at least one concrete witness point is proved to satisfy all
    ///   clauses AND evaluate to a non-empty objective interval; `opt_bounds` then soundly brackets the global optimum `f*`.
    /// - `status == .unsat` ONLY when every branch of the search domain is rigorously refuted by constraint propagation.
    /// - `status == .unknown` whenever neither a feasible witness nor a complete refutation is established.
    pub fn optimize(
        self: *const TransSolver,
        expr_id: TransNodeId,
        direction: OptDirection,
        subdiv_budget: usize,
        tol_in: f64,
    ) TransError!OptTransResult {
        const tol = @max(tol_in, 1.0e-12);
        const n = self.var_domains.items.len;
        const vals_scratch = try self.allocator.alloc(RealInterval, self.nodes.items.len);
        defer if (vals_scratch.len > 0) self.allocator.free(vals_scratch);

        if (n == 0) {
            self.evalAllOnBox(&.{}, vals_scratch);
            var any_indet = false;
            for (self.required_defined_nodes.items) |req_nid| {
                if (vals_scratch[req_nid].empty) {
                    return .{
                        .status = .unsat,
                        .feasible = false,
                        .incomplete = false,
                        .opt_bounds = RealInterval.empty_set,
                        .boxes_explored = 1,
                    };
                }
                if (!self.isSubtreeDefinedAtPoint(req_nid, vals_scratch)) {
                    any_indet = true;
                }
            }
            for (self.clauses.items) |cl| {
                var sat_c = false;
                var indet_c = false;
                for (cl) |a| {
                    if (!self.isAtomTotallyDefinedOnBox(a, vals_scratch)) {
                        if (!isAtomEmptyOnBox(a, vals_scratch)) indet_c = true;
                        continue;
                    }
                    switch (evalAtomInterval(vals_scratch[a.expr], a.kind)) {
                        .definitely_true => {
                            sat_c = true;
                            break;
                        },
                        .indeterminate => indet_c = true,
                        .definitely_false => {},
                    }
                }
                if (!sat_c) {
                    if (!indet_c) {
                        return .{
                            .status = .unsat,
                            .feasible = false,
                            .incomplete = false,
                            .opt_bounds = RealInterval.empty_set,
                            .boxes_explored = 1,
                        };
                    }
                    any_indet = true;
                }
            }
            const obj_iv = vals_scratch[expr_id];
            if (obj_iv.empty or !self.isSubtreeDefinedAtPoint(expr_id, vals_scratch)) {
                return .{
                    .status = .unknown,
                    .feasible = false,
                    .incomplete = true,
                    .opt_bounds = RealInterval.empty_set,
                    .boxes_explored = 1,
                };
            }
            if (any_indet) {
                return .{
                    .status = .unknown,
                    .feasible = false,
                    .incomplete = true,
                    .opt_bounds = obj_iv,
                    .boxes_explored = 1,
                };
            }
            const width_exceeded = !std.math.isFinite(obj_iv.lo) or !std.math.isFinite(obj_iv.hi) or obj_iv.width() > tol;
            return .{
                .status = .sat,
                .feasible = true,
                .incomplete = width_exceeded,
                .opt_bounds = obj_iv,
                .witness = &.{},
                .boxes_explored = 1,
            };
        }

        for (self.var_domains.items) |d| {
            if (d.empty) return .{ .status = .unsat, .feasible = false, .opt_bounds = RealInterval.empty_set };
        }

        const rel_vars = try self.allocator.alloc(bool, n);
        defer self.allocator.free(rel_vars);
        @memset(rel_vars, false);
        self.markNodeVars(expr_id, rel_vars);
        for (self.required_defined_nodes.items) |req_nid| self.markNodeVars(req_nid, rel_vars);
        for (self.clauses.items) |cl| {
            for (cl) |a| {
                self.markNodeVars(a.expr, rel_vars);
                if (a.req_node) |rn| self.markNodeVars(rn, rel_vars);
            }
        }

        const pt_cand = try self.allocator.alloc(f64, n);
        defer self.allocator.free(pt_cand);
        const pt_box = try self.allocator.alloc(RealInterval, n);
        defer self.allocator.free(pt_box);

        var best_witness: ?[]f64 = null;
        errdefer if (best_witness) |bw| if (bw.len > 0) self.allocator.free(bw);
        var has_witness = false;
        // For `.minimize`: any verified feasible point `x` gives certified upper bound `f* <= eval(x).hi`!
        // For `.maximize`: any verified feasible point `x` gives certified lower bound `f* >= eval(x).lo`!
        var incumbent_hi: f64 = std.math.inf(f64);
        var incumbent_lo: f64 = -std.math.inf(f64);

        const tryUpdateIncumbent = struct {
            fn probe(
                solver: *const TransSolver,
                eid: TransNodeId,
                dir: OptDirection,
                cand: []const f64,
                pbox: []RealInterval,
                vscratch: []RealInterval,
                inc_lo: *f64,
                inc_hi: *f64,
                best_w: *?[]f64,
                found_w: *bool,
            ) Allocator.Error!void {
                if (!solver.checkConcretePoint(cand, pbox, vscratch)) return;
                if (!solver.isSubtreeDefinedAtPoint(eid, vscratch)) return;
                const f_iv = vscratch[eid];
                if (f_iv.empty) return;
                const first = !found_w.*;
                if (dir == .minimize) {
                    if (first or f_iv.hi < inc_hi.*) {
                        inc_hi.* = f_iv.hi;
                        if (best_w.*) |bw| {
                            @memcpy(bw, cand);
                        } else {
                            best_w.* = try solver.allocator.dupe(f64, cand);
                        }
                        found_w.* = true;
                    }
                } else {
                    if (first or f_iv.lo > inc_lo.*) {
                        inc_lo.* = f_iv.lo;
                        if (best_w.*) |bw| {
                            @memcpy(bw, cand);
                        } else {
                            best_w.* = try solver.allocator.dupe(f64, cand);
                        }
                        found_w.* = true;
                    }
                }
            }
        }.probe;

        const OptBox = struct {
            box: []RealInterval,
            enc: RealInterval,
        };
        var queue: std.ArrayList(OptBox) = .empty;
        defer {
            for (queue.items) |it| self.allocator.free(it.box);
            queue.deinit(self.allocator);
        }

        const root = try self.allocator.dupe(RealInterval, self.var_domains.items);
        if (!self.contractBoxHC4(root, vals_scratch)) {
            self.allocator.free(root);
            return .{ .status = .unsat, .feasible = false, .opt_bounds = RealInterval.empty_set, .boxes_explored = 1 };
        }
        const root_enc = self.encloseNodeOnBox(expr_id, root, vals_scratch);
        if (root_enc.empty) {
            self.allocator.free(root);
            // Constraints did not refute `root`, only the objective domain is empty here -> `unknown`!
            return .{
                .status = .unknown,
                .feasible = false,
                .incomplete = true,
                .opt_bounds = RealInterval.empty_set,
                .boxes_explored = 1,
            };
        }
        {
            errdefer self.allocator.free(root);
            try queue.append(self.allocator, .{ .box = root, .enc = root_enc });
        }

        // Probe root midpoint + origin/unit points first!
        for (0..n) |i| pt_cand[i] = root[i].midpoint();
        try tryUpdateIncumbent(self, expr_id, direction, pt_cand, pt_box, vals_scratch, &incumbent_lo, &incumbent_hi, &best_witness, &has_witness);
        for ([_]f64{ 0.0, 1.0, -1.0 }) |pv| {
            for (0..n) |i| pt_cand[i] = if (root[i].contains(pv)) pv else root[i].midpoint();
            try tryUpdateIncumbent(self, expr_id, direction, pt_cand, pt_box, vals_scratch, &incumbent_lo, &incumbent_hi, &best_witness, &has_witness);
        }

        var settled_dual_lo: f64 = std.math.inf(f64);
        var settled_dual_hi: f64 = -std.math.inf(f64);
        var any_unrefuted = false;
        var hit_unsplittable_or_empty_obj = false;
        var explored: usize = 0;

        while (explored < subdiv_budget and queue.items.len > 0) {
            // Select box with best optimistic bound (`min enc.lo` for `.minimize`, `max enc.hi` for `.maximize`)!
            var best_qi: usize = 0;
            for (queue.items, 0..) |it, qi| {
                const better = if (direction == .minimize)
                    (it.enc.lo < queue.items[best_qi].enc.lo)
                else
                    (it.enc.hi > queue.items[best_qi].enc.hi);
                if (better) best_qi = qi;
            }

            const cur_best = queue.items[best_qi].enc;
            if (has_witness) {
                if (direction == .minimize) {
                    const glb = @min(settled_dual_lo, cur_best.lo);
                    if (std.math.isFinite(incumbent_hi) and std.math.isFinite(glb) and subUp(incumbent_hi, glb) <= tol) break;
                } else {
                    const gub = @max(settled_dual_hi, cur_best.hi);
                    if (std.math.isFinite(incumbent_lo) and std.math.isFinite(gub) and subUp(gub, incumbent_lo) <= tol) break;
                }
            }

            const cur = queue.swapRemove(best_qi);
            defer self.allocator.free(cur.box);
            explored += 1;

            // Verify clause status directly on `cur.box` too so refuted boxes are pruned immediately!
            var box_refuted = false;
            for (self.clauses.items) |cl| {
                var c_any_possible = false;
                for (cl) |a| {
                    if (a.req_node) |rn| {
                        const rn_iv = self.encloseNodeOnBox(rn, cur.box, vals_scratch);
                        if (rn_iv.empty) continue;
                    }
                    const iv = self.encloseNodeOnBox(a.expr, cur.box, vals_scratch);
                    if (evalAtomInterval(iv, a.kind) != .definitely_false) {
                        c_any_possible = true;
                        break;
                    }
                }
                if (!c_any_possible) {
                    box_refuted = true;
                    break;
                }
            }
            if (box_refuted) continue;

            // Fathom dominated sub-boxes ONLY when a verified feasible incumbent exists!
            if (has_witness and direction == .minimize and cur.enc.lo > incumbent_hi) continue;
            if (has_witness and direction == .maximize and cur.enc.hi < incumbent_lo) continue;

            // Probe box midpoint + `TaylorModelND` quadratic/gradient step!
            for (0..n) |i| pt_cand[i] = cur.box[i].midpoint();
            try tryUpdateIncumbent(self, expr_id, direction, pt_cand, pt_box, vals_scratch, &incumbent_lo, &incumbent_hi, &best_witness, &has_witness);

            var active_vars: [TaylorModelND.max_dim]u32 = undefined;
            var active_cnt: usize = 0;
            var split_v: ?usize = null;
            if (self.collectActiveVarsND(expr_id, &active_vars, &active_cnt) and active_cnt >= 1 and active_cnt <= TaylorModelND.max_dim) {
                var sub_doms: [TaylorModelND.max_dim]RealInterval = undefined;
                var ok_nd = true;
                for (0..active_cnt) |k| {
                    const dom = cur.box[active_vars[k]];
                    if (dom.empty or !std.math.isFinite(dom.lo) or !std.math.isFinite(dom.hi) or subUp(dom.hi, dom.lo) > 16.0) {
                        ok_nd = false;
                        break;
                    }
                    sub_doms[k] = dom;
                }
                if (ok_nd) {
                    const tm_nd = self.evalTaylorND(expr_id, active_vars[0..active_cnt], sub_doms[0..active_cnt], cur.box);
                    // Probe quadratic/gradient step in normalized coordinates `z_k in [-1, 1]`!
                    for (0..n) |i| pt_cand[i] = cur.box[i].midpoint();
                    for (0..active_cnt) |k| {
                        const vid = active_vars[k];
                        const dom = cur.box[vid];
                        const mid_k = dom.midpoint();
                        const rad_k = 0.5 * (dom.hi - dom.lo);
                        const ck = tm_nd.lin[k];
                        const qkk = tm_nd.quad[k][k];
                        var z_step: f64 = if (direction == .minimize)
                            (if (ck > 0.0) -0.9 else if (ck < 0.0) 0.9 else 0.0)
                        else
                            (if (ck > 0.0) 0.9 else if (ck < 0.0) -0.9 else 0.0);
                        if ((direction == .minimize and qkk > 1.0e-12) or (direction == .maximize and qkk < -1.0e-12)) {
                            const z_v = -ck / (2.0 * qkk);
                            z_step = std.math.clamp(z_v, -1.0, 1.0);
                        }
                        pt_cand[vid] = std.math.clamp(mid_k + rad_k * z_step, dom.lo, dom.hi);
                    }
                    try tryUpdateIncumbent(self, expr_id, direction, pt_cand, pt_box, vals_scratch, &incumbent_lo, &incumbent_hi, &best_witness, &has_witness);

                    // Sensitivity-guided variable selection: pick splittable `vid` with largest `|lin[k]| + sum_j |quad[k][j]|`!
                    var best_sens: f64 = 0.0;
                    for (0..active_cnt) |k| {
                        const vid = active_vars[k];
                        if (!isSplittableInterval(cur.box[vid])) continue;
                        const rad_k = 0.5 * subUp(cur.box[vid].hi, cur.box[vid].lo);
                        var sens = @abs(tm_nd.lin[k]) + @abs(tm_nd.quad[k][k]);
                        for (0..active_cnt) |j| {
                            if (j < k) sens += 0.5 * @abs(tm_nd.quad[j][k]);
                            if (j > k) sens += 0.5 * @abs(tm_nd.quad[k][j]);
                        }
                        // Weight by relative box span so flat objectives (`0` gradient) still split wide constraint variables!
                        const score = sens + 1.0e-18 * rad_k;
                        if (score > best_sens) {
                            best_sens = score;
                            split_v = vid;
                        }
                    }
                }
            }

            if (split_v == null) {
                var best_bw: f64 = 0.0;
                for (0..n) |i| {
                    if (!rel_vars[i]) continue;
                    if (!isSplittableInterval(cur.box[i])) continue;
                    if (!std.math.isFinite(cur.box[i].lo) or !std.math.isFinite(cur.box[i].hi)) {
                        split_v = i;
                        break;
                    }
                    const bw = cur.box[i].width();
                    if (bw > best_bw) {
                        best_bw = bw;
                        split_v = i;
                    }
                }
            }

            const sv = split_v orelse {
                any_unrefuted = true;
                hit_unsplittable_or_empty_obj = true;
                settled_dual_lo = @min(settled_dual_lo, cur.enc.lo);
                settled_dual_hi = @max(settled_dual_hi, cur.enc.hi);
                continue;
            };

            const cb = cur.box[sv];
            const mid = if (!std.math.isFinite(cb.lo) and !std.math.isFinite(cb.hi))
                0.0
            else if (!std.math.isFinite(cb.lo))
                (if (cb.hi > 0.0) 0.0 else cb.hi - 4.0)
            else if (!std.math.isFinite(cb.hi))
                (if (cb.lo < 0.0) 0.0 else cb.lo + 4.0)
            else
                cb.midpoint();

            if (mid <= cb.lo or mid >= cb.hi) {
                any_unrefuted = true;
                hit_unsplittable_or_empty_obj = true;
                settled_dual_lo = @min(settled_dual_lo, cur.enc.lo);
                settled_dual_hi = @max(settled_dual_hi, cur.enc.hi);
                continue;
            }

            for ([_]RealInterval{ RealInterval.init(cb.lo, mid), RealInterval.init(mid, cb.hi) }) |half_iv| {
                const ch_box = try self.allocator.dupe(RealInterval, cur.box);
                ch_box[sv] = half_iv;
                if (self.contractBoxHC4(ch_box, vals_scratch)) {
                    const ch_enc = self.encloseNodeOnBox(expr_id, ch_box, vals_scratch);
                    if (ch_enc.empty) {
                        any_unrefuted = true;
                        hit_unsplittable_or_empty_obj = true;
                    } else if (!(has_witness and direction == .minimize and ch_enc.lo > incumbent_hi) and
                        !(has_witness and direction == .maximize and ch_enc.hi < incumbent_lo))
                    {
                        for (0..n) |i| pt_cand[i] = ch_box[i].midpoint();
                        try tryUpdateIncumbent(self, expr_id, direction, pt_cand, pt_box, vals_scratch, &incumbent_lo, &incumbent_hi, &best_witness, &has_witness);
                        errdefer self.allocator.free(ch_box);
                        try queue.append(self.allocator, .{ .box = ch_box, .enc = ch_enc });
                        continue;
                    }
                }
                self.allocator.free(ch_box);
            }
        }

        var global_lo = settled_dual_lo;
        var global_hi = settled_dual_hi;
        for (queue.items) |it| {
            global_lo = @min(global_lo, it.enc.lo);
            global_hi = @max(global_hi, it.enc.hi);
            any_unrefuted = true;
        }

        if (has_witness) {
            const bw: []f64 = best_witness orelse &[_]f64{};
            if (direction == .minimize) {
                const lo_cert = @min(global_lo, incumbent_hi);
                const bounds = RealInterval.init(lo_cert, incumbent_hi);
                const inc = hit_unsplittable_or_empty_obj or !std.math.isFinite(bounds.lo) or !std.math.isFinite(bounds.hi) or subUp(bounds.hi, bounds.lo) > tol;
                return .{
                    .status = .sat,
                    .feasible = true,
                    .incomplete = inc,
                    .opt_bounds = bounds,
                    .witness = bw,
                    .boxes_explored = explored,
                };
            } else {
                const hi_cert = @max(global_hi, incumbent_lo);
                const bounds = RealInterval.init(incumbent_lo, hi_cert);
                const inc = hit_unsplittable_or_empty_obj or !std.math.isFinite(bounds.lo) or !std.math.isFinite(bounds.hi) or subUp(bounds.hi, bounds.lo) > tol;
                return .{
                    .status = .sat,
                    .feasible = true,
                    .incomplete = inc,
                    .opt_bounds = bounds,
                    .witness = bw,
                    .boxes_explored = explored,
                };
            }
        }

        if (best_witness) |bw| {
            if (bw.len > 0) self.allocator.free(bw);
        }

        if (!any_unrefuted) {
            return .{
                .status = .unsat,
                .feasible = false,
                .incomplete = false,
                .opt_bounds = RealInterval.empty_set,
                .boxes_explored = explored,
            };
        }
        const unref_bounds = if (global_lo <= global_hi) RealInterval.init(global_lo, global_hi) else RealInterval.empty_set;
        return .{
            .status = .unknown,
            .feasible = false,
            .incomplete = true,
            .opt_bounds = unref_bounds,
            .witness = &.{},
            .boxes_explored = explored,
        };
    }
};

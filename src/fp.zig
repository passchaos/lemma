const std = @import("std");
const bv = @import("bv.zig");

pub const AigLit = bv.AigLit;
pub const BvVal = bv.BvVal;
pub const BvBuilder = bv.BvBuilder;
pub const BvError = bv.BvError;

pub const FpError = BvError || error{
    FormatTooWideForExactArith,
};

pub const FpFormat = enum {
    /// OCP FP8 E4M3FN: 1 sign, 4 exp (bias 7), 3 frac. No Inf; NaN is exp=15, frac=7 (0x7F/0xFF).
    fp8_e4m3fn,
    /// Brain Float 16: 1 sign, 8 exp (bias 127), 7 frac. Canonical qNaN = 0x7FC0.
    bf16,
    /// IEEE-754 binary16: 1 sign, 5 exp (bias 15), 10 frac. Canonical qNaN = 0x7E00.
    f16,
    /// IEEE-754 binary32: 1 sign, 8 exp (bias 127), 23 frac. Canonical qNaN = 0x7FC00000.
    f32,
    /// IEEE-754 binary64: 1 sign, 11 exp (bias 1023), 52 frac. Canonical qNaN = 0x7FF8000000000000.
    f64,

    pub const Info = struct {
        width: u8,
        exp_bits: u8,
        frac_bits: u8,
        sig_bits: u8,
        bias: i32,
        exp_all_ones: u64,
        frac_all_ones: u64,
        has_inf: bool,
        canonical_qnan: u64,
        pos_zero: u64,
        neg_zero: u64,
        pos_one: u64,
        pos_inf: u64,
        neg_inf: u64,
    };

    pub fn info(self: FpFormat) Info {
        return switch (self) {
            .fp8_e4m3fn => .{
                .width = 8,
                .exp_bits = 4,
                .frac_bits = 3,
                .sig_bits = 4,
                .bias = 7,
                .exp_all_ones = 0xF,
                .frac_all_ones = 0x7,
                .has_inf = false,
                .canonical_qnan = 0x7F,
                .pos_zero = 0x00,
                .neg_zero = 0x80,
                .pos_one = 0x38,
                .pos_inf = 0x7F, // no Inf in E4M3FN
                .neg_inf = 0xFF,
            },
            .bf16 => .{
                .width = 16,
                .exp_bits = 8,
                .frac_bits = 7,
                .sig_bits = 8,
                .bias = 127,
                .exp_all_ones = 0xFF,
                .frac_all_ones = 0x7F,
                .has_inf = true,
                .canonical_qnan = 0x7FC0,
                .pos_zero = 0x0000,
                .neg_zero = 0x8000,
                .pos_one = 0x3F80,
                .pos_inf = 0x7F80,
                .neg_inf = 0xFF80,
            },
            .f16 => .{
                .width = 16,
                .exp_bits = 5,
                .frac_bits = 10,
                .sig_bits = 11,
                .bias = 15,
                .exp_all_ones = 0x1F,
                .frac_all_ones = 0x3FF,
                .has_inf = true,
                .canonical_qnan = 0x7E00,
                .pos_zero = 0x0000,
                .neg_zero = 0x8000,
                .pos_one = 0x3C00,
                .pos_inf = 0x7C00,
                .neg_inf = 0xFC00,
            },
            .f32 => .{
                .width = 32,
                .exp_bits = 8,
                .frac_bits = 23,
                .sig_bits = 24,
                .bias = 127,
                .exp_all_ones = 0xFF,
                .frac_all_ones = 0x7F_FFFF,
                .has_inf = true,
                .canonical_qnan = 0x7FC0_0000,
                .pos_zero = 0x0000_0000,
                .neg_zero = 0x8000_0000,
                .pos_one = 0x3F80_0000,
                .pos_inf = 0x7F80_0000,
                .neg_inf = 0xFF80_0000,
            },
            .f64 => .{
                .width = 64,
                .exp_bits = 11,
                .frac_bits = 52,
                .sig_bits = 53,
                .bias = 1023,
                .exp_all_ones = 0x7FF,
                .frac_all_ones = 0x000F_FFFF_FFFF_FFFF,
                .has_inf = true,
                .canonical_qnan = 0x7FF8_0000_0000_0000,
                .pos_zero = 0x0000_0000_0000_0000,
                .neg_zero = 0x8000_0000_0000_0000,
                .pos_one = 0x3FF0_0000_0000_0000,
                .pos_inf = 0x7FF0_0000_0000_0000,
                .neg_inf = 0xFFF0_0000_0000_0000,
            },
        };
    }
};

pub const FpVal = struct {
    fmt: FpFormat,
    bits: BvVal,

    pub fn isConst(self: FpVal) ?u64 {
        return self.bits.isConst();
    }
};

fn bvLexLess(a: BvVal, b: BvVal) bool {
    var i: usize = a.width;
    while (i > 0) {
        i -= 1;
        if (a.bits[i] != b.bits[i]) return a.bits[i] < b.bits[i];
    }
    return false;
}

/// Exact IEEE-754-2008 Floating-Point (`QF_FP`, Round-to-Nearest-Even) circuit builder
/// backed by `BvBuilder`'s structurally hashconsed AIG.
pub const FpBuilder = struct {
    bvb: *BvBuilder,

    pub fn init(bvb: *BvBuilder) FpBuilder {
        return .{ .bvb = bvb };
    }

    pub fn fpConst(fmt: FpFormat, raw_bits: u64) BvError!FpVal {
        return .{ .fmt = fmt, .bits = try BvBuilder.bvConst(fmt.info().width, raw_bits) };
    }

    pub fn fpVar(self: *FpBuilder, fmt: FpFormat, name: []const u8) BvError!FpVal {
        return .{ .fmt = fmt, .bits = try self.bvb.bvVar(name, fmt.info().width) };
    }

    pub fn fpPosZero(fmt: FpFormat) BvError!FpVal {
        return fpConst(fmt, fmt.info().pos_zero);
    }

    pub fn fpNegZero(fmt: FpFormat) BvError!FpVal {
        return fpConst(fmt, fmt.info().neg_zero);
    }

    pub fn fpOne(fmt: FpFormat) BvError!FpVal {
        return fpConst(fmt, fmt.info().pos_one);
    }

    pub fn fpCanonicalNaN(fmt: FpFormat) BvError!FpVal {
        return fpConst(fmt, fmt.info().canonical_qnan);
    }

    pub fn fpSign(x: FpVal) AigLit {
        return x.bits.bits[x.fmt.info().width - 1];
    }

    pub fn fpExp(x: FpVal) BvError!BvVal {
        const fi = x.fmt.info();
        return BvBuilder.bvExtract(x.bits, fi.width - 2, fi.frac_bits);
    }

    pub fn fpFrac(x: FpVal) BvError!BvVal {
        const fi = x.fmt.info();
        return BvBuilder.bvExtract(x.bits, fi.frac_bits - 1, 0);
    }

    fn pack(fmt: FpFormat, sign: AigLit, exp_v: BvVal, frac_v: BvVal) BvError!FpVal {
        const fi = fmt.info();
        var s_bv: BvVal = .{ .width = 1 };
        s_bv.bits[0] = sign;
        const hi = try BvBuilder.bvConcat(s_bv, exp_v);
        const full = try BvBuilder.bvConcat(hi, frac_v);
        std.debug.assert(full.width == fi.width);
        return .{ .fmt = fmt, .bits = full };
    }

    pub fn fpIte(self: *FpBuilder, cond: AigLit, t: FpVal, e: FpVal) BvError!FpVal {
        std.debug.assert(t.fmt == e.fmt);
        return .{ .fmt = t.fmt, .bits = try self.bvb.bvIte(cond, t.bits, e.bits) };
    }

    // --- Sign Operations & Classification Predicates (All 5 Formats) ---

    pub fn fpNeg(x: FpVal) FpVal {
        var out = x;
        const msb = x.fmt.info().width - 1;
        out.bits.bits[msb] = bv.aigNot(out.bits.bits[msb]);
        return out;
    }

    pub fn fpAbs(x: FpVal) FpVal {
        var out = x;
        const msb = x.fmt.info().width - 1;
        out.bits.bits[msb] = bv.aig_false;
        return out;
    }

    pub fn fpIsZero(self: *FpBuilder, x: FpVal) BvError!AigLit {
        const fi = x.fmt.info();
        const mag = try BvBuilder.bvExtract(x.bits, fi.width - 2, 0);
        return self.bvb.bvEq(mag, try BvBuilder.bvConst(fi.width - 1, 0));
    }

    pub fn fpIsPosZero(self: *FpBuilder, x: FpVal) BvError!AigLit {
        return self.bvb.bvEq(x.bits, try BvBuilder.bvConst(x.fmt.info().width, x.fmt.info().pos_zero));
    }

    pub fn fpIsNegZero(self: *FpBuilder, x: FpVal) BvError!AigLit {
        return self.bvb.bvEq(x.bits, try BvBuilder.bvConst(x.fmt.info().width, x.fmt.info().neg_zero));
    }

    pub fn fpIsSubnormal(self: *FpBuilder, x: FpVal) BvError!AigLit {
        const fi = x.fmt.info();
        const e_zero = try self.bvb.bvEq(try fpExp(x), try BvBuilder.bvConst(fi.exp_bits, 0));
        const f_nz = try self.bvb.bvNe(try fpFrac(x), try BvBuilder.bvConst(fi.frac_bits, 0));
        return self.bvb.aig.mkAnd(e_zero, f_nz);
    }

    pub fn fpIsInf(self: *FpBuilder, x: FpVal) BvError!AigLit {
        const fi = x.fmt.info();
        if (!fi.has_inf) return bv.aig_false;
        const e_max = try self.bvb.bvEq(try fpExp(x), try BvBuilder.bvConst(fi.exp_bits, fi.exp_all_ones));
        const f_zero = try self.bvb.bvEq(try fpFrac(x), try BvBuilder.bvConst(fi.frac_bits, 0));
        return self.bvb.aig.mkAnd(e_max, f_zero);
    }

    pub fn fpIsNaN(self: *FpBuilder, x: FpVal) BvError!AigLit {
        const fi = x.fmt.info();
        const e_max = try self.bvb.bvEq(try fpExp(x), try BvBuilder.bvConst(fi.exp_bits, fi.exp_all_ones));
        if (!fi.has_inf) {
            // FP8 E4M3FN: only exp==0xF && frac==0x7 is NaN.
            const f_max = try self.bvb.bvEq(try fpFrac(x), try BvBuilder.bvConst(fi.frac_bits, fi.frac_all_ones));
            return self.bvb.aig.mkAnd(e_max, f_max);
        }
        const f_nz = try self.bvb.bvNe(try fpFrac(x), try BvBuilder.bvConst(fi.frac_bits, 0));
        return self.bvb.aig.mkAnd(e_max, f_nz);
    }

    pub fn fpIsFinite(self: *FpBuilder, x: FpVal) BvError!AigLit {
        const nan = try self.fpIsNaN(x);
        const inf = try self.fpIsInf(x);
        return bv.aigNot(try self.bvb.aig.mkOr(nan, inf));
    }

    pub fn fpIsNormal(self: *FpBuilder, x: FpVal) BvError!AigLit {
        const fi = x.fmt.info();
        const e_nz = try self.bvb.bvNe(try fpExp(x), try BvBuilder.bvConst(fi.exp_bits, 0));
        const fin = try self.fpIsFinite(x);
        return self.bvb.aig.mkAnd(e_nz, fin);
    }

    // --- Comparisons & Equality (All 5 Formats) ---

    /// Exact bitwise equality (`===`): distinguishes `-0.0` vs `+0.0` and NaN payloads.
    pub fn fpBitEq(self: *FpBuilder, a: FpVal, b: FpVal) BvError!AigLit {
        if (a.fmt != b.fmt) return error.WidthMismatch;
        return self.bvb.bvEq(a.bits, b.bits);
    }

    /// Bitwise exact on all non-NaN values (including `-0.0` vs `+0.0`), and both-NaN agree.
    pub fn fpCanonicalEq(self: *FpBuilder, a: FpVal, b: FpVal) BvError!AigLit {
        if (a.fmt != b.fmt) return error.WidthMismatch;
        const na = try self.fpIsNaN(a);
        const nb = try self.fpIsNaN(b);
        const both_nan = try self.bvb.aig.mkAnd(na, nb);
        const neither_nan = bv.aigNot(try self.bvb.aig.mkOr(na, nb));
        const bit_eq = try self.bvb.bvEq(a.bits, b.bits);
        return self.bvb.aig.mkOr(both_nan, try self.bvb.aig.mkAnd(neither_nan, bit_eq));
    }

    /// IEEE-754 `==`: `-0.0 == +0.0`, `NaN != NaN`.
    pub fn fpEq(self: *FpBuilder, a: FpVal, b: FpVal) BvError!AigLit {
        if (a.fmt != b.fmt) return error.WidthMismatch;
        const any_nan = try self.bvb.aig.mkOr(try self.fpIsNaN(a), try self.fpIsNaN(b));
        const both_zero = try self.bvb.aig.mkAnd(try self.fpIsZero(a), try self.fpIsZero(b));
        const same_bits = try self.bvb.bvEq(a.bits, b.bits);
        return self.bvb.aig.mkAnd(bv.aigNot(any_nan), try self.bvb.aig.mkOr(same_bits, both_zero));
    }

    /// IEEE-754 `<`: NaN -> false, `-0.0 < +0.0` -> false.
    pub fn fpLt(self: *FpBuilder, a: FpVal, b: FpVal) BvError!AigLit {
        if (a.fmt != b.fmt) return error.WidthMismatch;
        const fi = a.fmt.info();
        const any_nan = try self.bvb.aig.mkOr(try self.fpIsNaN(a), try self.fpIsNaN(b));
        const both_zero = try self.bvb.aig.mkAnd(try self.fpIsZero(a), try self.fpIsZero(b));
        const valid = bv.aigNot(try self.bvb.aig.mkOr(any_nan, both_zero));

        const sa = fpSign(a);
        const sb = fpSign(b);
        const mag_a = try BvBuilder.bvExtract(a.bits, fi.width - 2, 0);
        const mag_b = try BvBuilder.bvExtract(b.bits, fi.width - 2, 0);

        // neg < pos (when not both zero)
        const neg_pos = try self.bvb.aig.mkAnd(sa, bv.aigNot(sb));
        // both pos: mag_a < mag_b
        const both_pos = try self.bvb.aig.mkAnd(bv.aigNot(sa), bv.aigNot(sb));
        const pos_lt = try self.bvb.aig.mkAnd(both_pos, try self.bvb.bvUlt(mag_a, mag_b));
        // both neg: mag_b < mag_a
        const both_neg = try self.bvb.aig.mkAnd(sa, sb);
        const neg_lt = try self.bvb.aig.mkAnd(both_neg, try self.bvb.bvUlt(mag_b, mag_a));

        const raw_lt = try self.bvb.aig.mkOr(neg_pos, try self.bvb.aig.mkOr(pos_lt, neg_lt));
        return self.bvb.aig.mkAnd(valid, raw_lt);
    }

    pub fn fpLe(self: *FpBuilder, a: FpVal, b: FpVal) BvError!AigLit {
        return self.bvb.aig.mkOr(try self.fpLt(a, b), try self.fpEq(a, b));
    }

    pub fn fpGt(self: *FpBuilder, a: FpVal, b: FpVal) BvError!AigLit {
        return self.fpLt(b, a);
    }

    pub fn fpGe(self: *FpBuilder, a: FpVal, b: FpVal) BvError!AigLit {
        return self.fpLe(b, a);
    }

    // --- Min / Max (IEEE-754-2019 minimum/maximum, IEEE-754-2008 minNum/maxNum, and naive ternary) ---

    /// IEEE-754-2019 `minimum`: NaN propagates to canonical qNaN; `-0.0 < +0.0`.
    pub fn fpMin(self: *FpBuilder, a: FpVal, b: FpVal) BvError!FpVal {
        if (a.fmt != b.fmt) return error.WidthMismatch;
        const any_nan = try self.bvb.aig.mkOr(try self.fpIsNaN(a), try self.fpIsNaN(b));
        const both_zero = try self.bvb.aig.mkAnd(try self.fpIsZero(a), try self.fpIsZero(b));
        const any_neg_zero = try self.bvb.aig.mkOr(try self.fpIsNegZero(a), try self.fpIsNegZero(b));
        const zero_res = try self.fpIte(any_neg_zero, try fpNegZero(a.fmt), try fpPosZero(a.fmt));
        const ord_res = try self.fpIte(try self.fpLt(a, b), a, b);
        const non_nan = try self.fpIte(both_zero, zero_res, ord_res);
        return self.fpIte(any_nan, try fpCanonicalNaN(a.fmt), non_nan);
    }

    /// IEEE-754-2019 `maximum`: NaN propagates to canonical qNaN; `+0.0 > -0.0`.
    pub fn fpMax(self: *FpBuilder, a: FpVal, b: FpVal) BvError!FpVal {
        if (a.fmt != b.fmt) return error.WidthMismatch;
        const any_nan = try self.bvb.aig.mkOr(try self.fpIsNaN(a), try self.fpIsNaN(b));
        const both_zero = try self.bvb.aig.mkAnd(try self.fpIsZero(a), try self.fpIsZero(b));
        const any_pos_zero = try self.bvb.aig.mkOr(try self.fpIsPosZero(a), try self.fpIsPosZero(b));
        const zero_res = try self.fpIte(any_pos_zero, try fpPosZero(a.fmt), try fpNegZero(a.fmt));
        const ord_res = try self.fpIte(try self.fpGt(a, b), a, b);
        const non_nan = try self.fpIte(both_zero, zero_res, ord_res);
        return self.fpIte(any_nan, try fpCanonicalNaN(a.fmt), non_nan);
    }

    /// IEEE-754-2008 `minNum`: prefers non-NaN operand; `-0.0 < +0.0`.
    pub fn fpMinNum(self: *FpBuilder, a: FpVal, b: FpVal) BvError!FpVal {
        if (a.fmt != b.fmt) return error.WidthMismatch;
        const na = try self.fpIsNaN(a);
        const nb = try self.fpIsNaN(b);
        const both_nan = try self.bvb.aig.mkAnd(na, nb);
        const base = try self.fpMin(a, b);
        const pick_b = try self.fpIte(na, b, base);
        const pick_a = try self.fpIte(nb, a, pick_b);
        return self.fpIte(both_nan, try fpCanonicalNaN(a.fmt), pick_a);
    }

    /// Naive `a < b ? a : b` (exhibits the classic signed-zero bug on `(-0.0, +0.0)`!).
    pub fn fpNaiveMin(self: *FpBuilder, a: FpVal, b: FpVal) BvError!FpVal {
        if (a.fmt != b.fmt) return error.WidthMismatch;
        return self.fpIte(try self.fpLt(a, b), a, b);
    }

    // --- Exact Bit-Level RNE Arithmetic (`fpAdd`, `fpSub`, `fpMul`, `fpFma`, `fpCast`) ---

    const Unpacked = struct {
        sign: AigLit,
        /// Signed 16-bit unbiased exponent of the implicit/leading bit (`e_min` for subnormals).
        exp: BvVal,
        /// `sig_bits`-wide significand (`[1, frac]` for normals, `[0, frac]` for subnormals).
        sig: BvVal,
    };

    fn unpackFiniteNonZero(self: *FpBuilder, x: FpVal) BvError!Unpacked {
        const fi = x.fmt.info();
        const raw_e = try fpExp(x);
        const raw_f = try fpFrac(x);
        const e_is_zero = try self.bvb.bvEq(raw_e, try BvBuilder.bvConst(fi.exp_bits, 0));

        // Significand: bit `sig_bits - 1` is `!e_is_zero`, lower `frac_bits` are `raw_f`.
        var lead: BvVal = .{ .width = 1 };
        lead.bits[0] = bv.aigNot(e_is_zero);
        const sig = try BvBuilder.bvConcat(lead, raw_f);

        // Unbiased 16-bit signed exponent: `e_is_zero ? (1 - bias) : (zeroExt(raw_e) - bias)`.
        const e16 = try BvBuilder.bvZeroExt(raw_e, 16 - fi.exp_bits);
        const bias16 = try BvBuilder.bvConst(16, @as(u64, @bitCast(@as(i64, fi.bias))));
        const norm_exp = try self.bvb.bvSub(e16, bias16);
        const sub_exp = try BvBuilder.bvConst(16, @as(u64, @bitCast(@as(i64, 1 - fi.bias))));
        const exp = try self.bvb.bvIte(e_is_zero, sub_exp, norm_exp);

        return .{ .sign = fpSign(x), .exp = exp, .sig = sig };
    }

    /// Shifts `val` right by `shift` (width `shift.width`), returning `(shifted, sticky_bit)`
    /// where `sticky_bit == 1` iff any shifted-out bit was `1`.
    fn rightShiftSticky(self: *FpBuilder, val: BvVal, shift: BvVal) BvError!struct { val: BvVal, sticky: AigLit } {
        const w = val.width;
        var cur = val;
        var sticky: AigLit = bv.aig_false;

        var step: u8 = 1;
        var stage: u8 = 0;
        while (stage < shift.width and step < w) : (stage += 1) {
            const cond = shift.bits[stage];
            // Collect OR of bits `[0..step-1]` that would be shifted out if `cond == 1`.
            var dropped: AigLit = bv.aig_false;
            for (0..step) |bit| dropped = try self.bvb.aig.mkOr(dropped, cur.bits[bit]);
            sticky = try self.bvb.aig.mkOr(sticky, try self.bvb.aig.mkAnd(cond, dropped));

            var shifted: BvVal = .{ .width = w };
            for (0..w) |bit| {
                shifted.bits[bit] = if (bit + step < w) cur.bits[bit + step] else bv.aig_false;
            }
            cur = try self.bvb.bvIte(cond, shifted, cur);
            step = if (step <= 32) step * 2 else w;
        }

        // If `shift >= w`, entire `cur` shifts out into `sticky` and result becomes 0.
        const is_over = try self.bvb.bvUge(shift, try BvBuilder.bvConst(shift.width, w));
        var any_cur: AigLit = bv.aig_false;
        for (0..w) |bit| any_cur = try self.bvb.aig.mkOr(any_cur, cur.bits[bit]);
        sticky = try self.bvb.aig.mkOr(sticky, try self.bvb.aig.mkAnd(is_over, any_cur));
        cur = try self.bvb.bvIte(is_over, try BvBuilder.bvConst(w, 0), cur);

        return .{ .val = cur, .sticky = sticky };
    }

    /// Priority-encoder CLZ for `val` (`1..64` bits), returning 16-bit unsigned leading zero count.
    fn countLeadingZeros16(self: *FpBuilder, val: BvVal) BvError!BvVal {
        var res = try BvBuilder.bvConst(16, val.width);
        // Walk from LSB to MSB so the highest `1` bit wins via ITE chain.
        for (0..val.width) |bit| {
            const lz_val: u64 = @as(u64, val.width - 1) - @as(u64, @intCast(bit));
            res = try self.bvb.bvIte(val.bits[bit], try BvBuilder.bvConst(16, lz_val), res);
        }
        return res;
    }

    /// Unified exact IEEE-754 Round-to-Nearest-Even (RNE) normalizer & rounder.
    /// Input exact magnitude is `raw_sig * 2^{raw_lsb_exp} + (extra_sticky ? tiny_eps : 0)`
    /// where `raw_sig.width >= fmt.sig_bits + 3`.
    fn normalizeAndRoundRne(
        self: *FpBuilder,
        fmt: FpFormat,
        res_sign: AigLit,
        raw_sig: BvVal,
        raw_lsb_exp: BvVal, // signed 16-bit binary weight of bit 0 of `raw_sig`
        extra_sticky: AigLit,
    ) BvError!FpVal {
        const fi = fmt.info();
        const w = raw_sig.width;
        const p = fi.sig_bits;
        std.debug.assert(w >= p + 2);

        // 1. Check exact zero.
        const sig_zero = try self.bvb.bvEq(raw_sig, try BvBuilder.bvConst(w, 0));
        const is_exact_zero = try self.bvb.aig.mkAnd(sig_zero, bv.aigNot(extra_sticky));

        // 2. Left-normalize so MSB is at bit `w - 1`.
        const lz16 = try self.countLeadingZeros16(raw_sig);
        const lz_w = if (w <= 16)
            try BvBuilder.bvExtract(lz16, w - 1, 0)
        else
            try BvBuilder.bvZeroExt(lz16, w - 16);
        const norm_sig = try self.bvb.bvShl(raw_sig, lz_w);

        // Unbiased exponent of leading 1: `lead_exp = raw_lsb_exp + (w - 1) - lz16`.
        const lead_exp = try self.bvb.bvSub(
            try self.bvb.bvAdd(raw_lsb_exp, try BvBuilder.bvConst(16, w - 1)),
            lz16,
        );

        // 3. Subnormal handling: `e_min = 1 - bias`.
        const e_min_i64: i64 = 1 - fi.bias;
        const e_min16 = try BvBuilder.bvConst(16, @as(u64, @bitCast(e_min_i64)));
        const is_sub = try self.bvb.bvSlt(lead_exp, e_min16);

        // If subnormal, shift `norm_sig` right by `e_min - lead_exp` (1..w) so bit `w - 1` has weight `e_min`!
        const sub_delta = try self.bvb.bvSub(e_min16, lead_exp);
        const shift_amt = try self.bvb.bvIte(is_sub, sub_delta, try BvBuilder.bvConst(16, 0));
        const shifted = try self.rightShiftSticky(norm_sig, shift_amt);
        const aligned = shifted.val;
        const sticky_low = try self.bvb.aig.mkOr(shifted.sticky, extra_sticky);

        // Base biased exponent (16-bit signed): `is_sub ? 0 : (lead_exp - e_min + 1)`.
        const norm_biased = try self.bvb.bvAdd(
            try self.bvb.bvSub(lead_exp, e_min16),
            try BvBuilder.bvConst(16, 1),
        );
        const base_exp16 = try self.bvb.bvIte(is_sub, try BvBuilder.bvConst(16, 0), norm_biased);

        // 4. Extract kept significand (`p` bits), guard bit, and full sticky bit.
        const kept_sig = try BvBuilder.bvExtract(aligned, w - 1, w - p);
        const guard = aligned.bits[w - p - 1];
        var tail_sticky = sticky_low;
        var bit_idx: usize = 0;
        while (bit_idx + p + 1 < w) : (bit_idx += 1) {
            tail_sticky = try self.bvb.aig.mkOr(tail_sticky, aligned.bits[bit_idx]);
        }

        // Exact IEEE-754 RNE round-up: `guard & (tail_sticky | kept_sig[0])`.
        const round_up = try self.bvb.aig.mkAnd(guard, try self.bvb.aig.mkOr(tail_sticky, kept_sig.bits[0]));

        // 5. Increment `(p + 1)`-bit significand and handle carry into exponent.
        const kept_ext = try BvBuilder.bvZeroExt(kept_sig, 1);
        var inc_bv = try BvBuilder.bvConst(p + 1, 0);
        inc_bv.bits[0] = round_up;
        const rounded = try self.bvb.bvAdd(kept_ext, inc_bv);

        const carry_out = rounded.bits[p]; // normal 1.11..1 + 1 => 10.00..0
        const sub_to_norm = try self.bvb.aig.mkAnd(is_sub, rounded.bits[p - 1]); // subnormal 0.11..1 + 1 => 1.00..0
        const bump_exp = try self.bvb.aig.mkOr(carry_out, sub_to_norm);

        var exp_inc = try BvBuilder.bvConst(16, 0);
        exp_inc.bits[0] = bump_exp;
        const final_exp16 = try self.bvb.bvAdd(base_exp16, exp_inc);
        const final_frac_raw = try BvBuilder.bvExtract(rounded, fi.frac_bits - 1, 0);
        const final_frac = try self.bvb.bvIte(carry_out, try BvBuilder.bvConst(fi.frac_bits, 0), final_frac_raw);

        // 6. Pack normal/subnormal, handle overflow & exact zero.
        const packed_exp = try BvBuilder.bvExtract(final_exp16, fi.exp_bits - 1, 0);
        const normal_res = try pack(fmt, res_sign, packed_exp, final_frac);

        const zero_res = try pack(
            fmt,
            res_sign,
            try BvBuilder.bvConst(fi.exp_bits, 0),
            try BvBuilder.bvConst(fi.frac_bits, 0),
        );

        if (fi.has_inf) {
            const ovf = try self.bvb.bvSge(final_exp16, try BvBuilder.bvConst(16, fi.exp_all_ones));
            const inf_res = try pack(
                fmt,
                res_sign,
                try BvBuilder.bvConst(fi.exp_bits, fi.exp_all_ones),
                try BvBuilder.bvConst(fi.frac_bits, 0),
            );
            const with_ovf = try self.fpIte(ovf, inf_res, normal_res);
            return self.fpIte(is_exact_zero, zero_res, with_ovf);
        } else {
            // FP8 E4M3FN: non-saturating overflow produces signed NaN (exp=15, frac=7).
            const gt_max = try self.bvb.bvSgt(final_exp16, try BvBuilder.bvConst(16, fi.exp_all_ones));
            const eq_max = try self.bvb.bvEq(final_exp16, try BvBuilder.bvConst(16, fi.exp_all_ones));
            const frac_max = try self.bvb.bvEq(final_frac, try BvBuilder.bvConst(fi.frac_bits, fi.frac_all_ones));
            const ovf = try self.bvb.aig.mkOr(gt_max, try self.bvb.aig.mkAnd(eq_max, frac_max));
            const nan_res = try pack(
                fmt,
                res_sign,
                try BvBuilder.bvConst(fi.exp_bits, fi.exp_all_ones),
                try BvBuilder.bvConst(fi.frac_bits, fi.frac_all_ones),
            );
            const with_ovf = try self.fpIte(ovf, nan_res, normal_res);
            return self.fpIte(is_exact_zero, zero_res, with_ovf);
        }
    }

    /// Exact IEEE-754 RNE `a + b` (all 5 formats: FP8 E4M3FN, BF16, F16, F32, F64!).
    pub fn fpAdd(self: *FpBuilder, a_in: FpVal, b_in: FpVal) FpError!FpVal {
        if (a_in.fmt != b_in.fmt) return error.WidthMismatch;
        const fmt = a_in.fmt;
        const fi = fmt.info();

        // 1. Exact 0-ULP SoftFloat constant folding!
        if (a_in.isConst()) |ca| {
            if (b_in.isConst()) |cb| {
                return fpConst(fmt, SoftFloat.add(fmt, ca, cb));
            }
        }

        // 2. Canonicalize commutative operand order (`a + b === b + a` in IEEE-754 RNE with canonical qNaN).
        const a = if (bvLexLess(b_in.bits, a_in.bits)) b_in else a_in;
        const b = if (bvLexLess(b_in.bits, a_in.bits)) a_in else b_in;

        // 3. Exact 0-ULP IEEE-754 algebraic identities when one operand is constant!
        if (a.isConst() != null or b.isConst() != null) {
            const var_op = if (b.isConst() != null) a else b;
            const cst = if (b.isConst()) |cb| cb else a.isConst().?;
            if (SoftFloat.isNaN(fmt, cst)) return fpCanonicalNaN(fmt);
            if (cst == fi.neg_zero) {
                // `x + (-0.0)`: bitwise identity on all non-NaN (including `-0.0` and `+0.0`), canonicalizes NaN!
                return self.fpIte(try self.fpIsNaN(var_op), try fpCanonicalNaN(fmt), var_op);
            }
            if (cst == fi.pos_zero) {
                // `x + (+0.0)`: turns `-0.0` into `+0.0`, preserves all other non-NaNs, canonicalizes NaN!
                const non_zero = try self.fpIte(try self.fpIsZero(var_op), try fpPosZero(fmt), var_op);
                return self.fpIte(try self.fpIsNaN(var_op), try fpCanonicalNaN(fmt), non_zero);
            }
        }
        const p = fi.sig_bits;
        const acc_w: u8 = p + 4; // 1 overflow bit + p sig bits + 3 guard/round/sticky bits
        if (acc_w > 64) return error.FormatTooWideForExactArith;

        const nan_a = try self.fpIsNaN(a);
        const nan_b = try self.fpIsNaN(b);
        const inf_a = try self.fpIsInf(a);
        const inf_b = try self.fpIsInf(b);
        const zero_a = try self.fpIsZero(a);
        const zero_b = try self.fpIsZero(b);
        const sa = fpSign(a);
        const sb = fpSign(b);

        // Unpack finite non-zero paths.
        const ua = try self.unpackFiniteNonZero(a);
        const ub = try self.unpackFiniteNonZero(b);

        const a_ge_b = try self.bvb.bvSge(ua.exp, ub.exp);
        const big_exp = try self.bvb.bvIte(a_ge_b, ua.exp, ub.exp);
        const small_exp = try self.bvb.bvIte(a_ge_b, ub.exp, ua.exp);
        const big_sig = try self.bvb.bvIte(a_ge_b, ua.sig, ub.sig);
        const small_sig = try self.bvb.bvIte(a_ge_b, ub.sig, ua.sig);
        const big_sign = try self.bvb.aig.mkIte(a_ge_b, ua.sign, ub.sign);
        const small_sign = try self.bvb.aig.mkIte(a_ge_b, ub.sign, ua.sign);

        const delta = try self.bvb.bvSub(big_exp, small_exp);

        // Align both significands into `acc_w` bits with 3 low guard/round/sticky bits (`<< 3`).
        const big_ext = try self.bvb.bvShl(try BvBuilder.bvZeroExt(big_sig, 4), try BvBuilder.bvConst(acc_w, 3));
        const small_ext = try self.bvb.bvShl(try BvBuilder.bvZeroExt(small_sig, 4), try BvBuilder.bvConst(acc_w, 3));
        const shifted = try self.rightShiftSticky(small_ext, delta);
        const small_al = shifted.val;
        const sticky = shifted.sticky;

        const same_sign = try self.bvb.aig.mkEq(big_sign, small_sign);
        const sum_mag = try self.bvb.bvAdd(big_ext, small_al);

        // Effective subtraction with exact sticky-bit borrow!
        const big_ge_small = try self.bvb.bvUge(big_ext, small_al);
        const raw_diff_bs = try self.bvb.bvSub(big_ext, small_al);
        var sticky_sub = try BvBuilder.bvConst(acc_w, 0);
        sticky_sub.bits[0] = sticky;
        const diff_bs = try self.bvb.bvSub(raw_diff_bs, sticky_sub);
        const diff_sb = try self.bvb.bvSub(small_al, big_ext);
        const diff_mag = try self.bvb.bvIte(big_ge_small, diff_bs, diff_sb);
        const diff_sign_raw = try self.bvb.aig.mkIte(big_ge_small, big_sign, small_sign);

        // Exact cancellation (`diff_mag == 0 && !sticky`) yields `+0.0` in RNE!
        const diff_zero = try self.bvb.aig.mkAnd(
            try self.bvb.bvEq(diff_mag, try BvBuilder.bvConst(acc_w, 0)),
            bv.aigNot(sticky),
        );
        const diff_sign = try self.bvb.aig.mkAnd(bv.aigNot(diff_zero), diff_sign_raw);

        const mag = try self.bvb.bvIte(same_sign, sum_mag, diff_mag);
        const fin_sign = try self.bvb.aig.mkIte(same_sign, big_sign, diff_sign);

        // LSB of `big_ext` has weight `big_exp - frac_bits - 3`.
        const lsb_exp = try self.bvb.bvSub(big_exp, try BvBuilder.bvConst(16, fi.frac_bits + 3));
        const finite_res = try self.normalizeAndRoundRne(fmt, fin_sign, mag, lsb_exp, sticky);

        // Special-case muxes (exact IEEE-754 RNE!).
        const any_nan = try self.bvb.aig.mkOr(nan_a, nan_b);
        const inf_cancel = try self.bvb.aig.mkAnd(
            try self.bvb.aig.mkAnd(inf_a, inf_b),
            try self.bvb.aig.mkXor(sa, sb),
        );
        const qnan = try fpCanonicalNaN(fmt);

        // Zero + Zero: `-0.0 + -0.0 = -0.0`, all other zero combinations = `+0.0`!
        const both_zero = try self.bvb.aig.mkAnd(zero_a, zero_b);
        const zz_neg = try self.bvb.aig.mkAnd(sa, sb);
        const zz_res = try self.fpIte(zz_neg, try fpNegZero(fmt), try fpPosZero(fmt));

        var res = finite_res;
        res = try self.fpIte(zero_b, a, res);
        res = try self.fpIte(zero_a, b, res);
        res = try self.fpIte(both_zero, zz_res, res);
        res = try self.fpIte(inf_b, b, res);
        res = try self.fpIte(inf_a, a, res);
        res = try self.fpIte(try self.bvb.aig.mkOr(any_nan, inf_cancel), qnan, res);
        return res;
    }

    pub fn fpSub(self: *FpBuilder, a: FpVal, b: FpVal) FpError!FpVal {
        return self.fpAdd(a, fpNeg(b));
    }

    /// Exact IEEE-754 RNE `a * b` (FP8 E4M3FN, BF16, F16, F32, plus exact algebraic/special F64!).
    pub fn fpMul(self: *FpBuilder, a_in: FpVal, b_in: FpVal) FpError!FpVal {
        return self.fpMulInternal(a_in, b_in, true);
    }

    /// Raw bit-blasted `fpMul` without commutative operand sorting (for raw SAT-inprocessing CNF benchmarks).
    pub fn fpMulBitBlastRaw(self: *FpBuilder, a_in: FpVal, b_in: FpVal) FpError!FpVal {
        return self.fpMulInternal(a_in, b_in, false);
    }

    fn fpMulInternal(self: *FpBuilder, a_in: FpVal, b_in: FpVal, canon_comm: bool) FpError!FpVal {
        if (a_in.fmt != b_in.fmt) return error.WidthMismatch;
        const fmt = a_in.fmt;
        const fi = fmt.info();

        // 1. Exact 0-ULP SoftFloat constant folding (all 5 formats incl. F64)!
        if (canon_comm) {
            if (a_in.isConst()) |ca| {
                if (b_in.isConst()) |cb| {
                    return fpConst(fmt, SoftFloat.mul(fmt, ca, cb));
                }
            }
        }

        // 2. Canonicalize commutative operand order (`a * b === b * a` in IEEE-754 RNE with canonical qNaN).
        const a = if (canon_comm and bvLexLess(b_in.bits, a_in.bits)) b_in else a_in;
        const b = if (canon_comm and bvLexLess(b_in.bits, a_in.bits)) a_in else b_in;

        // 3. Exact 0-ULP IEEE-754 algebraic identities (`x * 1.0`, `x * -1.0`, `x * ±0.0`, `x * NaN` — incl. F64!)!
        if (a.isConst() != null or b.isConst() != null) {
            const var_op = if (b.isConst() != null) a else b;
            const cst = if (b.isConst()) |cb| cb else a.isConst().?;
            const neg_one = fi.pos_one | (@as(u64, 1) << @intCast(fi.width - 1));
            if (SoftFloat.isNaN(fmt, cst)) return fpCanonicalNaN(fmt);
            if (cst == fi.pos_one) {
                return self.fpIte(try self.fpIsNaN(var_op), try fpCanonicalNaN(fmt), var_op);
            }
            if (cst == neg_one) {
                return self.fpIte(try self.fpIsNaN(var_op), try fpCanonicalNaN(fmt), fpNeg(var_op));
            }
            if (cst == fi.pos_zero or cst == fi.neg_zero) {
                const c_sign = if (cst == fi.neg_zero) bv.aig_true else bv.aig_false;
                const r_sign = try self.bvb.aig.mkXor(fpSign(var_op), c_sign);
                const sz = try self.fpIte(r_sign, try fpNegZero(fmt), try fpPosZero(fmt));
                const nan_or_inf = try self.bvb.aig.mkOr(try self.fpIsNaN(var_op), try self.fpIsInf(var_op));
                return self.fpIte(nan_or_inf, try fpCanonicalNaN(fmt), sz);
            }
        }

        const p = fi.sig_bits;
        const prod_w: u8 = 2 * p + 2;
        if (prod_w > 64) return error.FormatTooWideForExactArith;

        const nan_a = try self.fpIsNaN(a);
        const nan_b = try self.fpIsNaN(b);
        const inf_a = try self.fpIsInf(a);
        const inf_b = try self.fpIsInf(b);
        const zero_a = try self.fpIsZero(a);
        const zero_b = try self.fpIsZero(b);
        const res_sign = try self.bvb.aig.mkXor(fpSign(a), fpSign(b));

        const ua = try self.unpackFiniteNonZero(a);
        const ub = try self.unpackFiniteNonZero(b);

        const sa_ext = try BvBuilder.bvZeroExt(ua.sig, prod_w - p);
        const sb_ext = try BvBuilder.bvZeroExt(ub.sig, prod_w - p);
        const prod = try self.bvb.bvMul(sa_ext, sb_ext);

        const lsb_exp = try self.bvb.bvSub(
            try self.bvb.bvAdd(ua.exp, ub.exp),
            try BvBuilder.bvConst(16, 2 * fi.frac_bits),
        );
        const finite_res = try self.normalizeAndRoundRne(fmt, res_sign, prod, lsb_exp, bv.aig_false);

        const any_nan = try self.bvb.aig.mkOr(nan_a, nan_b);
        const inf_zero = try self.bvb.aig.mkOr(
            try self.bvb.aig.mkAnd(inf_a, zero_b),
            try self.bvb.aig.mkAnd(zero_a, inf_b),
        );
        const any_inf = try self.bvb.aig.mkOr(inf_a, inf_b);
        const any_zero = try self.bvb.aig.mkOr(zero_a, zero_b);

        const signed_zero = try self.fpIte(res_sign, try fpNegZero(fmt), try fpPosZero(fmt));
        const signed_inf = try pack(
            fmt,
            res_sign,
            try BvBuilder.bvConst(fi.exp_bits, fi.exp_all_ones),
            try BvBuilder.bvConst(fi.frac_bits, 0),
        );

        var res = finite_res;
        res = try self.fpIte(any_zero, signed_zero, res);
        res = try self.fpIte(any_inf, signed_inf, res);
        res = try self.fpIte(try self.bvb.aig.mkOr(any_nan, inf_zero), try fpCanonicalNaN(fmt), res);
        return res;
    }

    /// Exact single-rounding IEEE-754 RNE `fma(a, b, c) = a * b + c` (FP8 E4M3FN, BF16, F16, F32, plus exact identities on F64!).
    pub fn fpFma(self: *FpBuilder, a_in: FpVal, b_in: FpVal, c: FpVal) FpError!FpVal {
        if (a_in.fmt != b_in.fmt or a_in.fmt != c.fmt) return error.WidthMismatch;
        const fmt = a_in.fmt;
        const fi = fmt.info();

        if (a_in.isConst()) |ca| {
            if (b_in.isConst()) |cb| {
                if (c.isConst()) |cc| return fpConst(fmt, SoftFloat.fma(fmt, ca, cb, cc));
            }
        }
        const a = if (bvLexLess(b_in.bits, a_in.bits)) b_in else a_in;
        const b = if (bvLexLess(b_in.bits, a_in.bits)) a_in else b_in;

        if (c.isConst()) |cc| {
            if (cc == fi.neg_zero) return self.fpMul(a, b);
        }
        if (b.isConst()) |cb| {
            if (cb == fi.pos_one) return self.fpAdd(try self.fpMul(a, b), c);
        }
        if (a.isConst()) |ca| {
            if (ca == fi.pos_one) return self.fpAdd(try self.fpMul(a, b), c);
        }

        const p = fi.sig_bits;
        const acc_w: u8 = 2 * p + 4; // 1 overflow + 2p exact product + 3 guard/round/sticky bits
        if (acc_w > 64) return error.FormatTooWideForExactArith;

        const nan_a = try self.fpIsNaN(a);
        const nan_b = try self.fpIsNaN(b);
        const nan_c = try self.fpIsNaN(c);
        const inf_a = try self.fpIsInf(a);
        const inf_b = try self.fpIsInf(b);
        const inf_c = try self.fpIsInf(c);
        const zero_a = try self.fpIsZero(a);
        const zero_b = try self.fpIsZero(b);
        const zero_c = try self.fpIsZero(c);

        const prod_sign = try self.bvb.aig.mkXor(fpSign(a), fpSign(b));
        const sc = fpSign(c);

        const ua = try self.unpackFiniteNonZero(a);
        const ub = try self.unpackFiniteNonZero(b);
        const uc = try self.unpackFiniteNonZero(c);

        // Compute exact product and left-normalize BOTH `prod` and `c` so their leading 1 sits at bit `acc_w - 2`,
        // guaranteeing `big_ext > small_al` whenever `delta >= 1` (even for subnormal x subnormal!).
        const prod_raw = try self.bvb.bvMul(
            try BvBuilder.bvZeroExt(ua.sig, acc_w - p),
            try BvBuilder.bvZeroExt(ub.sig, acc_w - p),
        );
        const p_lz16 = try self.countLeadingZeros16(prod_raw);
        // Shift `prod_raw` left by `p_lz16 - 1` (since `prod_raw` has >= 2 leading zeros, placing MSB at `acc_w - 2`).
        const p_sh16 = try self.bvb.bvSub(p_lz16, try BvBuilder.bvConst(16, 1));
        const p_sh = if (acc_w <= 16) try BvBuilder.bvExtract(p_sh16, acc_w - 1, 0) else try BvBuilder.bvZeroExt(p_sh16, acc_w - 16);
        const prod_ext = try self.bvb.bvShl(prod_raw, p_sh);
        const prod_raw_lsb = try self.bvb.bvSub(try self.bvb.bvAdd(ua.exp, ub.exp), try BvBuilder.bvConst(16, 2 * fi.frac_bits));
        const prod_lsb_exp = try self.bvb.bvSub(prod_raw_lsb, p_sh16);

        const c_raw = try BvBuilder.bvZeroExt(uc.sig, acc_w - p);
        const c_lz16 = try self.countLeadingZeros16(c_raw);
        const c_sh16 = try self.bvb.bvSub(c_lz16, try BvBuilder.bvConst(16, 1));
        const c_sh = if (acc_w <= 16) try BvBuilder.bvExtract(c_sh16, acc_w - 1, 0) else try BvBuilder.bvZeroExt(c_sh16, acc_w - 16);
        const c_ext = try self.bvb.bvShl(c_raw, c_sh);
        const c_raw_lsb = try self.bvb.bvSub(uc.exp, try BvBuilder.bvConst(16, fi.frac_bits));
        const c_lsb_exp = try self.bvb.bvSub(c_raw_lsb, c_sh16);

        // Compare `prod_lsb_exp` vs `c_lsb_exp` to align smaller exponent right with sticky bit!
        const p_ge_c = try self.bvb.bvSge(prod_lsb_exp, c_lsb_exp);
        const big_lsb_exp = try self.bvb.bvIte(p_ge_c, prod_lsb_exp, c_lsb_exp);
        const small_lsb_exp = try self.bvb.bvIte(p_ge_c, c_lsb_exp, prod_lsb_exp);
        const big_ext = try self.bvb.bvIte(p_ge_c, prod_ext, c_ext);
        const small_ext = try self.bvb.bvIte(p_ge_c, c_ext, prod_ext);
        const big_sign = try self.bvb.aig.mkIte(p_ge_c, prod_sign, sc);
        const small_sign = try self.bvb.aig.mkIte(p_ge_c, sc, prod_sign);

        const delta = try self.bvb.bvSub(big_lsb_exp, small_lsb_exp);
        const shifted = try self.rightShiftSticky(small_ext, delta);
        const small_al = shifted.val;
        const sticky = shifted.sticky;

        const same_sign = try self.bvb.aig.mkEq(big_sign, small_sign);
        const sum_mag = try self.bvb.bvAdd(big_ext, small_al);

        const big_ge_small = try self.bvb.bvUge(big_ext, small_al);
        const raw_diff_bs = try self.bvb.bvSub(big_ext, small_al);
        var sticky_sub = try BvBuilder.bvConst(acc_w, 0);
        sticky_sub.bits[0] = sticky;
        const diff_bs = try self.bvb.bvSub(raw_diff_bs, sticky_sub);
        const diff_sb = try self.bvb.bvSub(small_al, big_ext);
        const diff_mag = try self.bvb.bvIte(big_ge_small, diff_bs, diff_sb);
        const diff_sign_raw = try self.bvb.aig.mkIte(big_ge_small, big_sign, small_sign);

        const diff_zero = try self.bvb.aig.mkAnd(
            try self.bvb.bvEq(diff_mag, try BvBuilder.bvConst(acc_w, 0)),
            bv.aigNot(sticky),
        );
        const diff_sign = try self.bvb.aig.mkAnd(bv.aigNot(diff_zero), diff_sign_raw);

        const mag = try self.bvb.bvIte(same_sign, sum_mag, diff_mag);
        const fin_sign = try self.bvb.aig.mkIte(same_sign, big_sign, diff_sign);

        const finite_fma = try self.normalizeAndRoundRne(fmt, fin_sign, mag, big_lsb_exp, sticky);

        // Special cases (IEEE-754-2008 FMA exact semantics).
        const any_nan = try self.bvb.aig.mkOr(nan_a, try self.bvb.aig.mkOr(nan_b, nan_c));
        const prod_nan_inf_zero = try self.bvb.aig.mkOr(
            try self.bvb.aig.mkAnd(inf_a, zero_b),
            try self.bvb.aig.mkAnd(zero_a, inf_b),
        );
        const prod_inf = try self.bvb.aig.mkAnd(try self.bvb.aig.mkOr(inf_a, inf_b), bv.aigNot(prod_nan_inf_zero));
        const prod_zero = try self.bvb.aig.mkAnd(try self.bvb.aig.mkOr(zero_a, zero_b), bv.aigNot(prod_nan_inf_zero));
        const inf_cancel = try self.bvb.aig.mkAnd(try self.bvb.aig.mkAnd(prod_inf, inf_c), try self.bvb.aig.mkXor(prod_sign, sc));

        const prod_only = try self.fpMul(a, b);
        const both_zero = try self.bvb.aig.mkAnd(prod_zero, zero_c);
        const zz_res = try self.fpIte(try self.bvb.aig.mkAnd(prod_sign, sc), try fpNegZero(fmt), try fpPosZero(fmt));
        const signed_prod_inf = try pack(
            fmt,
            prod_sign,
            try BvBuilder.bvConst(fi.exp_bits, fi.exp_all_ones),
            try BvBuilder.bvConst(fi.frac_bits, 0),
        );

        var res = finite_fma;
        res = try self.fpIte(zero_c, prod_only, res);
        res = try self.fpIte(prod_zero, c, res);
        res = try self.fpIte(both_zero, zz_res, res);
        res = try self.fpIte(inf_c, c, res);
        res = try self.fpIte(prod_inf, signed_prod_inf, res);
        res = try self.fpIte(try self.bvb.aig.mkOr(any_nan, try self.bvb.aig.mkOr(prod_nan_inf_zero, inf_cancel)), try fpCanonicalNaN(fmt), res);
        return res;
    }

    /// Exact IEEE-754 RNE format cast (e.g., `F16 <-> BF16 <-> FP8 E4M3FN <-> F32`).
    pub fn fpCast(self: *FpBuilder, x: FpVal, dst_fmt: FpFormat) FpError!FpVal {
        if (x.fmt == dst_fmt) return x;
        const src_fi = x.fmt.info();
        const dst_fi = dst_fmt.info();
        const raw_w: u8 = @max(src_fi.sig_bits, dst_fi.sig_bits) + 3;
        if (raw_w > 64) return error.FormatTooWideForExactArith;

        const is_nan = try self.fpIsNaN(x);
        const is_inf = try self.fpIsInf(x);
        const is_zero = try self.fpIsZero(x);
        const sx = fpSign(x);

        const ux = try self.unpackFiniteNonZero(x);
        const sig_ext = try BvBuilder.bvZeroExt(ux.sig, raw_w - src_fi.sig_bits);
        const lsb_exp = try self.bvb.bvSub(ux.exp, try BvBuilder.bvConst(16, src_fi.frac_bits));
        const fin_res = try self.normalizeAndRoundRne(dst_fmt, sx, sig_ext, lsb_exp, bv.aig_false);

        const signed_zero = try self.fpIte(sx, try fpNegZero(dst_fmt), try fpPosZero(dst_fmt));
        const inf_dst = if (dst_fi.has_inf)
            try pack(dst_fmt, sx, try BvBuilder.bvConst(dst_fi.exp_bits, dst_fi.exp_all_ones), try BvBuilder.bvConst(dst_fi.frac_bits, 0))
        else
            try fpCanonicalNaN(dst_fmt);

        var res = fin_res;
        res = try self.fpIte(is_zero, signed_zero, res);
        res = try self.fpIte(is_inf, inf_dst, res);
        res = try self.fpIte(is_nan, try fpCanonicalNaN(dst_fmt), res);
        return res;
    }
};

// ---------------------------------------------------------------------------
// Phase 7: Exact 128-Bit Software IEEE-754 RNE (`SoftFloat`) + Interval & Special-Value Abstract Domain
// ---------------------------------------------------------------------------

pub const FpClass = enum(u8) {
    neg_inf = 0,
    neg_norm = 1,
    neg_sub = 2,
    neg_zero = 3,
    pos_zero = 4,
    pos_sub = 5,
    pos_norm = 6,
    pos_inf = 7,
    qnan = 8,
    snan = 9,
};

/// Exact 0-ULP IEEE-754-2008 Round-to-Nearest-Even software evaluator across ALL 5 formats
/// (`fp8_e4m3fn`, `bf16`, `f16`, `f32`, `f64`), using `u128` 108-bit exact significands for `f64` `mul`/`fma`!
pub const SoftFloat = struct {
    pub fn maskOf(fmt: FpFormat) u64 {
        return bv.widthMask(fmt.info().width);
    }

    pub fn signBit(fmt: FpFormat, raw: u64) u1 {
        return @intCast((raw >> @intCast(fmt.info().width - 1)) & 1);
    }

    pub fn rawExp(fmt: FpFormat, raw: u64) u64 {
        const fi = fmt.info();
        return (raw >> @intCast(fi.frac_bits)) & fi.exp_all_ones;
    }

    pub fn rawFrac(fmt: FpFormat, raw: u64) u64 {
        const fi = fmt.info();
        return raw & fi.frac_all_ones;
    }

    pub fn packRaw(fmt: FpFormat, sign: u1, exp_v: u64, frac_v: u64) u64 {
        const fi = fmt.info();
        return (@as(u64, sign) << @intCast(fi.width - 1)) |
            ((exp_v & fi.exp_all_ones) << @intCast(fi.frac_bits)) |
            (frac_v & fi.frac_all_ones);
    }

    pub fn isNaN(fmt: FpFormat, raw: u64) bool {
        const fi = fmt.info();
        const e = rawExp(fmt, raw);
        const f = rawFrac(fmt, raw);
        if (!fi.has_inf) return e == fi.exp_all_ones and f == fi.frac_all_ones;
        return e == fi.exp_all_ones and f != 0;
    }

    pub fn isInf(fmt: FpFormat, raw: u64) bool {
        const fi = fmt.info();
        if (!fi.has_inf) return false;
        return rawExp(fmt, raw) == fi.exp_all_ones and rawFrac(fmt, raw) == 0;
    }

    pub fn isZero(fmt: FpFormat, raw: u64) bool {
        return rawExp(fmt, raw) == 0 and rawFrac(fmt, raw) == 0;
    }

    pub fn isSubnormal(fmt: FpFormat, raw: u64) bool {
        return rawExp(fmt, raw) == 0 and rawFrac(fmt, raw) != 0;
    }

    pub fn classify(fmt: FpFormat, raw: u64) FpClass {
        const s = signBit(fmt, raw);
        if (isNaN(fmt, raw)) {
            const fi = fmt.info();
            if (!fi.has_inf) return .qnan;
            const quiet_bit = (@as(u64, 1) << @intCast(fi.frac_bits - 1));
            return if ((rawFrac(fmt, raw) & quiet_bit) != 0) .qnan else .snan;
        }
        if (isInf(fmt, raw)) return if (s == 1) .neg_inf else .pos_inf;
        if (isZero(fmt, raw)) return if (s == 1) .neg_zero else .pos_zero;
        if (isSubnormal(fmt, raw)) return if (s == 1) .neg_sub else .pos_sub;
        return if (s == 1) .neg_norm else .pos_norm;
    }

    pub fn neg(fmt: FpFormat, raw: u64) u64 {
        const msb: u6 = @intCast(fmt.info().width - 1);
        return (raw ^ (@as(u64, 1) << msb)) & maskOf(fmt);
    }

    pub fn abs(fmt: FpFormat, raw: u64) u64 {
        const msb: u6 = @intCast(fmt.info().width - 1);
        return (raw & ~(@as(u64, 1) << msb)) & maskOf(fmt);
    }

    const Unpacked128 = struct {
        sign: u1,
        exp: i32, // unbiased exponent of MSB of normalized `sig`, or `1 - bias` for subnormal
        sig: u128, // exact significand (`[1, frac]` for normal, `[0, frac]` for subnormal)
    };

    fn unpackFinite(fmt: FpFormat, raw: u64) Unpacked128 {
        const fi = fmt.info();
        const s = signBit(fmt, raw);
        const e = rawExp(fmt, raw);
        const f = rawFrac(fmt, raw);
        if (e == 0) {
            return .{ .sign = s, .exp = 1 - fi.bias, .sig = f };
        }
        return .{
            .sign = s,
            .exp = @as(i32, @intCast(e)) - fi.bias,
            .sig = (@as(u128, 1) << @intCast(fi.frac_bits)) | f,
        };
    }

    fn roundPackRne(fmt: FpFormat, sign: u1, raw_sig: u128, raw_lsb_exp: i32, extra_sticky: bool) u64 {
        const fi = fmt.info();
        if (raw_sig == 0 and !extra_sticky) {
            return if (sign == 1) fi.neg_zero else fi.pos_zero;
        }
        const p: u8 = fi.sig_bits; // 4..53
        const clz: u8 = @intCast(@clz(raw_sig));
        const msb_pos: i32 = 127 - @as(i32, clz); // 0..127
        const lead_exp: i32 = raw_lsb_exp + msb_pos;
        const e_min: i32 = 1 - fi.bias;

        // Place target `p` bits + 3 GRS bits at bits `[0 .. p + 2]` (`target_msb = p + 2`).
        const target_msb: i32 = @as(i32, p) + 2;
        var aligned: u128 = 0;
        var sticky = extra_sticky;

        const sub_shift: i32 = if (lead_exp < e_min) (e_min - lead_exp) else 0;
        const net_right_shift: i32 = (msb_pos - target_msb) + sub_shift;

        if (net_right_shift <= 0) {
            const sh_l: u7 = @intCast(-net_right_shift);
            aligned = if (sh_l < 128) (raw_sig << sh_l) else 0;
        } else if (net_right_shift >= 128) {
            sticky = sticky or (raw_sig != 0);
            aligned = 0;
        } else {
            const sh_r: u7 = @intCast(net_right_shift);
            const dropped_mask: u128 = (@as(u128, 1) << sh_r) - 1;
            if ((raw_sig & dropped_mask) != 0) sticky = true;
            aligned = raw_sig >> sh_r;
        }

        // Now `aligned` has `p` target significand bits at `[3 .. p + 2]`, guard at bit 2, round at bit 1, sticky0 at bit 0!
        const lsb_bit: u1 = @intCast((aligned >> 3) & 1);
        const guard_bit: u1 = @intCast((aligned >> 2) & 1);
        const rem_sticky: bool = ((aligned & 0b11) != 0) or sticky;
        const round_up: bool = (guard_bit == 1) and (rem_sticky or lsb_bit == 1);

        var sig_p: u64 = @intCast(aligned >> 3);
        var biased_exp: i32 = if (lead_exp < e_min) 0 else (lead_exp - e_min + 1);

        if (round_up) {
            sig_p += 1;
            if (biased_exp == 0) {
                if ((sig_p >> @intCast(fi.frac_bits)) != 0) biased_exp = 1;
            } else if ((sig_p >> @intCast(p)) != 0) {
                sig_p >>= 1;
                biased_exp += 1;
            }
        }

        const frac_out: u64 = sig_p & fi.frac_all_ones;
        if (fi.has_inf) {
            if (biased_exp >= @as(i32, @intCast(fi.exp_all_ones))) {
                return if (sign == 1) fi.neg_inf else fi.pos_inf;
            }
        } else {
            if (biased_exp > @as(i32, @intCast(fi.exp_all_ones)) or
                (biased_exp == @as(i32, @intCast(fi.exp_all_ones)) and frac_out == fi.frac_all_ones))
            {
                return packRaw(fmt, sign, fi.exp_all_ones, fi.frac_all_ones);
            }
        }
        return packRaw(fmt, sign, @intCast(@max(0, biased_exp)), frac_out);
    }

    pub fn add(fmt: FpFormat, a: u64, b: u64) u64 {
        const fi = fmt.info();
        if (fmt == .f32) {
            if (isNaN(fmt, a) or isNaN(fmt, b)) return fi.canonical_qnan;
            const fa: f32 = @bitCast(@as(u32, @truncate(a)));
            const fb: f32 = @bitCast(@as(u32, @truncate(b)));
            const r = fa + fb;
            if (std.math.isNan(r)) return fi.canonical_qnan;
            return @as(u32, @bitCast(r));
        }
        if (fmt == .f64) {
            if (isNaN(fmt, a) or isNaN(fmt, b)) return fi.canonical_qnan;
            const fa: f64 = @bitCast(a);
            const fb: f64 = @bitCast(b);
            const r = fa + fb;
            if (std.math.isNan(r)) return fi.canonical_qnan;
            return @bitCast(r);
        }
        if (isNaN(fmt, a) or isNaN(fmt, b)) return fi.canonical_qnan;
        const ia = isInf(fmt, a);
        const ib = isInf(fmt, b);
        const sa = signBit(fmt, a);
        const sb = signBit(fmt, b);
        if (ia and ib) return if (sa != sb) fi.canonical_qnan else a;
        if (ia) return a;
        if (ib) return b;
        const za = isZero(fmt, a);
        const zb = isZero(fmt, b);
        if (za and zb) return if (sa == 1 and sb == 1) fi.neg_zero else fi.pos_zero;
        if (za) return b;
        if (zb) return a;

        const ua = unpackFinite(fmt, a);
        const ub = unpackFinite(fmt, b);
        const a_ge_b = ua.exp >= ub.exp;
        const big = if (a_ge_b) ua else ub;
        const small = if (a_ge_b) ub else ua;
        const delta: u32 = @intCast(big.exp - small.exp);

        const big_ext: u128 = big.sig << 3;
        const small_raw: u128 = small.sig << 3;
        var small_al: u128 = 0;
        var sticky = false;
        if (delta == 0) {
            small_al = small_raw;
        } else if (delta >= 120) {
            small_al = 0;
            sticky = small_raw != 0;
        } else {
            const sh: u7 = @intCast(delta);
            sticky = (small_raw & ((@as(u128, 1) << sh) - 1)) != 0;
            small_al = small_raw >> sh;
        }

        const lsb_exp = big.exp - @as(i32, fi.frac_bits) - 3;
        if (big.sign == small.sign) {
            return roundPackRne(fmt, big.sign, big_ext + small_al, lsb_exp, sticky);
        }
        if (big_ext > small_al or (big_ext == small_al and !sticky)) {
            const diff = big_ext - small_al - @intFromBool(sticky);
            if (diff == 0 and !sticky) return fi.pos_zero;
            return roundPackRne(fmt, big.sign, diff, lsb_exp, sticky);
        } else {
            return roundPackRne(fmt, small.sign, small_al - big_ext, lsb_exp, false);
        }
    }

    pub fn sub(fmt: FpFormat, a: u64, b: u64) u64 {
        return add(fmt, a, neg(fmt, b));
    }

    pub fn mul(fmt: FpFormat, a: u64, b: u64) u64 {
        const fi = fmt.info();
        if (fmt == .f32) {
            if (isNaN(fmt, a) or isNaN(fmt, b)) return fi.canonical_qnan;
            const fa: f32 = @bitCast(@as(u32, @truncate(a)));
            const fb: f32 = @bitCast(@as(u32, @truncate(b)));
            const r = fa * fb;
            if (std.math.isNan(r)) return fi.canonical_qnan;
            return @as(u32, @bitCast(r));
        }
        if (fmt == .f64) {
            if (isNaN(fmt, a) or isNaN(fmt, b)) return fi.canonical_qnan;
            const fa: f64 = @bitCast(a);
            const fb: f64 = @bitCast(b);
            const r = fa * fb;
            if (std.math.isNan(r)) return fi.canonical_qnan;
            return @bitCast(r);
        }
        if (isNaN(fmt, a) or isNaN(fmt, b)) return fi.canonical_qnan;
        const ia = isInf(fmt, a);
        const ib = isInf(fmt, b);
        const za = isZero(fmt, a);
        const zb = isZero(fmt, b);
        if ((ia and zb) or (za and ib)) return fi.canonical_qnan;
        const rsign: u1 = signBit(fmt, a) ^ signBit(fmt, b);
        if (ia or ib) return if (rsign == 1) fi.neg_inf else fi.pos_inf;
        if (za or zb) return if (rsign == 1) fi.neg_zero else fi.pos_zero;

        const ua = unpackFinite(fmt, a);
        const ub = unpackFinite(fmt, b);
        const prod: u128 = ua.sig * ub.sig;
        const lsb_exp: i32 = ua.exp + ub.exp - 2 * @as(i32, fi.frac_bits);
        return roundPackRne(fmt, rsign, prod, lsb_exp, false);
    }

    pub fn fma(fmt: FpFormat, a: u64, b: u64, c: u64) u64 {
        const fi = fmt.info();
        if (fmt == .f32) {
            if (isNaN(fmt, a) or isNaN(fmt, b) or isNaN(fmt, c)) return fi.canonical_qnan;
            const fa: f32 = @bitCast(@as(u32, @truncate(a)));
            const fb: f32 = @bitCast(@as(u32, @truncate(b)));
            const fc: f32 = @bitCast(@as(u32, @truncate(c)));
            const r = @mulAdd(f32, fa, fb, fc);
            if (std.math.isNan(r)) return fi.canonical_qnan;
            return @as(u32, @bitCast(r));
        }
        if (fmt == .f64) {
            if (isNaN(fmt, a) or isNaN(fmt, b) or isNaN(fmt, c)) return fi.canonical_qnan;
            const fa: f64 = @bitCast(a);
            const fb: f64 = @bitCast(b);
            const fc: f64 = @bitCast(c);
            const r = @mulAdd(f64, fa, fb, fc);
            if (std.math.isNan(r)) return fi.canonical_qnan;
            return @bitCast(r);
        }
        if (isNaN(fmt, a) or isNaN(fmt, b) or isNaN(fmt, c)) return fi.canonical_qnan;
        const ia = isInf(fmt, a);
        const ib = isInf(fmt, b);
        const ic = isInf(fmt, c);
        const za = isZero(fmt, a);
        const zb = isZero(fmt, b);
        const zc = isZero(fmt, c);
        if ((ia and zb) or (za and ib)) return fi.canonical_qnan;
        const psign: u1 = signBit(fmt, a) ^ signBit(fmt, b);
        const cs: u1 = signBit(fmt, c);
        const pinf = ia or ib;
        if (pinf and ic) return if (psign != cs) fi.canonical_qnan else c;
        if (pinf) return if (psign == 1) fi.neg_inf else fi.pos_inf;
        if (ic) return c;
        const pzero = za or zb;
        if (pzero and zc) return if (psign == 1 and cs == 1) fi.neg_zero else fi.pos_zero;
        if (pzero) return c;
        if (zc) return mul(fmt, a, b);

        const ua = unpackFinite(fmt, a);
        const ub = unpackFinite(fmt, b);
        const uc = unpackFinite(fmt, c);
        const prod_raw: u128 = ua.sig * ub.sig;
        const p_clz: u7 = @intCast(@clz(prod_raw));
        const p_sh: u7 = p_clz - 1;
        const prod_ext: u128 = prod_raw << p_sh;
        const prod_lsb: i32 = (ua.exp + ub.exp - 2 * @as(i32, fi.frac_bits)) - @as(i32, p_sh);

        const c_clz: u7 = @intCast(@clz(uc.sig));
        const c_sh: u7 = c_clz - 1;
        const c_ext: u128 = uc.sig << c_sh;
        const c_lsb: i32 = (uc.exp - @as(i32, fi.frac_bits)) - @as(i32, c_sh);

        const p_ge_c = prod_lsb >= c_lsb;
        const big_ext = if (p_ge_c) prod_ext else c_ext;
        const small_ext = if (p_ge_c) c_ext else prod_ext;
        const big_lsb = if (p_ge_c) prod_lsb else c_lsb;
        const small_lsb = if (p_ge_c) c_lsb else prod_lsb;
        const big_sign = if (p_ge_c) psign else cs;
        const small_sign = if (p_ge_c) cs else psign;

        const delta: u32 = @intCast(big_lsb - small_lsb);
        var small_al: u128 = 0;
        var sticky = false;
        if (delta == 0) {
            small_al = small_ext;
        } else if (delta >= 128) {
            small_al = 0;
            sticky = small_ext != 0;
        } else {
            const sh: u7 = @intCast(delta);
            sticky = (small_ext & ((@as(u128, 1) << sh) - 1)) != 0;
            small_al = small_ext >> sh;
        }

        if (big_sign == small_sign) {
            return roundPackRne(fmt, big_sign, big_ext + small_al, big_lsb, sticky);
        }
        if (big_ext > small_al or (big_ext == small_al and !sticky)) {
            const diff = big_ext - small_al - @intFromBool(sticky);
            if (diff == 0 and !sticky) return fi.pos_zero;
            return roundPackRne(fmt, big_sign, diff, big_lsb, sticky);
        } else {
            return roundPackRne(fmt, small_sign, small_al - big_ext, big_lsb, false);
        }
    }

    pub fn lt(fmt: FpFormat, a: u64, b: u64) bool {
        if (isNaN(fmt, a) or isNaN(fmt, b)) return false;
        if (isZero(fmt, a) and isZero(fmt, b)) return false;
        const sa = signBit(fmt, a);
        const sb = signBit(fmt, b);
        if (sa != sb) return sa == 1;
        const mag_mask = (@as(u64, 1) << @intCast(fmt.info().width - 1)) - 1;
        const ma = a & mag_mask;
        const mb = b & mag_mask;
        return if (sa == 0) ma < mb else mb < ma;
    }

    pub fn le(fmt: FpFormat, a: u64, b: u64) bool {
        if (isNaN(fmt, a) or isNaN(fmt, b)) return false;
        if (isZero(fmt, a) and isZero(fmt, b)) return true;
        return a == b or lt(fmt, a, b);
    }

    pub fn ieeeEq(fmt: FpFormat, a: u64, b: u64) bool {
        if (isNaN(fmt, a) or isNaN(fmt, b)) return false;
        if (isZero(fmt, a) and isZero(fmt, b)) return true;
        return (a & maskOf(fmt)) == (b & maskOf(fmt));
    }

    pub fn min(fmt: FpFormat, a: u64, b: u64) u64 {
        const fi = fmt.info();
        if (isNaN(fmt, a) or isNaN(fmt, b)) return fi.canonical_qnan;
        if (isZero(fmt, a) and isZero(fmt, b)) {
            return if (signBit(fmt, a) == 1 or signBit(fmt, b) == 1) fi.neg_zero else fi.pos_zero;
        }
        return if (lt(fmt, a, b)) a else b;
    }

    pub fn max(fmt: FpFormat, a: u64, b: u64) u64 {
        const fi = fmt.info();
        if (isNaN(fmt, a) or isNaN(fmt, b)) return fi.canonical_qnan;
        if (isZero(fmt, a) and isZero(fmt, b)) {
            return if (signBit(fmt, a) == 0 or signBit(fmt, b) == 0) fi.pos_zero else fi.neg_zero;
        }
        return if (lt(fmt, b, a)) a else b;
    }

    pub fn toF64(fmt: FpFormat, raw: u64) f64 {
        if (fmt == .f64) return @bitCast(raw);
        if (fmt == .f32) return @floatCast(@as(f32, @bitCast(@as(u32, @truncate(raw)))));
        const s = signBit(fmt, raw);
        if (isNaN(fmt, raw)) return std.math.nan(f64);
        if (isInf(fmt, raw)) return if (s == 1) -std.math.inf(f64) else std.math.inf(f64);
        if (isZero(fmt, raw)) return if (s == 1) -0.0 else 0.0;
        const u = unpackFinite(fmt, raw);
        const fi = fmt.info();
        const scaled = std.math.ldexp(@as(f64, @floatFromInt(@as(u64, @intCast(u.sig)))), u.exp - @as(i32, fi.frac_bits));
        return if (s == 1) -scaled else scaled;
    }

    pub fn fromF64Rne(fmt: FpFormat, val: f64) u64 {
        const fi = fmt.info();
        if (std.math.isNan(val)) return fi.canonical_qnan;
        if (fmt == .f64) return @bitCast(val);
        if (fmt == .f32) {
            const f: f32 = @floatCast(val);
            return @as(u32, @bitCast(f));
        }
        const bits64: u64 = @bitCast(val);
        const s = signBit(.f64, bits64);
        if (std.math.isInf(val)) {
            if (fi.has_inf) return if (s == 1) fi.neg_inf else fi.pos_inf;
            return packRaw(fmt, s, fi.exp_all_ones, fi.frac_all_ones);
        }
        if (val == 0.0) return if (s == 1) fi.neg_zero else fi.pos_zero;
        const u = unpackFinite(.f64, bits64);
        return roundPackRne(fmt, s, u.sig, u.exp - 52, false);
    }

    /// Returns 16 curated IEEE-754 boundary bit-patterns (`±0`, `±1`, `±2`, `±0.5`, `±subnormal`, `±max`, `±Inf`, `qNaN`, `alt_NaN`)!
    pub fn boundarySamples(fmt: FpFormat) [16]u64 {
        const fi = fmt.info();
        const sign_bit = @as(u64, 1) << @intCast(fi.width - 1);
        const neg_one = fi.pos_one | sign_bit;
        const min_sub: u64 = 1;
        const neg_min_sub: u64 = 1 | sign_bit;
        const max_sub: u64 = fi.frac_all_ones;
        const min_norm: u64 = @as(u64, 1) << @intCast(fi.frac_bits);
        const max_norm: u64 = if (fi.has_inf)
            ((fi.exp_all_ones - 1) << @intCast(fi.frac_bits)) | fi.frac_all_ones
        else
            (fi.exp_all_ones << @intCast(fi.frac_bits)) | (fi.frac_all_ones - 1);
        const neg_max_norm = max_norm | sign_bit;
        const alt_qnan: u64 = (fi.exp_all_ones << @intCast(fi.frac_bits)) | fi.frac_all_ones;
        const snan_or_neg_nan: u64 = if (fi.has_inf and fi.frac_bits >= 2)
            (fi.exp_all_ones << @intCast(fi.frac_bits)) | 1
        else
            alt_qnan | sign_bit;
        const two = fromF64Rne(fmt, 2.0);
        const half = fromF64Rne(fmt, 0.5);
        return .{
            fi.pos_zero,
            fi.neg_zero,
            fi.pos_one,
            neg_one,
            two,
            half,
            min_sub,
            neg_min_sub,
            max_sub,
            min_norm,
            max_norm,
            neg_max_norm,
            fi.pos_inf,
            fi.neg_inf,
            fi.canonical_qnan,
            if (alt_qnan != fi.canonical_qnan) alt_qnan else snan_or_neg_nan,
        };
    }
};

/// Sound IEEE-754 Interval + Special-Value Abstract Domain (`FpAbsVal`) for microsecond-scale
/// word-level `QF_FP` range, NaN-freedom, overflow-freedom, and sign verification (`Elen` `f64` & `Axiom` `f32`/`bf16`).
pub const FpAbsVal = struct {
    fmt: FpFormat,
    /// Finite real interval `[lo, hi]` (`lo > hi` means no finite non-zero/zero real values).
    lo: f64 = 1.0,
    hi: f64 = -1.0,
    may_neg_zero: bool = false,
    may_pos_zero: bool = false,
    may_neg_inf: bool = false,
    may_pos_inf: bool = false,
    may_nan: bool = false,

    pub fn top(fmt: FpFormat) FpAbsVal {
        const fi = fmt.info();
        const max_norm: u64 = if (fi.has_inf)
            ((fi.exp_all_ones - 1) << @intCast(fi.frac_bits)) | fi.frac_all_ones
        else
            (fi.exp_all_ones << @intCast(fi.frac_bits)) | (fi.frac_all_ones - 1);
        const mf = SoftFloat.toF64(fmt, max_norm);
        return .{
            .fmt = fmt,
            .lo = -mf,
            .hi = mf,
            .may_neg_zero = true,
            .may_pos_zero = true,
            .may_neg_inf = fi.has_inf,
            .may_pos_inf = fi.has_inf,
            .may_nan = true,
        };
    }

    pub fn fromConst(fmt: FpFormat, raw: u64) FpAbsVal {
        const cls = SoftFloat.classify(fmt, raw);
        return switch (cls) {
            .qnan, .snan => .{ .fmt = fmt, .may_nan = true },
            .neg_inf => .{ .fmt = fmt, .may_neg_inf = true },
            .pos_inf => .{ .fmt = fmt, .may_pos_inf = true },
            .neg_zero => .{ .fmt = fmt, .lo = 0.0, .hi = 0.0, .may_neg_zero = true },
            .pos_zero => .{ .fmt = fmt, .lo = 0.0, .hi = 0.0, .may_pos_zero = true },
            .neg_norm, .neg_sub, .pos_norm, .pos_sub => blk: {
                const v = SoftFloat.toF64(fmt, raw);
                break :blk .{ .fmt = fmt, .lo = v, .hi = v };
            },
        };
    }

    /// Finite closed range `[lo_f, hi_f]` (with `may_nan = false`, `may_inf = false`).
    pub fn finiteRange(fmt: FpFormat, lo_f: f64, hi_f: f64) FpAbsVal {
        return .{
            .fmt = fmt,
            .lo = lo_f,
            .hi = hi_f,
            .may_neg_zero = lo_f <= 0.0 and hi_f >= 0.0,
            .may_pos_zero = lo_f <= 0.0 and hi_f >= 0.0,
        };
    }

    pub fn hasFinite(self: FpAbsVal) bool {
        return self.lo <= self.hi;
    }

    pub fn canProveNotNaN(self: FpAbsVal) bool {
        return !self.may_nan;
    }

    pub fn canProveFinite(self: FpAbsVal) bool {
        return !self.may_nan and !self.may_neg_inf and !self.may_pos_inf;
    }

    pub fn canProveBounds(self: FpAbsVal, lo_b: f64, hi_b: f64) bool {
        if (!self.canProveFinite()) return false;
        if (!self.hasFinite()) return true;
        return self.lo >= lo_b and self.hi <= hi_b;
    }

    fn formatMaxFinite(fmt: FpFormat) f64 {
        const fi = fmt.info();
        const max_norm: u64 = if (fi.has_inf)
            ((fi.exp_all_ones - 1) << @intCast(fi.frac_bits)) | fi.frac_all_ones
        else
            (fi.exp_all_ones << @intCast(fi.frac_bits)) | (fi.frac_all_ones - 1);
        return SoftFloat.toF64(fmt, max_norm);
    }

    /// Conservative outward 1-ULP rounding in target `fmt` so RNE result is guaranteed inside `[out_lo, out_hi]`!
    fn widenRneBounds(fmt: FpFormat, raw_lo: f64, raw_hi: f64) FpAbsVal {
        const fi = fmt.info();
        const mf = formatMaxFinite(fmt);
        var out: FpAbsVal = .{ .fmt = fmt };
        if (std.math.isNan(raw_lo) or std.math.isNan(raw_hi)) {
            out.may_nan = true;
            return out;
        }
        // Step 1 ULP outward in `f64`, then round to `fmt` and step 1 `fmt`-ULP outward if needed.
        const lo_step = std.math.nextAfter(f64, raw_lo, -std.math.inf(f64));
        const hi_step = std.math.nextAfter(f64, raw_hi, std.math.inf(f64));

        if (lo_step < -mf) {
            if (fi.has_inf) out.may_neg_inf = true else out.may_nan = true;
        }
        if (hi_step > mf) {
            if (fi.has_inf) out.may_pos_inf = true else out.may_nan = true;
        }
        const clamped_lo = @max(-mf, lo_step);
        const clamped_hi = @min(mf, hi_step);
        if (clamped_lo <= clamped_hi) {
            var fmt_lo = SoftFloat.toF64(fmt, SoftFloat.fromF64Rne(fmt, clamped_lo));
            if (fmt_lo > clamped_lo) {
                const bits = SoftFloat.fromF64Rne(fmt, clamped_lo);
                if (!SoftFloat.isZero(fmt, bits)) {
                    const prev_b = if (SoftFloat.signBit(fmt, bits) == 0) bits - 1 else bits + 1;
                    const pv = SoftFloat.toF64(fmt, prev_b);
                    if (!std.math.isNan(pv) and !std.math.isInf(pv)) fmt_lo = pv;
                } else {
                    fmt_lo = -SoftFloat.toF64(fmt, 1);
                }
            }
            var fmt_hi = SoftFloat.toF64(fmt, SoftFloat.fromF64Rne(fmt, clamped_hi));
            if (fmt_hi < clamped_hi) {
                const bits = SoftFloat.fromF64Rne(fmt, clamped_hi);
                if (!SoftFloat.isZero(fmt, bits)) {
                    const next_b = if (SoftFloat.signBit(fmt, bits) == 0) bits + 1 else bits - 1;
                    const nv = SoftFloat.toF64(fmt, next_b);
                    if (!std.math.isNan(nv) and !std.math.isInf(nv)) fmt_hi = nv;
                } else {
                    fmt_hi = SoftFloat.toF64(fmt, 1);
                }
            }
            out.lo = fmt_lo;
            out.hi = fmt_hi;
            if (out.lo <= 0.0 and out.hi >= 0.0) {
                out.may_pos_zero = true;
                out.may_neg_zero = true;
            }
        }
        return out;
    }

    pub fn neg(self: FpAbsVal) FpAbsVal {
        return .{
            .fmt = self.fmt,
            .lo = if (self.hasFinite()) -self.hi else 1.0,
            .hi = if (self.hasFinite()) -self.lo else -1.0,
            .may_neg_zero = self.may_pos_zero,
            .may_pos_zero = self.may_neg_zero,
            .may_neg_inf = self.may_pos_inf,
            .may_pos_inf = self.may_neg_inf,
            .may_nan = self.may_nan,
        };
    }

    pub fn abs(self: FpAbsVal) FpAbsVal {
        var lo_out: f64 = 1.0;
        var hi_out: f64 = -1.0;
        if (self.hasFinite()) {
            hi_out = @max(@abs(self.lo), @abs(self.hi));
            lo_out = if (self.lo <= 0.0 and self.hi >= 0.0) 0.0 else @min(@abs(self.lo), @abs(self.hi));
        }
        return .{
            .fmt = self.fmt,
            .lo = lo_out,
            .hi = hi_out,
            .may_neg_zero = false,
            .may_pos_zero = self.may_pos_zero or self.may_neg_zero,
            .may_neg_inf = false,
            .may_pos_inf = self.may_pos_inf or self.may_neg_inf,
            .may_nan = self.may_nan,
        };
    }

    pub fn add(a: FpAbsVal, b: FpAbsVal) FpAbsVal {
        std.debug.assert(a.fmt == b.fmt);
        var out: FpAbsVal = .{ .fmt = a.fmt };
        out.may_nan = a.may_nan or b.may_nan or (a.may_pos_inf and b.may_neg_inf) or (a.may_neg_inf and b.may_pos_inf);
        out.may_pos_inf = a.may_pos_inf or b.may_pos_inf;
        out.may_neg_inf = a.may_neg_inf or b.may_neg_inf;
        if (a.hasFinite() and b.hasFinite()) {
            const fin = widenRneBounds(a.fmt, a.lo + b.lo, a.hi + b.hi);
            out.lo = fin.lo;
            out.hi = fin.hi;
            out.may_pos_zero = fin.may_pos_zero or (a.may_pos_zero and b.may_pos_zero) or (a.may_pos_zero and b.may_neg_zero) or (a.may_neg_zero and b.may_pos_zero);
            out.may_neg_zero = (a.may_neg_zero and b.may_neg_zero) or (a.may_neg_zero and b.lo <= 0.0 and b.hi >= 0.0 and b.may_neg_zero);
            out.may_pos_inf = out.may_pos_inf or fin.may_pos_inf;
            out.may_neg_inf = out.may_neg_inf or fin.may_neg_inf;
            out.may_nan = out.may_nan or fin.may_nan;
        }
        return out;
    }

    pub fn sub(a: FpAbsVal, b: FpAbsVal) FpAbsVal {
        return add(a, b.neg());
    }

    pub fn mul(a: FpAbsVal, b: FpAbsVal) FpAbsVal {
        std.debug.assert(a.fmt == b.fmt);
        const a_zero = a.may_pos_zero or a.may_neg_zero or (a.hasFinite() and a.lo <= 0.0 and a.hi >= 0.0);
        const b_zero = b.may_pos_zero or b.may_neg_zero or (b.hasFinite() and b.lo <= 0.0 and b.hi >= 0.0);
        const a_inf = a.may_pos_inf or a.may_neg_inf;
        const b_inf = b.may_pos_inf or b.may_neg_inf;

        var out: FpAbsVal = .{ .fmt = a.fmt };
        out.may_nan = a.may_nan or b.may_nan or (a_inf and b_zero) or (b_inf and a_zero);
        if (a_inf or b_inf) {
            out.may_pos_inf = true;
            out.may_neg_inf = true;
        }
        if (a.hasFinite() and b.hasFinite()) {
            const p1 = a.lo * b.lo;
            const p2 = a.lo * b.hi;
            const p3 = a.hi * b.lo;
            const p4 = a.hi * b.hi;
            const plo = @min(@min(p1, p2), @min(p3, p4));
            const phi = @max(@max(p1, p2), @max(p3, p4));
            const fin = widenRneBounds(a.fmt, plo, phi);
            out.lo = fin.lo;
            out.hi = fin.hi;
            out.may_pos_zero = fin.may_pos_zero;
            out.may_neg_zero = fin.may_neg_zero;
            out.may_pos_inf = out.may_pos_inf or fin.may_pos_inf;
            out.may_neg_inf = out.may_neg_inf or fin.may_neg_inf;
            out.may_nan = out.may_nan or fin.may_nan;
        }
        return out;
    }

    pub fn fma(a: FpAbsVal, b: FpAbsVal, c: FpAbsVal) FpAbsVal {
        return add(mul(a, b), c);
    }

    pub fn min(a: FpAbsVal, b: FpAbsVal) FpAbsVal {
        std.debug.assert(a.fmt == b.fmt);
        return .{
            .fmt = a.fmt,
            .lo = if (a.hasFinite() and b.hasFinite()) @min(a.lo, b.lo) else if (a.hasFinite()) a.lo else b.lo,
            .hi = if (a.hasFinite() and b.hasFinite()) @min(a.hi, b.hi) else if (a.hasFinite()) a.hi else b.hi,
            .may_neg_zero = a.may_neg_zero or b.may_neg_zero,
            .may_pos_zero = a.may_pos_zero and b.may_pos_zero,
            .may_neg_inf = a.may_neg_inf or b.may_neg_inf,
            .may_pos_inf = a.may_pos_inf and b.may_pos_inf,
            .may_nan = a.may_nan or b.may_nan,
        };
    }

    pub fn max(a: FpAbsVal, b: FpAbsVal) FpAbsVal {
        std.debug.assert(a.fmt == b.fmt);
        return .{
            .fmt = a.fmt,
            .lo = if (a.hasFinite() and b.hasFinite()) @max(a.lo, b.lo) else if (a.hasFinite()) a.lo else b.lo,
            .hi = if (a.hasFinite() and b.hasFinite()) @max(a.hi, b.hi) else if (a.hasFinite()) a.hi else b.hi,
            .may_neg_zero = a.may_neg_zero and b.may_neg_zero,
            .may_pos_zero = a.may_pos_zero or b.may_pos_zero,
            .may_neg_inf = a.may_neg_inf and b.may_neg_inf,
            .may_pos_inf = a.may_pos_inf or b.may_pos_inf,
            .may_nan = a.may_nan or b.may_nan,
        };
    }
};

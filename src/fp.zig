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
};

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
    pub fn fpAdd(self: *FpBuilder, a: FpVal, b: FpVal) FpError!FpVal {
        if (a.fmt != b.fmt) return error.WidthMismatch;
        const fmt = a.fmt;
        const fi = fmt.info();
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

    /// Exact IEEE-754 RNE `a * b` (FP8 E4M3FN, BF16, F16, F32!).
    pub fn fpMul(self: *FpBuilder, a: FpVal, b: FpVal) FpError!FpVal {
        if (a.fmt != b.fmt) return error.WidthMismatch;
        const fmt = a.fmt;
        const fi = fmt.info();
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

    /// Exact single-rounding IEEE-754 RNE `fma(a, b, c) = a * b + c` (FP8 E4M3FN, BF16, F16, F32!).
    pub fn fpFma(self: *FpBuilder, a: FpVal, b: FpVal, c: FpVal) FpError!FpVal {
        if (a.fmt != b.fmt or a.fmt != c.fmt) return error.WidthMismatch;
        const fmt = a.fmt;
        const fi = fmt.info();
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

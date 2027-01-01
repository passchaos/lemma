const std = @import("std");
const bv = @import("bv.zig");

pub const AigLit = bv.AigLit;
pub const BvVal = bv.BvVal;
pub const BvBuilder = bv.BvBuilder;
pub const BvError = bv.BvError;

pub const FpError = BvError || error{
    FormatTooWideForExactArith,
};

/// IEEE-754-2008 / SMT-LIB2 `FloatingPoint` Rounding Modes.
pub const RoundingMode = enum(u8) {
    rne = 0, // roundNearestTiesToEven / RNE
    rna = 1, // roundNearestTiesToAway / RNA
    rtp = 2, // roundTowardPositive    / RTP
    rtn = 3, // roundTowardNegative    / RTN
    rtz = 4, // roundTowardZero        / RTZ

    pub fn fromSmtName(name: []const u8) ?RoundingMode {
        if (std.mem.eql(u8, name, "RNE") or std.mem.eql(u8, name, "roundNearestTiesToEven")) return .rne;
        if (std.mem.eql(u8, name, "RNA") or std.mem.eql(u8, name, "roundNearestTiesToAway")) return .rna;
        if (std.mem.eql(u8, name, "RTP") or std.mem.eql(u8, name, "roundTowardPositive")) return .rtp;
        if (std.mem.eql(u8, name, "RTN") or std.mem.eql(u8, name, "roundTowardNegative")) return .rtn;
        if (std.mem.eql(u8, name, "RTZ") or std.mem.eql(u8, name, "roundTowardZero")) return .rtz;
        return null;
    }

    pub fn smtName(self: RoundingMode) []const u8 {
        return switch (self) {
            .rne => "roundNearestTiesToEven",
            .rna => "roundNearestTiesToAway",
            .rtp => "roundTowardPositive",
            .rtn => "roundTowardNegative",
            .rtz => "roundTowardZero",
        };
    }
};

pub const RmVal = union(enum) {
    concrete: RoundingMode,
    symbolic: BvVal, // 3-bit BvVal in 0..4
};

/// Hardware overflow policy for low-precision TensorCore conversions (`FP8` / `FP4` / `BF16` / `F16`).
pub const OverflowPolicy = enum(u8) {
    /// Standard IEEE-754 / OCP non-saturating behavior (`Inf` if `has_inf`, `NaN` if `has_nan`, else `max_norm`).
    ieee_or_nan = 0,
    /// NVIDIA Hopper/Blackwell PTX `.satfinite`: clamps finite overflow and `±Inf` to `±max_finite`.
    satfinite = 1,
};

pub const FpFormat = enum {
    /// OCP MXFP4 / Blackwell NVFP4 E2M1: 1 sign, 2 exp (bias 1), 1 frac. All 16 encodings finite (`±0..±6.0`).
    fp4_e2m1,
    /// OCP FP8 E4M3FN: 1 sign, 4 exp (bias 7), 3 frac. No Inf; NaN is exp=15, frac=7 (0x7F/0xFF), max finite = 448.0.
    fp8_e4m3fn,
    /// OCP / IEEE FP8 E5M2: 1 sign, 5 exp (bias 15), 2 frac. Has Inf (0x7C/0xFC) and NaN (0x7E), max finite = 57344.0.
    fp8_e5m2,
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
        has_nan: bool = true,
        canonical_qnan: u64,
        pos_zero: u64,
        neg_zero: u64,
        pos_one: u64,
        pos_inf: u64,
        neg_inf: u64,
    };

    pub fn info(self: FpFormat) Info {
        return switch (self) {
            .fp4_e2m1 => .{
                .width = 4,
                .exp_bits = 2,
                .frac_bits = 1,
                .sig_bits = 2,
                .bias = 1,
                .exp_all_ones = 0x3,
                .frac_all_ones = 0x1,
                .has_inf = false,
                .has_nan = false,
                .canonical_qnan = 0x0, // OCP MX E2M1 maps NaN -> +0.0
                .pos_zero = 0x0,
                .neg_zero = 0x8,
                .pos_one = 0x2, // 0b0_01_0 = +1.0
                .pos_inf = 0x7, // +6.0 (max finite)
                .neg_inf = 0xF, // -6.0 (min finite)
            },
            .fp8_e4m3fn => .{
                .width = 8,
                .exp_bits = 4,
                .frac_bits = 3,
                .sig_bits = 4,
                .bias = 7,
                .exp_all_ones = 0xF,
                .frac_all_ones = 0x7,
                .has_inf = false,
                .has_nan = true,
                .canonical_qnan = 0x7F,
                .pos_zero = 0x00,
                .neg_zero = 0x80,
                .pos_one = 0x38,
                .pos_inf = 0x7F, // no Inf in E4M3FN
                .neg_inf = 0xFF,
            },
            .fp8_e5m2 => .{
                .width = 8,
                .exp_bits = 5,
                .frac_bits = 2,
                .sig_bits = 3,
                .bias = 15,
                .exp_all_ones = 0x1F,
                .frac_all_ones = 0x3,
                .has_inf = true,
                .has_nan = true,
                .canonical_qnan = 0x7E,
                .pos_zero = 0x00,
                .neg_zero = 0x80,
                .pos_one = 0x3C,
                .pos_inf = 0x7C,
                .neg_inf = 0xFC,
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
                .has_nan = true,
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
                .has_nan = true,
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
                .has_nan = true,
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
                .has_nan = true,
                .canonical_qnan = 0x7FF8_0000_0000_0000,
                .pos_zero = 0x0000_0000_0000_0000,
                .neg_zero = 0x8000_0000_0000_0000,
                .pos_one = 0x3FF0_0000_0000_0000,
                .pos_inf = 0x7FF0_0000_0000_0000,
                .neg_inf = 0xFFF0_0000_0000_0000,
            },
        };
    }

    /// Returns raw positive max-normal bit-pattern for `self` (`6.0` for `FP4 E2M1`, `448.0` for `FP8 E4M3FN`, etc.).
    pub fn maxFiniteBits(self: FpFormat) u64 {
        const fi = self.info();
        if (fi.has_inf) return ((fi.exp_all_ones - 1) << @intCast(fi.frac_bits)) | fi.frac_all_ones;
        if (fi.has_nan) return (fi.exp_all_ones << @intCast(fi.frac_bits)) | (fi.frac_all_ones - 1);
        return (fi.exp_all_ones << @intCast(fi.frac_bits)) | fi.frac_all_ones;
    }

    /// Maps SMT-LIB2 `(_ FloatingPoint eb sb)` indices (`FP4 E2M1`=(2,2), `FP8 E4M3FN`=(4,4),
    /// `FP8 E5M2`=(5,3), `Float16`=(5,11), `BF16`=(8,8), `Float32`=(8,24), `Float64`=(11,53)) to `FpFormat`.
    pub fn fromEbSb(eb: u32, sb: u32) ?FpFormat {
        if (eb == 2 and sb == 2) return .fp4_e2m1;
        if (eb == 4 and sb == 4) return .fp8_e4m3fn;
        if (eb == 5 and sb == 3) return .fp8_e5m2;
        if (eb == 5 and sb == 11) return .f16;
        if (eb == 8 and sb == 8) return .bf16;
        if (eb == 8 and sb == 24) return .f32;
        if (eb == 11 and sb == 53) return .f64;
        return null;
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

    pub fn fpFresh(self: *FpBuilder, fmt: FpFormat) BvError!FpVal {
        return .{ .fmt = fmt, .bits = try self.bvb.bvFresh(fmt.info().width) };
    }

    pub fn fpFromBits(fmt: FpFormat, raw_bv: BvVal) BvError!FpVal {
        if (raw_bv.width != fmt.info().width) return error.WidthMismatch;
        return .{ .fmt = fmt, .bits = raw_bv };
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
        if (!fi.has_nan) return bv.aig_false;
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

    /// SMT-LIB2 `fp.isPositive`: true iff `!fp.isNaN(x)` and `signBit(x) == 0` (includes `+0.0` and `+oo`).
    pub fn fpIsPositive(self: *FpBuilder, x: FpVal) BvError!AigLit {
        const nan = try self.fpIsNaN(x);
        return self.bvb.aig.mkAnd(bv.aigNot(nan), bv.aigNot(fpSign(x)));
    }

    /// SMT-LIB2 `fp.isNegative`: true iff `!fp.isNaN(x)` and `signBit(x) == 1` (includes `-0.0` and `-oo`).
    pub fn fpIsNegative(self: *FpBuilder, x: FpVal) BvError!AigLit {
        const nan = try self.fpIsNaN(x);
        return self.bvb.aig.mkAnd(bv.aigNot(nan), fpSign(x));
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

    /// Exact bit-level IEEE/OCP lattice ULP bound check `ulpDistance(a, b) <= max_ulps`
    /// across all 7 formats (`FP4 E2M1` .. `Float64`).
    pub fn fpUlpLe(self: *FpBuilder, a: FpVal, b: FpVal, max_ulps: u64) BvError!AigLit {
        if (a.fmt != b.fmt) return error.WidthMismatch;
        const fi = a.fmt.info();
        const w = fi.width;
        const nan_a = try self.fpIsNaN(a);
        const nan_b = try self.fpIsNaN(b);
        const both_nan = try self.bvb.aig.mkAnd(nan_a, nan_b);

        const inf_a = try self.fpIsInf(a);
        const inf_b = try self.fpIsInf(b);
        const sa = fpSign(a);
        const sb = fpSign(b);
        const same_sign = try self.bvb.aig.mkEq(sa, sb);
        const both_same_inf = try self.bvb.aig.mkAnd(try self.bvb.aig.mkAnd(inf_a, inf_b), same_sign);

        const any_special = try self.bvb.aig.mkOr(
            try self.bvb.aig.mkOr(nan_a, nan_b),
            try self.bvb.aig.mkOr(inf_a, inf_b),
        );
        const both_finite = bv.aigNot(any_special);

        const mag_a = try BvBuilder.bvZeroExt(try BvBuilder.bvExtract(a.bits, w - 2, 0), 1);
        const mag_b = try BvBuilder.bvZeroExt(try BvBuilder.bvExtract(b.bits, w - 2, 0), 1);
        const a_ge_b = try self.bvb.bvUge(mag_a, mag_b);
        const diff_ab = try self.bvb.bvSub(mag_a, mag_b);
        const diff_ba = try self.bvb.bvSub(mag_b, mag_a);
        const same_dist = try self.bvb.bvIte(a_ge_b, diff_ab, diff_ba);
        const opp_dist = try self.bvb.bvAdd(mag_a, mag_b);
        const dist = try self.bvb.bvIte(same_sign, same_dist, opp_dist);

        const max_cap: u64 = bv.widthMask(w);
        const dist_ok = if (max_ulps >= max_cap)
            bv.aig_true
        else
            try self.bvb.bvUle(dist, try BvBuilder.bvConst(w, max_ulps));

        const fin_ok = try self.bvb.aig.mkAnd(both_finite, dist_ok);
        return self.bvb.aig.mkOr(both_nan, try self.bvb.aig.mkOr(both_same_inf, fin_ok));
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

    /// IEEE-754-2008 / SMT-LIB2 `fp.min` (`minNum`): prefers non-NaN operand; `-0.0 < +0.0`.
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

    /// IEEE-754-2008 / SMT-LIB2 `fp.max` (`maxNum`): prefers non-NaN operand; `+0.0 > -0.0`.
    pub fn fpMaxNum(self: *FpBuilder, a: FpVal, b: FpVal) BvError!FpVal {
        if (a.fmt != b.fmt) return error.WidthMismatch;
        const na = try self.fpIsNaN(a);
        const nb = try self.fpIsNaN(b);
        const both_nan = try self.bvb.aig.mkAnd(na, nb);
        const base = try self.fpMax(a, b);
        const pick_b = try self.fpIte(na, b, base);
        const pick_a = try self.fpIte(nb, a, pick_b);
        return self.fpIte(both_nan, try fpCanonicalNaN(a.fmt), pick_a);
    }

    /// Naive `a < b ? a : b` (exhibits the classic signed-zero bug on `(-0.0, +0.0)`!).
    pub fn fpNaiveMin(self: *FpBuilder, a: FpVal, b: FpVal) BvError!FpVal {
        if (a.fmt != b.fmt) return error.WidthMismatch;
        return self.fpIte(try self.fpLt(a, b), a, b);
    }

    fn rmIsMode(self: *FpBuilder, rm: RmVal, target: RoundingMode) BvError!AigLit {
        return switch (rm) {
            .concrete => |c| if (c == target) bv.aig_true else bv.aig_false,
            .symbolic => |sv| self.bvb.bvEq(sv, try BvBuilder.bvConst(sv.width, @intFromEnum(target))),
        };
    }

    // --- Exact Bit-Level IEEE-754 Arithmetic (`RNE`/`RNA`/`RTP`/`RTN`/`RTZ`, `add`/`sub`/`mul`/`div`/`fma`/`sqrt`/`cast`) ---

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

    /// Unified exact IEEE-754 normalizer & rounder across ALL 5 rounding modes
    /// (`RNE`, `RNA`, `RTP`, `RTN`, `RTZ`, both concrete and symbolic `RoundingMode`!).
    /// Input exact magnitude is `raw_sig * 2^{raw_lsb_exp} + (extra_sticky ? tiny_eps : 0)`
    /// where `raw_sig.width >= fmt.sig_bits + 2`.
    fn normalizeAndRoundRm(
        self: *FpBuilder,
        rm: RmVal,
        fmt: FpFormat,
        res_sign: AigLit,
        raw_sig: BvVal,
        raw_lsb_exp: BvVal, // signed 16-bit binary weight of bit 0 of `raw_sig`
        extra_sticky: AigLit,
    ) BvError!FpVal {
        return self.normalizeAndRoundRmPolicy(rm, fmt, res_sign, raw_sig, raw_lsb_exp, extra_sticky, .ieee_or_nan);
    }

    fn normalizeAndRoundRmPolicy(
        self: *FpBuilder,
        rm: RmVal,
        fmt: FpFormat,
        res_sign: AigLit,
        raw_sig: BvVal,
        raw_lsb_exp: BvVal, // signed 16-bit binary weight of bit 0 of `raw_sig`
        extra_sticky: AigLit,
        policy: OverflowPolicy,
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

        const sub_delta = try self.bvb.bvSub(e_min16, lead_exp);
        const shift_amt = try self.bvb.bvIte(is_sub, sub_delta, try BvBuilder.bvConst(16, 0));
        const shifted = try self.rightShiftSticky(norm_sig, shift_amt);
        const aligned = shifted.val;
        const sticky_low = try self.bvb.aig.mkOr(shifted.sticky, extra_sticky);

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

        const inexact = try self.bvb.aig.mkOr(guard, tail_sticky);
        const ru_rne = try self.bvb.aig.mkAnd(guard, try self.bvb.aig.mkOr(tail_sticky, kept_sig.bits[0]));
        const ru_rna = guard;
        const ru_rtp = try self.bvb.aig.mkAnd(bv.aigNot(res_sign), inexact);
        const ru_rtn = try self.bvb.aig.mkAnd(res_sign, inexact);

        const round_up: AigLit = switch (rm) {
            .concrete => |cm| switch (cm) {
                .rne => ru_rne,
                .rna => ru_rna,
                .rtp => ru_rtp,
                .rtn => ru_rtn,
                .rtz => bv.aig_false,
            },
            .symbolic => blk: {
                var ru = bv.aig_false;
                ru = try self.bvb.aig.mkIte(try self.rmIsMode(rm, .rtn), ru_rtn, ru);
                ru = try self.bvb.aig.mkIte(try self.rmIsMode(rm, .rtp), ru_rtp, ru);
                ru = try self.bvb.aig.mkIte(try self.rmIsMode(rm, .rna), ru_rna, ru);
                ru = try self.bvb.aig.mkIte(try self.rmIsMode(rm, .rne), ru_rne, ru);
                break :blk ru;
            },
        };

        // 5. Increment `(p + 1)`-bit significand and handle carry into exponent.
        const kept_ext = try BvBuilder.bvZeroExt(kept_sig, 1);
        var inc_bv = try BvBuilder.bvConst(p + 1, 0);
        inc_bv.bits[0] = round_up;
        const rounded = try self.bvb.bvAdd(kept_ext, inc_bv);

        const carry_out = rounded.bits[p];
        const sub_to_norm = try self.bvb.aig.mkAnd(is_sub, rounded.bits[p - 1]);
        const bump_exp = try self.bvb.aig.mkOr(carry_out, sub_to_norm);

        var exp_inc = try BvBuilder.bvConst(16, 0);
        exp_inc.bits[0] = bump_exp;
        const final_exp16 = try self.bvb.bvAdd(base_exp16, exp_inc);
        const final_frac_raw = try BvBuilder.bvExtract(rounded, fi.frac_bits - 1, 0);
        const final_frac = try self.bvb.bvIte(carry_out, try BvBuilder.bvConst(fi.frac_bits, 0), final_frac_raw);

        // 6. Pack normal/subnormal, handle directed-rounding overflow & exact zero.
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
            const max_norm_res = try pack(
                fmt,
                res_sign,
                try BvBuilder.bvConst(fi.exp_bits, fi.exp_all_ones - 1),
                try BvBuilder.bvConst(fi.frac_bits, fi.frac_all_ones),
            );
            const clamp_max: AigLit = if (policy == .satfinite) bv.aig_true else switch (rm) {
                .concrete => |cm| switch (cm) {
                    .rne, .rna => bv.aig_false,
                    .rtz => bv.aig_true,
                    .rtp => res_sign,
                    .rtn => bv.aigNot(res_sign),
                },
                .symbolic => blk: {
                    var cmx = bv.aig_false;
                    cmx = try self.bvb.aig.mkIte(try self.rmIsMode(rm, .rtz), bv.aig_true, cmx);
                    cmx = try self.bvb.aig.mkIte(try self.rmIsMode(rm, .rtp), res_sign, cmx);
                    cmx = try self.bvb.aig.mkIte(try self.rmIsMode(rm, .rtn), bv.aigNot(res_sign), cmx);
                    break :blk cmx;
                },
            };
            const ovf_target = try self.fpIte(clamp_max, max_norm_res, inf_res);
            const with_ovf = try self.fpIte(ovf, ovf_target, normal_res);
            return self.fpIte(is_exact_zero, zero_res, with_ovf);
        } else if (fi.has_nan) {
            const gt_max = try self.bvb.bvSgt(final_exp16, try BvBuilder.bvConst(16, fi.exp_all_ones));
            const eq_max = try self.bvb.bvEq(final_exp16, try BvBuilder.bvConst(16, fi.exp_all_ones));
            const frac_max = try self.bvb.bvEq(final_frac, try BvBuilder.bvConst(fi.frac_bits, fi.frac_all_ones));
            const ovf = try self.bvb.aig.mkOr(gt_max, try self.bvb.aig.mkAnd(eq_max, frac_max));
            const ovf_res = if (policy == .satfinite)
                try pack(
                    fmt,
                    res_sign,
                    try BvBuilder.bvConst(fi.exp_bits, fi.exp_all_ones),
                    try BvBuilder.bvConst(fi.frac_bits, fi.frac_all_ones - 1),
                )
            else
                try pack(
                    fmt,
                    res_sign,
                    try BvBuilder.bvConst(fi.exp_bits, fi.exp_all_ones),
                    try BvBuilder.bvConst(fi.frac_bits, fi.frac_all_ones),
                );
            const with_ovf = try self.fpIte(ovf, ovf_res, normal_res);
            return self.fpIte(is_exact_zero, zero_res, with_ovf);
        } else {
            // `FP4 E2M1` (`!has_inf && !has_nan`): `exp_all_ones | frac_all_ones` (`±6.0`) IS a valid finite number;
            // only `final_exp16 > exp_all_ones` overflows, saturating to `±max_finite` (`±6.0`)!
            const ovf = try self.bvb.bvSgt(final_exp16, try BvBuilder.bvConst(16, fi.exp_all_ones));
            const sat_res = try pack(
                fmt,
                res_sign,
                try BvBuilder.bvConst(fi.exp_bits, fi.exp_all_ones),
                try BvBuilder.bvConst(fi.frac_bits, fi.frac_all_ones),
            );
            const with_ovf = try self.fpIte(ovf, sat_res, normal_res);
            return self.fpIte(is_exact_zero, zero_res, with_ovf);
        }
    }

    fn normalizeAndRoundRne(
        self: *FpBuilder,
        fmt: FpFormat,
        res_sign: AigLit,
        raw_sig: BvVal,
        raw_lsb_exp: BvVal,
        extra_sticky: AigLit,
    ) BvError!FpVal {
        return self.normalizeAndRoundRm(.{ .concrete = .rne }, fmt, res_sign, raw_sig, raw_lsb_exp, extra_sticky);
    }

    /// Exact IEEE-754 `a + b` under arbitrary `RoundingMode` (all 5 formats: FP8 E4M3FN, BF16, F16, F32, F64!).
    pub fn fpAddRm(self: *FpBuilder, rm: RmVal, a_in: FpVal, b_in: FpVal) FpError!FpVal {
        if (a_in.fmt != b_in.fmt) return error.WidthMismatch;
        const fmt = a_in.fmt;
        const fi = fmt.info();

        if (rm == .concrete) {
            if (a_in.isConst()) |ca| {
                if (b_in.isConst()) |cb| {
                    return fpConst(fmt, SoftFloat.addRm(rm.concrete, fmt, ca, cb));
                }
            }
        }

        const is_concrete_rne = (rm == .concrete and rm.concrete == .rne);
        const a = if (bvLexLess(b_in.bits, a_in.bits)) b_in else a_in;
        const b = if (bvLexLess(b_in.bits, a_in.bits)) a_in else b_in;

        if (is_concrete_rne and (a.isConst() != null or b.isConst() != null)) {
            const var_op = if (b.isConst() != null) a else b;
            const cst = if (b.isConst()) |cb| cb else a.isConst().?;
            if (SoftFloat.isNaN(fmt, cst)) return fpCanonicalNaN(fmt);
            if (cst == fi.neg_zero) {
                return self.fpIte(try self.fpIsNaN(var_op), try fpCanonicalNaN(fmt), var_op);
            }
            if (cst == fi.pos_zero) {
                const non_zero = try self.fpIte(try self.fpIsZero(var_op), try fpPosZero(fmt), var_op);
                return self.fpIte(try self.fpIsNaN(var_op), try fpCanonicalNaN(fmt), non_zero);
            }
        }

        const p = fi.sig_bits;
        const acc_w: u8 = p + 4;
        if (acc_w > 64) return error.FormatTooWideForExactArith;

        const nan_a = try self.fpIsNaN(a);
        const nan_b = try self.fpIsNaN(b);
        const inf_a = try self.fpIsInf(a);
        const inf_b = try self.fpIsInf(b);
        const zero_a = try self.fpIsZero(a);
        const zero_b = try self.fpIsZero(b);
        const sa = fpSign(a);
        const sb = fpSign(b);
        const is_rtn = try self.rmIsMode(rm, .rtn);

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

        const big_ext = try self.bvb.bvShl(try BvBuilder.bvZeroExt(big_sig, 4), try BvBuilder.bvConst(acc_w, 3));
        const small_ext = try self.bvb.bvShl(try BvBuilder.bvZeroExt(small_sig, 4), try BvBuilder.bvConst(acc_w, 3));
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

        // Exact cancellation (`diff_mag == 0 && !sticky`): `-0.0` under `RTN`, `+0.0` under all other modes!
        const diff_zero = try self.bvb.aig.mkAnd(
            try self.bvb.bvEq(diff_mag, try BvBuilder.bvConst(acc_w, 0)),
            bv.aigNot(sticky),
        );
        const diff_sign = try self.bvb.aig.mkIte(diff_zero, is_rtn, diff_sign_raw);

        const mag = try self.bvb.bvIte(same_sign, sum_mag, diff_mag);
        const fin_sign = try self.bvb.aig.mkIte(same_sign, big_sign, diff_sign);

        const lsb_exp = try self.bvb.bvSub(big_exp, try BvBuilder.bvConst(16, fi.frac_bits + 3));
        const finite_res = try self.normalizeAndRoundRm(rm, fmt, fin_sign, mag, lsb_exp, sticky);

        const any_nan = try self.bvb.aig.mkOr(nan_a, nan_b);
        const inf_cancel = try self.bvb.aig.mkAnd(
            try self.bvb.aig.mkAnd(inf_a, inf_b),
            try self.bvb.aig.mkXor(sa, sb),
        );
        const qnan = try fpCanonicalNaN(fmt);

        // Zero + Zero: under `RTN`, `-0.0` if either zero is negative; otherwise `-0.0` iff both are `-0.0`!
        const both_zero = try self.bvb.aig.mkAnd(zero_a, zero_b);
        const zz_neg = try self.bvb.aig.mkIte(is_rtn, try self.bvb.aig.mkOr(sa, sb), try self.bvb.aig.mkAnd(sa, sb));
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

    /// Exact IEEE-754 RNE `a + b` (all 5 formats: FP8 E4M3FN, BF16, F16, F32, F64!).
    pub fn fpAdd(self: *FpBuilder, a_in: FpVal, b_in: FpVal) FpError!FpVal {
        return self.fpAddRm(.{ .concrete = .rne }, a_in, b_in);
    }

    pub fn fpSubRm(self: *FpBuilder, rm: RmVal, a: FpVal, b: FpVal) FpError!FpVal {
        return self.fpAddRm(rm, a, fpNeg(b));
    }

    pub fn fpSub(self: *FpBuilder, a: FpVal, b: FpVal) FpError!FpVal {
        return self.fpAdd(a, fpNeg(b));
    }

    /// Exact IEEE-754 `a * b` across ALL 5 formats (including exact 53x53-bit `Float64`!) and ALL 5 rounding modes!
    pub fn fpMulRm(self: *FpBuilder, rm: RmVal, a_in: FpVal, b_in: FpVal) FpError!FpVal {
        return self.fpMulInternalRm(rm, a_in, b_in, true);
    }

    /// Exact IEEE-754 RNE `a * b` (FP8 E4M3FN, BF16, F16, F32, F64!).
    pub fn fpMul(self: *FpBuilder, a_in: FpVal, b_in: FpVal) FpError!FpVal {
        return self.fpMulInternalRm(.{ .concrete = .rne }, a_in, b_in, true);
    }

    /// Raw bit-blasted `fpMul` without commutative operand sorting (for raw SAT-inprocessing CNF benchmarks).
    pub fn fpMulBitBlastRaw(self: *FpBuilder, a_in: FpVal, b_in: FpVal) FpError!FpVal {
        return self.fpMulInternalRm(.{ .concrete = .rne }, a_in, b_in, false);
    }

    fn fpMulInternalRm(self: *FpBuilder, rm: RmVal, a_in: FpVal, b_in: FpVal, canon_comm: bool) FpError!FpVal {
        if (a_in.fmt != b_in.fmt) return error.WidthMismatch;
        const fmt = a_in.fmt;
        const fi = fmt.info();

        if (canon_comm and rm == .concrete) {
            if (a_in.isConst()) |ca| {
                if (b_in.isConst()) |cb| {
                    return fpConst(fmt, SoftFloat.mulRm(rm.concrete, fmt, ca, cb));
                }
            }
        }

        const a = if (canon_comm and bvLexLess(b_in.bits, a_in.bits)) b_in else a_in;
        const b = if (canon_comm and bvLexLess(b_in.bits, a_in.bits)) a_in else b_in;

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

        const nan_a = try self.fpIsNaN(a);
        const nan_b = try self.fpIsNaN(b);
        const inf_a = try self.fpIsInf(a);
        const inf_b = try self.fpIsInf(b);
        const zero_a = try self.fpIsZero(a);
        const zero_b = try self.fpIsZero(b);
        const res_sign = try self.bvb.aig.mkXor(fpSign(a), fpSign(b));

        const ua = try self.unpackFiniteNonZero(a);
        const ub = try self.unpackFiniteNonZero(b);

        const p = fi.sig_bits;
        const finite_res = if (2 * @as(u16, p) + 2 <= 64) blk: {
            const prod_w: u8 = 2 * p + 2;
            const sa_ext = try BvBuilder.bvZeroExt(ua.sig, prod_w - p);
            const sb_ext = try BvBuilder.bvZeroExt(ub.sig, prod_w - p);
            const prod = try self.bvb.bvMul(sa_ext, sb_ext);
            const lsb_exp = try self.bvb.bvSub(
                try self.bvb.bvAdd(ua.exp, ub.exp),
                try BvBuilder.bvConst(16, 2 * fi.frac_bits),
            );
            break :blk try self.normalizeAndRoundRm(rm, fmt, res_sign, prod, lsb_exp, bv.aig_false);
        } else blk: {
            // Exact 0-ULP 53x53-bit `Float64` split-limb product (`27 + 26` bits -> `58`-bit normalized top + exact sticky)!
            std.debug.assert(p == 53);
            const lz_a = try self.countLeadingZeros16(ua.sig);
            const lz_b = try self.countLeadingZeros16(ub.sig);
            const ua_norm = try self.bvb.bvShl(ua.sig, try BvBuilder.bvZeroExt(lz_a, 53 - 16));
            const ub_norm = try self.bvb.bvShl(ub.sig, try BvBuilder.bvZeroExt(lz_b, 53 - 16));

            const a_lo = try BvBuilder.bvExtract(ua_norm, 25, 0); // 26b
            const a_hi = try BvBuilder.bvExtract(ua_norm, 52, 26); // 27b
            const b_lo = try BvBuilder.bvExtract(ub_norm, 25, 0); // 26b
            const b_hi = try BvBuilder.bvExtract(ub_norm, 52, 26); // 27b

            const p00 = try self.bvb.bvMul(try BvBuilder.bvZeroExt(a_lo, 28), try BvBuilder.bvZeroExt(b_lo, 28)); // 54b
            const p01 = try self.bvb.bvMul(try BvBuilder.bvZeroExt(a_lo, 29), try BvBuilder.bvZeroExt(b_hi, 28)); // 55b
            const p10 = try self.bvb.bvMul(try BvBuilder.bvZeroExt(a_hi, 28), try BvBuilder.bvZeroExt(b_lo, 29)); // 55b
            const p11 = try self.bvb.bvMul(try BvBuilder.bvZeroExt(a_hi, 27), try BvBuilder.bvZeroExt(b_hi, 27)); // 54b

            const p00_lo26 = try BvBuilder.bvExtract(p00, 25, 0);
            const p00_hi28 = try BvBuilder.bvZeroExt(try BvBuilder.bvExtract(p00, 53, 26), 28); // 56b
            const mid56 = try self.bvb.bvAdd(
                try self.bvb.bvAdd(try BvBuilder.bvZeroExt(p01, 1), try BvBuilder.bvZeroExt(p10, 1)),
                p00_hi28,
            );
            const mid_lo22 = try BvBuilder.bvExtract(mid56, 21, 0);
            const mid_hi34 = try BvBuilder.bvZeroExt(try BvBuilder.bvExtract(mid56, 55, 22), 24); // 58b
            const p11_sh = try self.bvb.bvShl(try BvBuilder.bvZeroExt(p11, 4), try BvBuilder.bvConst(58, 4));
            const top58 = try self.bvb.bvAdd(p11_sh, mid_hi34);

            const low_sticky = try self.bvb.aig.mkOr(
                try self.bvb.bvNe(p00_lo26, try BvBuilder.bvConst(26, 0)),
                try self.bvb.bvNe(mid_lo22, try BvBuilder.bvConst(22, 0)),
            );
            const sum_exp = try self.bvb.bvSub(
                try self.bvb.bvAdd(ua.exp, ub.exp),
                try self.bvb.bvAdd(lz_a, lz_b),
            );
            const lsb_exp = try self.bvb.bvSub(sum_exp, try BvBuilder.bvConst(16, 56));
            break :blk try self.normalizeAndRoundRm(rm, fmt, res_sign, top58, lsb_exp, low_sticky);
        };

        const any_nan = try self.bvb.aig.mkOr(nan_a, nan_b);
        const inf_zero = try self.bvb.aig.mkOr(
            try self.bvb.aig.mkAnd(inf_a, zero_b),
            try self.bvb.aig.mkAnd(zero_a, inf_b),
        );
        const any_inf = try self.bvb.aig.mkOr(inf_a, inf_b);
        const any_zero = try self.bvb.aig.mkOr(zero_a, zero_b);

        const signed_zero = try self.fpIte(res_sign, try fpNegZero(fmt), try fpPosZero(fmt));
        const signed_inf = if (fi.has_inf)
            try pack(fmt, res_sign, try BvBuilder.bvConst(fi.exp_bits, fi.exp_all_ones), try BvBuilder.bvConst(fi.frac_bits, 0))
        else
            try fpCanonicalNaN(fmt);

        var res = finite_res;
        res = try self.fpIte(any_zero, signed_zero, res);
        res = try self.fpIte(any_inf, signed_inf, res);
        res = try self.fpIte(try self.bvb.aig.mkOr(any_nan, inf_zero), try fpCanonicalNaN(fmt), res);
        return res;
    }

    /// Exact IEEE-754 `a / b` across ALL 5 formats (including `Float64`!) and ALL 5 rounding modes!
    pub fn fpDivRm(self: *FpBuilder, rm: RmVal, a: FpVal, b: FpVal) FpError!FpVal {
        if (a.fmt != b.fmt) return error.WidthMismatch;
        const fmt = a.fmt;
        const fi = fmt.info();
        if (rm == .concrete) {
            if (a.isConst()) |ca| {
                if (b.isConst()) |cb| return fpConst(fmt, SoftFloat.divRm(rm.concrete, fmt, ca, cb));
            }
        }

        const nan_a = try self.fpIsNaN(a);
        const nan_b = try self.fpIsNaN(b);
        const inf_a = try self.fpIsInf(a);
        const inf_b = try self.fpIsInf(b);
        const zero_a = try self.fpIsZero(a);
        const zero_b = try self.fpIsZero(b);
        const res_sign = try self.bvb.aig.mkXor(fpSign(a), fpSign(b));

        const ua = try self.unpackFiniteNonZero(a);
        const ub = try self.unpackFiniteNonZero(b);
        const p = fi.sig_bits;

        const lz_a = try self.countLeadingZeros16(ua.sig);
        const lz_b = try self.countLeadingZeros16(ub.sig);
        const ua_norm = try self.bvb.bvShl(ua.sig, if (p <= 16) try BvBuilder.bvExtract(lz_a, p - 1, 0) else try BvBuilder.bvZeroExt(lz_a, p - 16));
        const ub_norm = try self.bvb.bvShl(ub.sig, if (p <= 16) try BvBuilder.bvExtract(lz_b, p - 1, 0) else try BvBuilder.bvZeroExt(lz_b, p - 16));

        // Restoring `(p + 3)`-bit quotient + exact remainder sticky (`rem_w = p + 2 <= 55 <= 64` for all formats!):
        const q_bits: u8 = p + 3;
        const rem_w: u8 = p + 2;
        var rem = try BvBuilder.bvZeroExt(ua_norm, 2);
        const den = try BvBuilder.bvZeroExt(ub_norm, 2);
        var quot: BvVal = try BvBuilder.bvConst(q_bits, 0);

        var step: usize = 0;
        while (step < q_bits) : (step += 1) {
            const bit_pos: u8 = q_bits - 1 - @as(u8, @intCast(step));
            const ge = try self.bvb.bvUge(rem, den);
            const diff = try self.bvb.bvSub(rem, den);
            const next_rem = try self.bvb.bvIte(ge, diff, rem);
            quot.bits[bit_pos] = ge;
            if (step + 1 < q_bits) {
                rem = try self.bvb.bvShl(next_rem, try BvBuilder.bvConst(rem_w, 1));
            } else {
                rem = next_rem;
            }
        }

        const sticky = try self.bvb.bvNe(rem, try BvBuilder.bvConst(rem_w, 0));
        const exp_diff = try self.bvb.bvSub(
            try self.bvb.bvSub(ua.exp, lz_a),
            try self.bvb.bvSub(ub.exp, lz_b),
        );
        const lsb_exp = try self.bvb.bvSub(exp_diff, try BvBuilder.bvConst(16, p + 2));
        const finite_res = try self.normalizeAndRoundRm(rm, fmt, res_sign, quot, lsb_exp, sticky);

        const any_nan = try self.bvb.aig.mkOr(nan_a, nan_b);
        const bad_div = try self.bvb.aig.mkOr(
            try self.bvb.aig.mkAnd(inf_a, inf_b),
            try self.bvb.aig.mkAnd(zero_a, zero_b),
        );
        const to_inf = try self.bvb.aig.mkOr(inf_a, zero_b);
        const to_zero = try self.bvb.aig.mkOr(zero_a, inf_b);

        const signed_zero = try self.fpIte(res_sign, try fpNegZero(fmt), try fpPosZero(fmt));
        const signed_inf = if (fi.has_inf)
            try pack(fmt, res_sign, try BvBuilder.bvConst(fi.exp_bits, fi.exp_all_ones), try BvBuilder.bvConst(fi.frac_bits, 0))
        else
            try fpCanonicalNaN(fmt);

        var res = finite_res;
        res = try self.fpIte(to_zero, signed_zero, res);
        res = try self.fpIte(to_inf, signed_inf, res);
        res = try self.fpIte(try self.bvb.aig.mkOr(any_nan, bad_div), try fpCanonicalNaN(fmt), res);
        return res;
    }

    pub fn fpDiv(self: *FpBuilder, a: FpVal, b: FpVal) FpError!FpVal {
        return self.fpDivRm(.{ .concrete = .rne }, a, b);
    }

    /// Exact IEEE-754 `sqrt(a)` across ALL 5 formats (including `Float64`!) and ALL 5 rounding modes!
    pub fn fpSqrtRm(self: *FpBuilder, rm: RmVal, a: FpVal) FpError!FpVal {
        const fmt = a.fmt;
        const fi = fmt.info();
        if (rm == .concrete) {
            if (a.isConst()) |ca| return fpConst(fmt, SoftFloat.sqrtRm(rm.concrete, fmt, ca));
        }

        const nan_a = try self.fpIsNaN(a);
        const inf_a = try self.fpIsInf(a);
        const zero_a = try self.fpIsZero(a);
        const sa = fpSign(a);
        const neg_non_zero = try self.bvb.aig.mkAnd(sa, bv.aigNot(zero_a));

        const ua = try self.unpackFiniteNonZero(a);
        const p = fi.sig_bits;
        const lz_a = try self.countLeadingZeros16(ua.sig);
        const ua_norm = try self.bvb.bvShl(ua.sig, if (p <= 16) try BvBuilder.bvExtract(lz_a, p - 1, 0) else try BvBuilder.bvZeroExt(lz_a, p - 16));
        const e_norm = try self.bvb.bvSub(ua.exp, lz_a);

        // Make unbiased exponent even (`e_even = e_norm - (e_norm & 1)`):
        const is_odd = e_norm.bits[0];
        var odd_sub = try BvBuilder.bvConst(16, 0);
        odd_sub.bits[0] = is_odd;
        const e_even = try self.bvb.bvSub(e_norm, odd_sub);
        const half_e = try self.bvb.bvAshr(e_even, try BvBuilder.bvConst(16, 1));

        const rad_ext = try BvBuilder.bvZeroExt(ua_norm, 1); // p + 1 bits
        const rad_p1 = try self.bvb.bvIte(is_odd, try self.bvb.bvShl(rad_ext, try BvBuilder.bvConst(p + 1, 1)), rad_ext);

        // Digit-by-digit restoring square root producing `n_steps = p + 3` bits (`<= 56` bits, `rem_w = p + 5 <= 58 <= 64`!):
        const n_steps: usize = @as(usize, p) + 3;
        const shift_s: usize = @as(usize, p) + 5;
        const rem_w: u8 = p + 5;
        var rem = try BvBuilder.bvConst(rem_w, 0);
        var q = try BvBuilder.bvConst(@intCast(n_steps), 0);

        var k: usize = n_steps;
        while (k > 0) {
            k -= 1;
            const b0_idx = 2 * k;
            const b1_idx = 2 * k + 1;
            const rb0 = if (b0_idx >= shift_s and b0_idx - shift_s <= p) rad_p1.bits[b0_idx - shift_s] else bv.aig_false;
            const rb1 = if (b1_idx >= shift_s and b1_idx - shift_s <= p) rad_p1.bits[b1_idx - shift_s] else bv.aig_false;

            var rem_sh = try self.bvb.bvShl(rem, try BvBuilder.bvConst(rem_w, 2));
            rem_sh.bits[0] = rb0;
            rem_sh.bits[1] = rb1;

            const q_ext = try BvBuilder.bvZeroExt(q, 2);
            var cand = try self.bvb.bvShl(q_ext, try BvBuilder.bvConst(rem_w, 2));
            cand.bits[0] = bv.aig_true;

            const ge = try self.bvb.bvUge(rem_sh, cand);
            const diff = try self.bvb.bvSub(rem_sh, cand);
            rem = try self.bvb.bvIte(ge, diff, rem_sh);

            var q_sh = try self.bvb.bvShl(q, try BvBuilder.bvConst(@intCast(n_steps), 1));
            q_sh.bits[0] = ge;
            q = q_sh;
        }

        const sticky = try self.bvb.bvNe(rem, try BvBuilder.bvConst(rem_w, 0));
        const lsb_exp = try self.bvb.bvSub(half_e, try BvBuilder.bvConst(16, p + 2));
        const finite_res = try self.normalizeAndRoundRm(rm, fmt, bv.aig_false, q, lsb_exp, sticky);

        const pos_inf_v = if (fi.has_inf)
            try fpConst(fmt, fi.pos_inf)
        else
            try fpCanonicalNaN(fmt);

        var res = finite_res;
        res = try self.fpIte(zero_a, a, res); // sqrt(-0.0) == -0.0, sqrt(+0.0) == +0.0!
        res = try self.fpIte(inf_a, pos_inf_v, res);
        res = try self.fpIte(try self.bvb.aig.mkOr(nan_a, neg_non_zero), try fpCanonicalNaN(fmt), res);
        return res;
    }

    pub fn fpSqrt(self: *FpBuilder, a: FpVal) FpError!FpVal {
        return self.fpSqrtRm(.{ .concrete = .rne }, a);
    }

    /// Exact single-rounding IEEE-754 `fma(a, b, c) = a * b + c` across ALL 5 rounding modes!
    pub fn fpFmaRm(self: *FpBuilder, rm: RmVal, a_in: FpVal, b_in: FpVal, c: FpVal) FpError!FpVal {
        if (a_in.fmt != b_in.fmt or a_in.fmt != c.fmt) return error.WidthMismatch;
        const fmt = a_in.fmt;
        const fi = fmt.info();

        if (rm == .concrete) {
            if (a_in.isConst()) |ca| {
                if (b_in.isConst()) |cb| {
                    if (c.isConst()) |cc| return fpConst(fmt, SoftFloat.fmaRm(rm.concrete, fmt, ca, cb, cc));
                }
            }
        }
        const a = if (bvLexLess(b_in.bits, a_in.bits)) b_in else a_in;
        const b = if (bvLexLess(b_in.bits, a_in.bits)) a_in else b_in;

        if (rm == .concrete and rm.concrete == .rne) {
            if (c.isConst()) |cc| {
                if (cc == fi.neg_zero) return self.fpMulRm(rm, a, b);
            }
            if (b.isConst()) |cb| {
                if (cb == fi.pos_one) return self.fpAddRm(rm, try self.fpMulRm(rm, a, b), c);
            }
            if (a.isConst()) |ca| {
                if (ca == fi.pos_one) return self.fpAddRm(rm, try self.fpMulRm(rm, a, b), c);
            }
        }

        const p = fi.sig_bits;
        if (2 * @as(u16, p) + 4 > 64) {
            // Exact 0-ULP single-rounded 128-bit 2-limb `(hi64, lo64)` `Float64` FMA circuit (`p == 53`)!
            return self.fpFma64TwoLimbRm(rm, a, b, c);
        }
        const acc_w: u8 = 2 * p + 4;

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
        const is_rtn = try self.rmIsMode(rm, .rtn);

        const ua = try self.unpackFiniteNonZero(a);
        const ub = try self.unpackFiniteNonZero(b);
        const uc = try self.unpackFiniteNonZero(c);

        const prod_raw = try self.bvb.bvMul(
            try BvBuilder.bvZeroExt(ua.sig, acc_w - p),
            try BvBuilder.bvZeroExt(ub.sig, acc_w - p),
        );
        const p_lz16 = try self.countLeadingZeros16(prod_raw);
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
        const diff_sign = try self.bvb.aig.mkIte(diff_zero, is_rtn, diff_sign_raw);

        const mag = try self.bvb.bvIte(same_sign, sum_mag, diff_mag);
        const fin_sign = try self.bvb.aig.mkIte(same_sign, big_sign, diff_sign);

        const finite_fma = try self.normalizeAndRoundRm(rm, fmt, fin_sign, mag, big_lsb_exp, sticky);

        const any_nan = try self.bvb.aig.mkOr(nan_a, try self.bvb.aig.mkOr(nan_b, nan_c));
        const prod_nan_inf_zero = try self.bvb.aig.mkOr(
            try self.bvb.aig.mkAnd(inf_a, zero_b),
            try self.bvb.aig.mkAnd(zero_a, inf_b),
        );
        const prod_inf = try self.bvb.aig.mkAnd(try self.bvb.aig.mkOr(inf_a, inf_b), bv.aigNot(prod_nan_inf_zero));
        const prod_zero = try self.bvb.aig.mkAnd(try self.bvb.aig.mkOr(zero_a, zero_b), bv.aigNot(prod_nan_inf_zero));
        const inf_cancel = try self.bvb.aig.mkAnd(try self.bvb.aig.mkAnd(prod_inf, inf_c), try self.bvb.aig.mkXor(prod_sign, sc));

        const prod_only = try self.fpMulRm(rm, a, b);
        const both_zero = try self.bvb.aig.mkAnd(prod_zero, zero_c);
        const zz_neg = try self.bvb.aig.mkIte(is_rtn, try self.bvb.aig.mkOr(prod_sign, sc), try self.bvb.aig.mkAnd(prod_sign, sc));
        const zz_res = try self.fpIte(zz_neg, try fpNegZero(fmt), try fpPosZero(fmt));
        const signed_prod_inf = if (fi.has_inf or !fi.has_nan)
            try pack(fmt, prod_sign, try BvBuilder.bvConst(fi.exp_bits, fi.exp_all_ones), try BvBuilder.bvConst(fi.frac_bits, if (fi.has_inf) 0 else fi.frac_all_ones))
        else
            try fpCanonicalNaN(fmt);

        var res = finite_fma;
        res = try self.fpIte(zero_c, prod_only, res);
        res = try self.fpIte(prod_zero, c, res);
        res = try self.fpIte(both_zero, zz_res, res);
        res = try self.fpIte(inf_c, c, res);
        res = try self.fpIte(prod_inf, signed_prod_inf, res);
        res = try self.fpIte(try self.bvb.aig.mkOr(any_nan, try self.bvb.aig.mkOr(prod_nan_inf_zero, inf_cancel)), try fpCanonicalNaN(fmt), res);
        return res;
    }

    const Limb128 = struct {
        hi: BvVal, // 64-bit
        lo: BvVal, // 64-bit
    };

    fn shl128(self: *FpBuilder, v: Limb128, sh: BvVal) BvError!Limb128 {
        var cur = v;
        var step: u8 = 1;
        var stage: u8 = 0;
        while (stage < 7) : (stage += 1) {
            const cond = sh.bits[stage];
            var next_lo: BvVal = .{ .width = 64 };
            var next_hi: BvVal = .{ .width = 64 };
            for (0..64) |bit| {
                const idx = bit;
                const src_lo = if (idx >= step) cur.lo.bits[idx - step] else bv.aig_false;
                next_lo.bits[bit] = src_lo;

                const global_idx = 64 + bit;
                const src_hi = if (global_idx >= step)
                    (if (global_idx - step >= 64) cur.hi.bits[global_idx - step - 64] else cur.lo.bits[global_idx - step])
                else
                    bv.aig_false;
                next_hi.bits[bit] = src_hi;
            }
            cur.lo = try self.bvb.bvIte(cond, next_lo, cur.lo);
            cur.hi = try self.bvb.bvIte(cond, next_hi, cur.hi);
            step = if (step <= 32) step * 2 else 64;
        }
        return cur;
    }

    fn shrSticky128(self: *FpBuilder, v: Limb128, shift16: BvVal) BvError!struct { val: Limb128, sticky: AigLit } {
        var cur = v;
        var sticky: AigLit = bv.aig_false;
        var step: u8 = 1;
        var stage: u8 = 0;
        while (stage < 7) : (stage += 1) {
            const cond = shift16.bits[stage];
            var dropped: AigLit = bv.aig_false;
            for (0..step) |bit| {
                const b = if (bit < 64) cur.lo.bits[bit] else cur.hi.bits[bit - 64];
                dropped = try self.bvb.aig.mkOr(dropped, b);
            }
            sticky = try self.bvb.aig.mkOr(sticky, try self.bvb.aig.mkAnd(cond, dropped));

            var next_lo: BvVal = .{ .width = 64 };
            var next_hi: BvVal = .{ .width = 64 };
            for (0..64) |bit| {
                const src_lo_idx = bit + step;
                next_lo.bits[bit] = if (src_lo_idx < 64)
                    cur.lo.bits[src_lo_idx]
                else if (src_lo_idx < 128)
                    cur.hi.bits[src_lo_idx - 64]
                else
                    bv.aig_false;

                const src_hi_idx = bit + step;
                next_hi.bits[bit] = if (src_hi_idx < 64) cur.hi.bits[src_hi_idx] else bv.aig_false;
            }
            cur.lo = try self.bvb.bvIte(cond, next_lo, cur.lo);
            cur.hi = try self.bvb.bvIte(cond, next_hi, cur.hi);
            step = if (step <= 32) step * 2 else 64;
        }

        const is_over = try self.bvb.bvUge(shift16, try BvBuilder.bvConst(16, 128));
        const nz_lo = try self.bvb.bvNe(cur.lo, try BvBuilder.bvConst(64, 0));
        const nz_hi = try self.bvb.bvNe(cur.hi, try BvBuilder.bvConst(64, 0));
        const any_cur = try self.bvb.aig.mkOr(nz_lo, nz_hi);
        sticky = try self.bvb.aig.mkOr(sticky, try self.bvb.aig.mkAnd(is_over, any_cur));
        cur.lo = try self.bvb.bvIte(is_over, try BvBuilder.bvConst(64, 0), cur.lo);
        cur.hi = try self.bvb.bvIte(is_over, try BvBuilder.bvConst(64, 0), cur.hi);
        return .{ .val = cur, .sticky = sticky };
    }

    fn clz128(self: *FpBuilder, v: Limb128) BvError!BvVal {
        const hi_zero = try self.bvb.bvEq(v.hi, try BvBuilder.bvConst(64, 0));
        const lz_hi = try self.countLeadingZeros16(v.hi);
        const lz_lo = try self.bvb.bvAdd(try BvBuilder.bvConst(16, 64), try self.countLeadingZeros16(v.lo));
        return self.bvb.bvIte(hi_zero, lz_lo, lz_hi);
    }

    fn add128(self: *FpBuilder, a: Limb128, b: Limb128) BvError!Limb128 {
        const lo_sum = try self.bvb.bvAdd(a.lo, b.lo);
        const carry = try self.bvb.bvUlt(lo_sum, a.lo);
        var c_bv = try BvBuilder.bvConst(64, 0);
        c_bv.bits[0] = carry;
        const hi_sum = try self.bvb.bvAdd(try self.bvb.bvAdd(a.hi, b.hi), c_bv);
        return .{ .hi = hi_sum, .lo = lo_sum };
    }

    fn sub128Borrow(self: *FpBuilder, a: Limb128, b: Limb128, borrow_in: AigLit) BvError!Limb128 {
        const diff1 = try self.bvb.bvSub(a.lo, b.lo);
        const bor1 = try self.bvb.bvUlt(a.lo, b.lo);
        var bin_bv = try BvBuilder.bvConst(64, 0);
        bin_bv.bits[0] = borrow_in;
        const lo_out = try self.bvb.bvSub(diff1, bin_bv);
        const bor2 = try self.bvb.bvUlt(diff1, bin_bv);
        const total_bor = try self.bvb.aig.mkOr(bor1, bor2);
        var bor_hi = try BvBuilder.bvConst(64, 0);
        bor_hi.bits[0] = total_bor;
        const hi_out = try self.bvb.bvSub(try self.bvb.bvSub(a.hi, b.hi), bor_hi);
        return .{ .hi = hi_out, .lo = lo_out };
    }

    fn uge128(self: *FpBuilder, a: Limb128, b: Limb128) BvError!AigLit {
        const hi_gt = try self.bvb.bvUgt(a.hi, b.hi);
        const hi_eq = try self.bvb.bvEq(a.hi, b.hi);
        const lo_ge = try self.bvb.bvUge(a.lo, b.lo);
        return self.bvb.aig.mkOr(hi_gt, try self.bvb.aig.mkAnd(hi_eq, lo_ge));
    }

    /// Exact 0-ULP single-rounded `Float64` `fma(rm, a, b, c)` over 128-bit two-limb AIG arithmetic!
    fn fpFma64TwoLimbRm(self: *FpBuilder, rm: RmVal, a: FpVal, b: FpVal, c: FpVal) FpError!FpVal {
        const fmt: FpFormat = .f64;
        const fi = fmt.info();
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
        const is_rtn = try self.rmIsMode(rm, .rtn);

        const ua = try self.unpackFiniteNonZero(a);
        const ub = try self.unpackFiniteNonZero(b);
        const uc = try self.unpackFiniteNonZero(c);

        // Exact 53x53 -> 106-bit product in `Limb128`:
        const a_lo = try BvBuilder.bvExtract(ua.sig, 25, 0); // 26b
        const a_hi = try BvBuilder.bvExtract(ua.sig, 52, 26); // 27b
        const b_lo = try BvBuilder.bvExtract(ub.sig, 25, 0); // 26b
        const b_hi = try BvBuilder.bvExtract(ub.sig, 52, 26); // 27b

        const p00 = try self.bvb.bvMul(try BvBuilder.bvZeroExt(a_lo, 38), try BvBuilder.bvZeroExt(b_lo, 38)); // <= 52b in 64b
        const p01 = try self.bvb.bvMul(try BvBuilder.bvZeroExt(a_lo, 38), try BvBuilder.bvZeroExt(b_hi, 37)); // <= 53b in 64b
        const p10 = try self.bvb.bvMul(try BvBuilder.bvZeroExt(a_hi, 37), try BvBuilder.bvZeroExt(b_lo, 38)); // <= 53b in 64b
        const p11 = try self.bvb.bvMul(try BvBuilder.bvZeroExt(a_hi, 37), try BvBuilder.bvZeroExt(b_hi, 37)); // <= 54b in 64b

        const mid = try self.bvb.bvAdd(p01, p10); // <= 54b in 64b (no 64b overflow!)
        const mid_lo = try self.bvb.bvShl(mid, try BvBuilder.bvConst(64, 26));
        const mid_hi = try self.bvb.bvLshr(mid, try BvBuilder.bvConst(64, 38));
        const p11_lo = try self.bvb.bvShl(p11, try BvBuilder.bvConst(64, 52));
        const p11_hi = try self.bvb.bvLshr(p11, try BvBuilder.bvConst(64, 12));

        const sum01 = try self.add128(.{ .hi = try BvBuilder.bvConst(64, 0), .lo = p00 }, .{ .hi = mid_hi, .lo = mid_lo });
        const prod128 = try self.add128(sum01, .{ .hi = p11_hi, .lo = p11_lo });

        const p_lz16 = try self.clz128(prod128);
        const p_sh16 = try self.bvb.bvSub(p_lz16, try BvBuilder.bvConst(16, 1));
        const prod_ext = try self.shl128(prod128, p_sh16);
        const prod_raw_lsb = try self.bvb.bvSub(try self.bvb.bvAdd(ua.exp, ub.exp), try BvBuilder.bvConst(16, 104));
        const prod_lsb_exp = try self.bvb.bvSub(prod_raw_lsb, p_sh16);

        const c_hi_raw = try BvBuilder.bvZeroExt(uc.sig, 11); // 64b, bit 0 has weight `uc.exp - 52`
        const c_lz16 = try self.countLeadingZeros16(c_hi_raw);
        const c_sh16 = try self.bvb.bvSub(c_lz16, try BvBuilder.bvConst(16, 1));
        const c_ext: Limb128 = .{
            .hi = try self.bvb.bvShl(c_hi_raw, try BvBuilder.bvZeroExt(c_sh16, 48)),
            .lo = try BvBuilder.bvConst(64, 0),
        };
        const c_raw_lsb = try self.bvb.bvSub(uc.exp, try BvBuilder.bvConst(16, 116));
        const c_lsb_exp = try self.bvb.bvSub(c_raw_lsb, c_sh16);

        const p_ge_c = try self.bvb.bvSge(prod_lsb_exp, c_lsb_exp);
        const big_lsb_exp = try self.bvb.bvIte(p_ge_c, prod_lsb_exp, c_lsb_exp);
        const small_lsb_exp = try self.bvb.bvIte(p_ge_c, c_lsb_exp, prod_lsb_exp);
        const big_ext: Limb128 = .{
            .hi = try self.bvb.bvIte(p_ge_c, prod_ext.hi, c_ext.hi),
            .lo = try self.bvb.bvIte(p_ge_c, prod_ext.lo, c_ext.lo),
        };
        const small_ext: Limb128 = .{
            .hi = try self.bvb.bvIte(p_ge_c, c_ext.hi, prod_ext.hi),
            .lo = try self.bvb.bvIte(p_ge_c, c_ext.lo, prod_ext.lo),
        };
        const big_sign = try self.bvb.aig.mkIte(p_ge_c, prod_sign, sc);
        const small_sign = try self.bvb.aig.mkIte(p_ge_c, sc, prod_sign);

        const delta = try self.bvb.bvSub(big_lsb_exp, small_lsb_exp);
        const shifted = try self.shrSticky128(small_ext, delta);
        const small_al = shifted.val;
        const align_sticky = shifted.sticky;

        const same_sign = try self.bvb.aig.mkEq(big_sign, small_sign);
        const sum_mag = try self.add128(big_ext, small_al);
        const big_ge_small = try self.uge128(big_ext, small_al);
        const diff_bs = try self.sub128Borrow(big_ext, small_al, align_sticky);
        const diff_sb = try self.sub128Borrow(small_al, big_ext, bv.aig_false);
        const diff_mag: Limb128 = .{
            .hi = try self.bvb.bvIte(big_ge_small, diff_bs.hi, diff_sb.hi),
            .lo = try self.bvb.bvIte(big_ge_small, diff_bs.lo, diff_sb.lo),
        };
        const diff_sign_raw = try self.bvb.aig.mkIte(big_ge_small, big_sign, small_sign);

        const diff_is_z = try self.bvb.aig.mkAnd(
            try self.bvb.bvEq(diff_mag.hi, try BvBuilder.bvConst(64, 0)),
            try self.bvb.bvEq(diff_mag.lo, try BvBuilder.bvConst(64, 0)),
        );
        const diff_zero = try self.bvb.aig.mkAnd(diff_is_z, bv.aigNot(align_sticky));
        const diff_sign = try self.bvb.aig.mkIte(diff_zero, is_rtn, diff_sign_raw);

        const mag: Limb128 = .{
            .hi = try self.bvb.bvIte(same_sign, sum_mag.hi, diff_mag.hi),
            .lo = try self.bvb.bvIte(same_sign, sum_mag.lo, diff_mag.lo),
        };
        const fin_sign = try self.bvb.aig.mkIte(same_sign, big_sign, diff_sign);

        const m_lz16 = try self.clz128(mag);
        const mag_norm = try self.shl128(mag, m_lz16);
        const top58 = try BvBuilder.bvExtract(mag_norm.hi, 63, 6);
        const rem_hi6_nz = try self.bvb.bvNe(try BvBuilder.bvExtract(mag_norm.hi, 5, 0), try BvBuilder.bvConst(6, 0));
        const rem_lo_nz = try self.bvb.bvNe(mag_norm.lo, try BvBuilder.bvConst(64, 0));
        const total_sticky = try self.bvb.aig.mkOr(align_sticky, try self.bvb.aig.mkOr(rem_hi6_nz, rem_lo_nz));
        const final_lsb_exp = try self.bvb.bvAdd(try self.bvb.bvSub(big_lsb_exp, m_lz16), try BvBuilder.bvConst(16, 70));

        const finite_fma_raw = try self.normalizeAndRoundRm(rm, fmt, fin_sign, top58, final_lsb_exp, total_sticky);
        const exact_cancel_zero = try self.fpIte(is_rtn, try fpNegZero(fmt), try fpPosZero(fmt));
        const finite_fma = try self.fpIte(try self.bvb.aig.mkAnd(bv.aigNot(same_sign), diff_zero), exact_cancel_zero, finite_fma_raw);

        const any_nan = try self.bvb.aig.mkOr(nan_a, try self.bvb.aig.mkOr(nan_b, nan_c));
        const prod_nan_inf_zero = try self.bvb.aig.mkOr(
            try self.bvb.aig.mkAnd(inf_a, zero_b),
            try self.bvb.aig.mkAnd(zero_a, inf_b),
        );
        const prod_inf = try self.bvb.aig.mkAnd(try self.bvb.aig.mkOr(inf_a, inf_b), bv.aigNot(prod_nan_inf_zero));
        const prod_zero = try self.bvb.aig.mkAnd(try self.bvb.aig.mkOr(zero_a, zero_b), bv.aigNot(prod_nan_inf_zero));
        const inf_cancel = try self.bvb.aig.mkAnd(try self.bvb.aig.mkAnd(prod_inf, inf_c), try self.bvb.aig.mkXor(prod_sign, sc));

        const prod_only = try self.fpMulRm(rm, a, b);
        const both_zero = try self.bvb.aig.mkAnd(prod_zero, zero_c);
        const zz_neg = try self.bvb.aig.mkIte(is_rtn, try self.bvb.aig.mkOr(prod_sign, sc), try self.bvb.aig.mkAnd(prod_sign, sc));
        const zz_res = try self.fpIte(zz_neg, try fpNegZero(fmt), try fpPosZero(fmt));
        const signed_prod_inf = try pack(fmt, prod_sign, try BvBuilder.bvConst(fi.exp_bits, fi.exp_all_ones), try BvBuilder.bvConst(fi.frac_bits, 0));

        var res = finite_fma;
        res = try self.fpIte(zero_c, prod_only, res);
        res = try self.fpIte(prod_zero, c, res);
        res = try self.fpIte(both_zero, zz_res, res);
        res = try self.fpIte(inf_c, c, res);
        res = try self.fpIte(prod_inf, signed_prod_inf, res);
        res = try self.fpIte(try self.bvb.aig.mkOr(any_nan, try self.bvb.aig.mkOr(prod_nan_inf_zero, inf_cancel)), try fpCanonicalNaN(fmt), res);
        return res;
    }

    pub fn fpFma(self: *FpBuilder, a_in: FpVal, b_in: FpVal, c: FpVal) FpError!FpVal {
        return self.fpFmaRm(.{ .concrete = .rne }, a_in, b_in, c);
    }

    /// Exact IEEE-754 `fp.roundToIntegral` across all 5 formats & 5 rounding modes.
    pub fn fpRoundToIntegralRm(self: *FpBuilder, rm: RmVal, x: FpVal) FpError!FpVal {
        const fmt = x.fmt;
        const fi = fmt.info();
        if (rm == .concrete) {
            if (x.isConst()) |cx| return fpConst(fmt, SoftFloat.roundToIntegralRm(rm.concrete, fmt, cx));
        }

        const is_nan = try self.fpIsNaN(x);
        const is_inf = try self.fpIsInf(x);
        const is_zero = try self.fpIsZero(x);
        const sx = fpSign(x);

        const ux = try self.unpackFiniteNonZero(x);
        const p = fi.sig_bits;
        const lz_x = try self.countLeadingZeros16(ux.sig);
        const norm_sig = try self.bvb.bvShl(ux.sig, if (p <= 16) try BvBuilder.bvExtract(lz_x, p - 1, 0) else try BvBuilder.bvZeroExt(lz_x, p - 16));
        const e_msb = try self.bvb.bvSub(ux.exp, lz_x);

        const frac_b16 = try BvBuilder.bvConst(16, fi.frac_bits);
        const already_int = try self.bvb.bvSge(e_msb, frac_b16);

        // Shift `norm_sig << 3` right by `(frac_bits - e_msb)` with sticky bit so bit 3 has weight `2^0`!
        const ext_w: u8 = p + 4;
        const sig_ext = try self.bvb.bvShl(try BvBuilder.bvZeroExt(norm_sig, 4), try BvBuilder.bvConst(ext_w, 3));
        const raw_shift = try self.bvb.bvSub(frac_b16, e_msb);
        const clamped_shift = try self.bvb.bvIte(already_int, try BvBuilder.bvConst(16, 0), raw_shift);
        const shifted = try self.rightShiftSticky(sig_ext, clamped_shift);

        const lsb_bit = shifted.val.bits[3];
        const guard_bit = shifted.val.bits[2];
        const rem_sticky = try self.bvb.aig.mkOr(shifted.sticky, try self.bvb.aig.mkOr(shifted.val.bits[1], shifted.val.bits[0]));
        const inexact = try self.bvb.aig.mkOr(guard_bit, rem_sticky);

        const ru_rne = try self.bvb.aig.mkAnd(guard_bit, try self.bvb.aig.mkOr(rem_sticky, lsb_bit));
        const ru_rna = guard_bit;
        const ru_rtp = try self.bvb.aig.mkAnd(bv.aigNot(sx), inexact);
        const ru_rtn = try self.bvb.aig.mkAnd(sx, inexact);
        const round_up: AigLit = switch (rm) {
            .concrete => |cm| switch (cm) {
                .rne => ru_rne,
                .rna => ru_rna,
                .rtp => ru_rtp,
                .rtn => ru_rtn,
                .rtz => bv.aig_false,
            },
            .symbolic => blk: {
                var ru = bv.aig_false;
                ru = try self.bvb.aig.mkIte(try self.rmIsMode(rm, .rtn), ru_rtn, ru);
                ru = try self.bvb.aig.mkIte(try self.rmIsMode(rm, .rtp), ru_rtp, ru);
                ru = try self.bvb.aig.mkIte(try self.rmIsMode(rm, .rna), ru_rna, ru);
                ru = try self.bvb.aig.mkIte(try self.rmIsMode(rm, .rne), ru_rne, ru);
                break :blk ru;
            },
        };

        const int_part = try BvBuilder.bvExtract(shifted.val, ext_w - 1, 3); // p + 1 bits
        var inc_bv = try BvBuilder.bvConst(p + 1, 0);
        inc_bv.bits[0] = round_up;
        const rounded_int = try self.bvb.bvAdd(int_part, inc_bv);
        const rounded_ext = try BvBuilder.bvZeroExt(rounded_int, 2);
        const packed_int = try self.normalizeAndRoundRm(.{ .concrete = .rne }, fmt, sx, rounded_ext, try BvBuilder.bvConst(16, 0), bv.aig_false);

        var res = try self.fpIte(already_int, x, packed_int);
        res = try self.fpIte(try self.bvb.aig.mkOr(is_zero, is_inf), x, res);
        res = try self.fpIte(is_nan, try fpCanonicalNaN(fmt), res);
        return res;
    }

    /// Exact IEEE-754 / OCP / TensorCore `.satfinite` format cast across all 7 formats & 5 rounding modes.
    pub fn fpCastRmPolicy(self: *FpBuilder, rm: RmVal, x: FpVal, dst_fmt: FpFormat, policy: OverflowPolicy) FpError!FpVal {
        if (x.fmt == dst_fmt) {
            return self.fpIte(try self.fpIsNaN(x), try fpCanonicalNaN(dst_fmt), x);
        }
        if (rm == .concrete) {
            if (x.isConst()) |cx| return fpConst(dst_fmt, SoftFloat.castRmPolicy(rm.concrete, x.fmt, cx, dst_fmt, policy));
        }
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
        var fin_res = try self.normalizeAndRoundRm(rm, dst_fmt, sx, sig_ext, lsb_exp, bv.aig_false);

        const max_bits = dst_fmt.maxFiniteBits();
        const signed_max_fin = try self.fpIte(
            sx,
            try fpConst(dst_fmt, max_bits | (@as(u64, 1) << @intCast(dst_fi.width - 1))),
            try fpConst(dst_fmt, max_bits),
        );

        if (policy == .satfinite) {
            // Clamp any non-input-NaN overflow (`fin_res` became Inf or NaN) to `±max_finite`!
            const fin_ovf = try self.bvb.aig.mkOr(try self.fpIsInf(fin_res), try self.fpIsNaN(fin_res));
            fin_res = try self.fpIte(fin_ovf, signed_max_fin, fin_res);
        }

        const signed_zero = try self.fpIte(sx, try fpNegZero(dst_fmt), try fpPosZero(dst_fmt));
        const inf_dst = if (policy == .satfinite or !dst_fi.has_nan)
            signed_max_fin
        else if (dst_fi.has_inf)
            try pack(dst_fmt, sx, try BvBuilder.bvConst(dst_fi.exp_bits, dst_fi.exp_all_ones), try BvBuilder.bvConst(dst_fi.frac_bits, 0))
        else
            try fpCanonicalNaN(dst_fmt);

        var res = fin_res;
        res = try self.fpIte(is_zero, signed_zero, res);
        res = try self.fpIte(is_inf, inf_dst, res);
        res = try self.fpIte(is_nan, try fpCanonicalNaN(dst_fmt), res);
        return res;
    }

    pub fn fpCastRm(self: *FpBuilder, rm: RmVal, x: FpVal, dst_fmt: FpFormat) FpError!FpVal {
        return self.fpCastRmPolicy(rm, x, dst_fmt, .ieee_or_nan);
    }

    pub fn fpCast(self: *FpBuilder, x: FpVal, dst_fmt: FpFormat) FpError!FpVal {
        if (x.fmt == dst_fmt) return x;
        return self.fpCastRm(.{ .concrete = .rne }, x, dst_fmt);
    }

    /// Converts signed or unsigned `BvVal` (`1..64` bits) to `FpVal` (`((_ to_fp eb sb) rm bv)` / `to_fp_unsigned` / `to_fp_sat`).
    pub fn fpFromBvIntRmPolicy(
        self: *FpBuilder,
        rm: RmVal,
        src_bv: BvVal,
        is_signed: bool,
        dst_fmt: FpFormat,
        policy: OverflowPolicy,
    ) FpError!FpVal {
        const dst_fi = dst_fmt.info();
        const w = src_bv.width;
        const sign_bit = if (is_signed) src_bv.bits[w - 1] else bv.aig_false;
        const mag = if (is_signed)
            try self.bvb.bvIte(sign_bit, try self.bvb.bvNeg(src_bv), src_bv)
        else
            src_bv;

        const is_zero = try self.bvb.bvEq(src_bv, try BvBuilder.bvConst(w, 0));
        const min_w: u8 = dst_fi.sig_bits + 2;
        const ext = if (w < min_w) try BvBuilder.bvZeroExt(mag, min_w - w) else mag;
        const conv_res = try self.normalizeAndRoundRmPolicy(rm, dst_fmt, sign_bit, ext, try BvBuilder.bvConst(16, 0), bv.aig_false, policy);
        return self.fpIte(is_zero, try fpPosZero(dst_fmt), conv_res);
    }

    pub fn fpFromBvIntRm(self: *FpBuilder, rm: RmVal, src_bv: BvVal, is_signed: bool, dst_fmt: FpFormat) FpError!FpVal {
        return self.fpFromBvIntRmPolicy(rm, src_bv, is_signed, dst_fmt, .ieee_or_nan);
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
        if (!fi.has_nan) return false;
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

    fn isqrt128(n: u128) u128 {
        if (n == 0) return 0;
        var root: u128 = 0;
        var bit: u128 = @as(u128, 1) << 126;
        var rem = n;
        while (bit > rem) bit >>= 2;
        while (bit != 0) {
            if (rem >= root + bit) {
                rem -= root + bit;
                root = (root >> 1) + bit;
            } else {
                root >>= 1;
            }
            bit >>= 2;
        }
        return root;
    }

    pub fn roundPackRm(rm: RoundingMode, fmt: FpFormat, sign: u1, raw_sig: u128, raw_lsb_exp: i32, extra_sticky: bool) u64 {
        return roundPackRmPolicy(rm, fmt, sign, raw_sig, raw_lsb_exp, extra_sticky, .ieee_or_nan);
    }

    pub fn roundPackRmPolicy(
        rm: RoundingMode,
        fmt: FpFormat,
        sign: u1,
        raw_sig: u128,
        raw_lsb_exp: i32,
        extra_sticky: bool,
        policy: OverflowPolicy,
    ) u64 {
        const fi = fmt.info();
        if (raw_sig == 0 and !extra_sticky) {
            return if (sign == 1) fi.neg_zero else fi.pos_zero;
        }
        const p: u8 = fi.sig_bits; // 4..53
        const clz: u8 = @intCast(@clz(raw_sig));
        const msb_pos: i32 = 127 - @as(i32, clz);
        const lead_exp: i32 = raw_lsb_exp + msb_pos;
        const e_min: i32 = 1 - fi.bias;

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

        const lsb_bit: u1 = @intCast((aligned >> 3) & 1);
        const guard_bit: u1 = @intCast((aligned >> 2) & 1);
        const rem_sticky: bool = ((aligned & 0b11) != 0) or sticky;
        const inexact: bool = (guard_bit == 1) or rem_sticky;
        const round_up: bool = switch (rm) {
            .rne => (guard_bit == 1) and (rem_sticky or lsb_bit == 1),
            .rna => (guard_bit == 1),
            .rtz => false,
            .rtp => (sign == 0) and inexact,
            .rtn => (sign == 1) and inexact,
        };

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
                const clamp_max = (policy == .satfinite) or switch (rm) {
                    .rne, .rna => false,
                    .rtz => true,
                    .rtp => sign == 1,
                    .rtn => sign == 0,
                };
                if (clamp_max) {
                    return packRaw(fmt, sign, fi.exp_all_ones - 1, fi.frac_all_ones);
                }
                return if (sign == 1) fi.neg_inf else fi.pos_inf;
            }
        } else if (fi.has_nan) {
            if (biased_exp > @as(i32, @intCast(fi.exp_all_ones)) or
                (biased_exp == @as(i32, @intCast(fi.exp_all_ones)) and frac_out == fi.frac_all_ones))
            {
                if (policy == .satfinite) {
                    return packRaw(fmt, sign, fi.exp_all_ones, fi.frac_all_ones - 1);
                }
                return packRaw(fmt, sign, fi.exp_all_ones, fi.frac_all_ones);
            }
        } else {
            // `FP4 E2M1` (`!has_inf && !has_nan`): saturate strictly above `exp_all_ones` (`±6.0`)!
            if (biased_exp > @as(i32, @intCast(fi.exp_all_ones))) {
                return packRaw(fmt, sign, fi.exp_all_ones, fi.frac_all_ones);
            }
        }
        return packRaw(fmt, sign, @intCast(@max(0, biased_exp)), frac_out);
    }

    fn roundPackRne(fmt: FpFormat, sign: u1, raw_sig: u128, raw_lsb_exp: i32, extra_sticky: bool) u64 {
        return roundPackRm(.rne, fmt, sign, raw_sig, raw_lsb_exp, extra_sticky);
    }

    pub fn addRm(rm: RoundingMode, fmt: FpFormat, a: u64, b: u64) u64 {
        const fi = fmt.info();
        if (rm == .rne) {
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
        if (za and zb) {
            const z_neg = if (rm == .rtn) (sa == 1 or sb == 1) else (sa == 1 and sb == 1);
            return if (z_neg) fi.neg_zero else fi.pos_zero;
        }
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
            return roundPackRm(rm, fmt, big.sign, big_ext + small_al, lsb_exp, sticky);
        }
        if (big_ext > small_al or (big_ext == small_al and !sticky)) {
            const diff = big_ext - small_al - @intFromBool(sticky);
            if (diff == 0 and !sticky) return if (rm == .rtn) fi.neg_zero else fi.pos_zero;
            return roundPackRm(rm, fmt, big.sign, diff, lsb_exp, sticky);
        } else {
            return roundPackRm(rm, fmt, small.sign, small_al - big_ext, lsb_exp, false);
        }
    }

    pub fn add(fmt: FpFormat, a: u64, b: u64) u64 {
        return addRm(.rne, fmt, a, b);
    }

    pub fn subRm(rm: RoundingMode, fmt: FpFormat, a: u64, b: u64) u64 {
        return addRm(rm, fmt, a, neg(fmt, b));
    }

    pub fn sub(fmt: FpFormat, a: u64, b: u64) u64 {
        return addRm(.rne, fmt, a, neg(fmt, b));
    }

    pub fn mulRm(rm: RoundingMode, fmt: FpFormat, a: u64, b: u64) u64 {
        const fi = fmt.info();
        if (rm == .rne) {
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
        }
        if (isNaN(fmt, a) or isNaN(fmt, b)) return fi.canonical_qnan;
        const ia = isInf(fmt, a);
        const ib = isInf(fmt, b);
        const za = isZero(fmt, a);
        const zb = isZero(fmt, b);
        if ((ia and zb) or (za and ib)) return fi.canonical_qnan;
        const rsign: u1 = signBit(fmt, a) ^ signBit(fmt, b);
        if (ia or ib) {
            if (!fi.has_inf) return if (!fi.has_nan) (if (rsign == 1) fi.neg_inf else fi.pos_inf) else fi.canonical_qnan;
            return if (rsign == 1) fi.neg_inf else fi.pos_inf;
        }
        if (za or zb) return if (rsign == 1) fi.neg_zero else fi.pos_zero;

        const ua = unpackFinite(fmt, a);
        const ub = unpackFinite(fmt, b);
        const prod: u128 = ua.sig * ub.sig;
        const lsb_exp: i32 = ua.exp + ub.exp - 2 * @as(i32, fi.frac_bits);
        return roundPackRm(rm, fmt, rsign, prod, lsb_exp, false);
    }

    pub fn mul(fmt: FpFormat, a: u64, b: u64) u64 {
        return mulRm(.rne, fmt, a, b);
    }

    pub fn divRm(rm: RoundingMode, fmt: FpFormat, a: u64, b: u64) u64 {
        const fi = fmt.info();
        if (isNaN(fmt, a) or isNaN(fmt, b)) return fi.canonical_qnan;
        const ia = isInf(fmt, a);
        const ib = isInf(fmt, b);
        const za = isZero(fmt, a);
        const zb = isZero(fmt, b);
        if ((ia and ib) or (za and zb)) return fi.canonical_qnan;
        const rsign: u1 = signBit(fmt, a) ^ signBit(fmt, b);
        if (ia or zb) {
            if (!fi.has_inf) return if (!fi.has_nan) (if (rsign == 1) fi.neg_inf else fi.pos_inf) else fi.canonical_qnan;
            return if (rsign == 1) fi.neg_inf else fi.pos_inf;
        }
        if (za or ib) return if (rsign == 1) fi.neg_zero else fi.pos_zero;

        const p = fi.sig_bits;
        const ua = unpackFinite(fmt, a);
        const ub = unpackFinite(fmt, b);
        const clz_a: u7 = @intCast(@clz(ua.sig));
        const clz_b: u7 = @intCast(@clz(ub.sig));
        const sh_a: i32 = @as(i32, p - 1) - (127 - @as(i32, clz_a));
        const sh_b: i32 = @as(i32, p - 1) - (127 - @as(i32, clz_b));
        const ua_norm: u128 = ua.sig << @intCast(sh_a);
        const ub_norm: u128 = ub.sig << @intCast(sh_b);

        const num: u128 = ua_norm << @intCast(p + 2);
        const quot: u128 = num / ub_norm;
        const rem: u128 = num % ub_norm;
        const lsb_exp: i32 = (ua.exp - sh_a) - (ub.exp - sh_b) - @as(i32, p + 2);
        return roundPackRm(rm, fmt, rsign, quot, lsb_exp, rem != 0);
    }

    pub fn sqrtRm(rm: RoundingMode, fmt: FpFormat, a: u64) u64 {
        const fi = fmt.info();
        if (isNaN(fmt, a)) return fi.canonical_qnan;
        if (isZero(fmt, a)) return a;
        if (signBit(fmt, a) == 1) return fi.canonical_qnan;
        if (isInf(fmt, a)) return fi.pos_inf;

        const p = fi.sig_bits;
        const ua = unpackFinite(fmt, a);
        const clz_a: u7 = @intCast(@clz(ua.sig));
        const sh_a: i32 = @as(i32, p - 1) - (127 - @as(i32, clz_a));
        const ua_norm: u128 = ua.sig << @intCast(sh_a);
        const e_norm: i32 = ua.exp - sh_a;
        const is_odd: i32 = e_norm & 1;
        const e_even: i32 = e_norm - is_odd;
        const rad_p1: u128 = if (is_odd != 0) (ua_norm << 1) else ua_norm;

        const rad_shifted: u128 = rad_p1 << @intCast(p + 5);
        const root: u128 = isqrt128(rad_shifted);
        const sticky: bool = (root * root != rad_shifted);
        const lsb_exp: i32 = @divExact(e_even, 2) - @as(i32, p + 2);
        return roundPackRm(rm, fmt, 0, root, lsb_exp, sticky);
    }

    pub fn roundToIntegralRm(rm: RoundingMode, fmt: FpFormat, a: u64) u64 {
        const fi = fmt.info();
        if (isNaN(fmt, a)) return fi.canonical_qnan;
        if (isInf(fmt, a) or isZero(fmt, a)) return a;

        const p = fi.sig_bits;
        const ua = unpackFinite(fmt, a);
        const clz_a: u7 = @intCast(@clz(ua.sig));
        const sh_a: i32 = @as(i32, p - 1) - (127 - @as(i32, clz_a));
        const norm_sig: u128 = ua.sig << @intCast(sh_a);
        const e_msb: i32 = ua.exp - sh_a;
        if (e_msb >= @as(i32, fi.frac_bits)) return a;

        const ext: u128 = norm_sig << 3;
        const shift: i32 = @as(i32, fi.frac_bits) - e_msb;
        var shifted: u128 = 0;
        var sticky = false;
        if (shift >= 128) {
            shifted = 0;
            sticky = ext != 0;
        } else {
            const sh: u7 = @intCast(shift);
            sticky = (ext & ((@as(u128, 1) << sh) - 1)) != 0;
            shifted = ext >> sh;
        }
        const lsb_bit: u1 = @intCast((shifted >> 3) & 1);
        const guard_bit: u1 = @intCast((shifted >> 2) & 1);
        const rem_sticky: bool = ((shifted & 0b11) != 0) or sticky;
        const inexact: bool = (guard_bit == 1) or rem_sticky;
        const round_up: bool = switch (rm) {
            .rne => (guard_bit == 1) and (rem_sticky or lsb_bit == 1),
            .rna => (guard_bit == 1),
            .rtz => false,
            .rtp => (ua.sign == 0) and inexact,
            .rtn => (ua.sign == 1) and inexact,
        };
        const int_mag: u128 = (shifted >> 3) + @intFromBool(round_up);
        if (int_mag == 0) return if (ua.sign == 1) fi.neg_zero else fi.pos_zero;
        return roundPackRm(.rne, fmt, ua.sign, int_mag, 0, false);
    }

    pub fn fmaRm(rm: RoundingMode, fmt: FpFormat, a: u64, b: u64, c: u64) u64 {
        const fi = fmt.info();
        if (rm == .rne) {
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
        if (pinf) return if (!fi.has_inf) fi.canonical_qnan else if (psign == 1) fi.neg_inf else fi.pos_inf;
        if (ic) return c;
        const pzero = za or zb;
        if (pzero and zc) {
            const z_neg = if (rm == .rtn) (psign == 1 or cs == 1) else (psign == 1 and cs == 1);
            return if (z_neg) fi.neg_zero else fi.pos_zero;
        }
        if (pzero) return c;
        if (zc) return mulRm(rm, fmt, a, b);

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
            return roundPackRm(rm, fmt, big_sign, big_ext + small_al, big_lsb, sticky);
        }
        if (big_ext > small_al or (big_ext == small_al and !sticky)) {
            const diff = big_ext - small_al - @intFromBool(sticky);
            if (diff == 0 and !sticky) return if (rm == .rtn) fi.neg_zero else fi.pos_zero;
            return roundPackRm(rm, fmt, big_sign, diff, big_lsb, sticky);
        } else {
            return roundPackRm(rm, fmt, small_sign, small_al - big_ext, big_lsb, false);
        }
    }

    pub fn fma(fmt: FpFormat, a: u64, b: u64, c: u64) u64 {
        return fmaRm(.rne, fmt, a, b, c);
    }

    pub fn castRmPolicy(rm: RoundingMode, src_fmt: FpFormat, raw: u64, dst_fmt: FpFormat, policy: OverflowPolicy) u64 {
        const dst_fi = dst_fmt.info();
        if (isNaN(src_fmt, raw)) return dst_fi.canonical_qnan;
        if (src_fmt == dst_fmt) return raw & maskOf(dst_fmt);
        const s = signBit(src_fmt, raw);
        const max_fin = dst_fmt.maxFiniteBits();
        const signed_max_fin = if (s == 1) (max_fin | (@as(u64, 1) << @intCast(dst_fi.width - 1))) else max_fin;
        if (isInf(src_fmt, raw)) {
            if (policy == .satfinite or !dst_fi.has_nan) return signed_max_fin;
            if (!dst_fi.has_inf) return dst_fi.canonical_qnan;
            return if (s == 1) dst_fi.neg_inf else dst_fi.pos_inf;
        }
        if (isZero(src_fmt, raw)) return if (s == 1) dst_fi.neg_zero else dst_fi.pos_zero;
        const u = unpackFinite(src_fmt, raw);
        const res = roundPackRm(rm, dst_fmt, s, u.sig, u.exp - @as(i32, src_fmt.info().frac_bits), false);
        if (policy == .satfinite and (isInf(dst_fmt, res) or isNaN(dst_fmt, res))) {
            return signed_max_fin;
        }
        return res;
    }

    pub fn castRm(rm: RoundingMode, src_fmt: FpFormat, raw: u64, dst_fmt: FpFormat) u64 {
        return castRmPolicy(rm, src_fmt, raw, dst_fmt, .ieee_or_nan);
    }

    pub fn fromSignedIntRmPolicy(rm: RoundingMode, fmt: FpFormat, val: i128, policy: OverflowPolicy) u64 {
        if (val == 0) return fmt.info().pos_zero;
        const sign: u1 = if (val < 0) 1 else 0;
        const mag: u128 = @abs(val);
        return roundPackRmPolicy(rm, fmt, sign, mag, 0, false, policy);
    }

    pub fn fromUnsignedIntRmPolicy(rm: RoundingMode, fmt: FpFormat, val: u128, policy: OverflowPolicy) u64 {
        if (val == 0) return fmt.info().pos_zero;
        return roundPackRmPolicy(rm, fmt, 0, val, 0, false, policy);
    }

    pub fn fromSignedIntRm(rm: RoundingMode, fmt: FpFormat, val: i128) u64 {
        return fromSignedIntRmPolicy(rm, fmt, val, .ieee_or_nan);
    }

    pub fn fromUnsignedIntRm(rm: RoundingMode, fmt: FpFormat, val: u128) u64 {
        return fromUnsignedIntRmPolicy(rm, fmt, val, .ieee_or_nan);
    }

    /// Exact 0-ULP rational `(-1)^neg * (num / den)` conversion to `fmt` under `rm`!
    pub fn fromRealRatioRm(rm: RoundingMode, fmt: FpFormat, num: u128, den: u128, neg_sign: bool) u64 {
        const fi = fmt.info();
        if (den == 0) return fi.canonical_qnan;
        const sign: u1 = if (neg_sign) 1 else 0;
        if (num == 0) return if (sign == 1) fi.neg_zero else fi.pos_zero;

        // Normalize `num` and `den` so `num_n / den_n` produces `p + 4` quotient bits in `u128`!
        const p: i32 = fi.sig_bits;
        const clz_n: i32 = @intCast(@clz(num));
        const clz_d: i32 = @intCast(@clz(den));
        // Shift `num` up so MSB is at bit 120 (`clz >= 7`) and `den` so MSB is at bit `60`!
        const sh_n: i32 = clz_n - 2;
        const num_hi: u128 = if (sh_n >= 0) (num << @intCast(sh_n)) else (num >> @intCast(-sh_n));
        const sticky_n: bool = if (sh_n < 0) ((num & ((@as(u128, 1) << @intCast(-sh_n)) - 1)) != 0) else false;

        const target_d_msb: i32 = 125 - (p + 5); // ~67 bits -> quotient has >= p + 4 bits!
        const cur_d_msb: i32 = 127 - clz_d;
        const sh_d: i32 = target_d_msb - cur_d_msb;
        const den_al: u128 = if (sh_d >= 0) (den << @intCast(sh_d)) else (den >> @intCast(-sh_d));
        const quot: u128 = num_hi / den_al;
        const rem: u128 = num_hi % den_al;
        const lsb_exp: i32 = sh_d - sh_n;
        return roundPackRm(rm, fmt, sign, quot, lsb_exp, sticky_n or (rem != 0));
    }

    /// Exact monotonic IEEE/OCP lattice ULP distance between two bit-patterns of `fmt`.
    /// - Both `NaN` -> `0`; one `NaN` and one non-`NaN` -> `maxInt(u64)`.
    /// - Both same-sign `Inf` -> `0`; mismatched `Inf` vs finite/opposite-`Inf` -> `maxInt(u64)`.
    /// - Finite values (`±0.0` unified at origin `0`): `|signed_rank(a) - signed_rank(b)|`.
    pub fn ulpDistance(fmt: FpFormat, a_raw: u64, b_raw: u64) u64 {
        const a = a_raw & maskOf(fmt);
        const b = b_raw & maskOf(fmt);
        const na = isNaN(fmt, a);
        const nb = isNaN(fmt, b);
        if (na and nb) return 0;
        if (na or nb) return std.math.maxInt(u64);
        const ia = isInf(fmt, a);
        const ib = isInf(fmt, b);
        const sa = signBit(fmt, a);
        const sb = signBit(fmt, b);
        if (ia and ib) return if (sa == sb) 0 else std.math.maxInt(u64);
        if (ia or ib) return std.math.maxInt(u64);

        const mag_mask = (@as(u64, 1) << @intCast(fmt.info().width - 1)) - 1;
        const ma = a & mag_mask;
        const mb = b & mag_mask;
        if (sa == sb) {
            return if (ma >= mb) ma - mb else mb - ma;
        }
        return ma + mb;
    }

    pub fn smtEq(fmt: FpFormat, a: u64, b: u64) bool {
        if (isNaN(fmt, a) and isNaN(fmt, b)) return true;
        if (isNaN(fmt, a) or isNaN(fmt, b)) return false;
        return (a & maskOf(fmt)) == (b & maskOf(fmt));
    }

    pub fn minNum(fmt: FpFormat, a: u64, b: u64) u64 {
        const na = isNaN(fmt, a);
        const nb = isNaN(fmt, b);
        if (na and nb) return fmt.info().canonical_qnan;
        if (na) return b;
        if (nb) return a;
        return min(fmt, a, b);
    }

    pub fn maxNum(fmt: FpFormat, a: u64, b: u64) u64 {
        const na = isNaN(fmt, a);
        const nb = isNaN(fmt, b);
        if (na and nb) return fmt.info().canonical_qnan;
        if (na) return b;
        if (nb) return a;
        return max(fmt, a, b);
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
        const max_norm: u64 = fmt.maxFiniteBits();
        const neg_max_norm = max_norm | sign_bit;
        const alt_qnan: u64 = if (fi.has_nan)
            (fi.exp_all_ones << @intCast(fi.frac_bits)) | fi.frac_all_ones
        else
            fromF64Rne(fmt, 1.5);
        const snan_or_neg_nan: u64 = if (!fi.has_nan)
            fromF64Rne(fmt, -1.5)
        else if (fi.has_inf and fi.frac_bits >= 2)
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
        const max_norm: u64 = fmt.maxFiniteBits();
        const mf = SoftFloat.toF64(fmt, max_norm);
        return .{
            .fmt = fmt,
            .lo = -mf,
            .hi = mf,
            .may_neg_zero = true,
            .may_pos_zero = true,
            .may_neg_inf = fi.has_inf,
            .may_pos_inf = fi.has_inf,
            .may_nan = fi.has_nan,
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
        return SoftFloat.toF64(fmt, fmt.maxFiniteBits());
    }

    /// Conservative outward 1-ULP rounding in target `fmt` so RNE result is guaranteed inside `[out_lo, out_hi]`!
    fn widenRneBounds(fmt: FpFormat, raw_lo: f64, raw_hi: f64) FpAbsVal {
        const fi = fmt.info();
        const max_mag = fmt.maxFiniteBits();
        const mag_mask = (@as(u64, 1) << @intCast(fi.width - 1)) - 1;
        const mf = formatMaxFinite(fmt);
        var out: FpAbsVal = .{ .fmt = fmt };
        if (std.math.isNan(raw_lo) or std.math.isNan(raw_hi)) {
            if (fi.has_nan) out.may_nan = true else {
                out.lo = 0.0;
                out.hi = 0.0;
                out.may_pos_zero = true;
            }
            return out;
        }
        // Step 1 ULP outward in `f64`, then round to `fmt` and step 1 `fmt`-ULP outward if needed.
        const lo_step = std.math.nextAfter(f64, raw_lo, -std.math.inf(f64));
        const hi_step = std.math.nextAfter(f64, raw_hi, std.math.inf(f64));

        if (lo_step < -mf) {
            if (fi.has_inf) out.may_neg_inf = true else if (fi.has_nan) out.may_nan = true;
        }
        if (hi_step > mf) {
            if (fi.has_inf) out.may_pos_inf = true else if (fi.has_nan) out.may_nan = true;
        }
        const clamped_lo = @max(-mf, lo_step);
        const clamped_hi = @min(mf, hi_step);
        if (clamped_lo <= clamped_hi) {
            var fmt_lo = SoftFloat.toF64(fmt, SoftFloat.fromF64Rne(fmt, clamped_lo));
            if (fmt_lo > clamped_lo) {
                const bits = SoftFloat.fromF64Rne(fmt, clamped_lo);
                if (!SoftFloat.isZero(fmt, bits)) {
                    const s = SoftFloat.signBit(fmt, bits);
                    if (s == 0 or (bits & mag_mask) < max_mag) {
                        const prev_b = if (s == 0) bits - 1 else bits + 1;
                        const pv = SoftFloat.toF64(fmt, prev_b);
                        if (!std.math.isNan(pv) and !std.math.isInf(pv)) fmt_lo = pv;
                    }
                } else {
                    fmt_lo = -SoftFloat.toF64(fmt, 1);
                }
            }
            var fmt_hi = SoftFloat.toF64(fmt, SoftFloat.fromF64Rne(fmt, clamped_hi));
            if (fmt_hi < clamped_hi) {
                const bits = SoftFloat.fromF64Rne(fmt, clamped_hi);
                if (!SoftFloat.isZero(fmt, bits)) {
                    const s = SoftFloat.signBit(fmt, bits);
                    if (s == 1 or (bits & mag_mask) < max_mag) {
                        const next_b = if (s == 0) bits + 1 else bits - 1;
                        const nv = SoftFloat.toF64(fmt, next_b);
                        if (!std.math.isNan(nv) and !std.math.isInf(nv)) fmt_hi = nv;
                    }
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

    pub fn isEmpty(self: FpAbsVal) bool {
        return !self.hasFinite() and !self.may_neg_zero and !self.may_pos_zero and
            !self.may_neg_inf and !self.may_pos_inf and !self.may_nan;
    }

    pub fn meet(a: FpAbsVal, b: FpAbsVal) FpAbsVal {
        std.debug.assert(a.fmt == b.fmt);
        var lo_m: f64 = 1.0;
        var hi_m: f64 = -1.0;
        if (a.hasFinite() and b.hasFinite()) {
            lo_m = @max(a.lo, b.lo);
            hi_m = @min(a.hi, b.hi);
        }
        return .{
            .fmt = a.fmt,
            .lo = lo_m,
            .hi = hi_m,
            .may_neg_zero = a.may_neg_zero and b.may_neg_zero,
            .may_pos_zero = a.may_pos_zero and b.may_pos_zero,
            .may_neg_inf = a.may_neg_inf and b.may_neg_inf,
            .may_pos_inf = a.may_pos_inf and b.may_pos_inf,
            .may_nan = a.may_nan and b.may_nan,
        };
    }

    pub fn addAnyRm(a: FpAbsVal, b: FpAbsVal) FpAbsVal {
        var out = add(a, b);
        if ((a.may_pos_zero and b.may_neg_zero) or (a.may_neg_zero and b.may_pos_zero)) {
            out.may_neg_zero = true;
        }
        if (out.hasFinite() and out.lo <= 0.0 and out.hi >= 0.0) {
            out.may_pos_zero = true;
            out.may_neg_zero = true;
        }
        return out;
    }

    pub fn div(a: FpAbsVal, b: FpAbsVal) FpAbsVal {
        std.debug.assert(a.fmt == b.fmt);
        const a_zero = a.may_pos_zero or a.may_neg_zero or (a.hasFinite() and a.lo <= 0.0 and a.hi >= 0.0);
        const b_zero = b.may_pos_zero or b.may_neg_zero or (b.hasFinite() and b.lo <= 0.0 and b.hi >= 0.0);
        const a_inf = a.may_pos_inf or a.may_neg_inf;
        const b_inf = b.may_pos_inf or b.may_neg_inf;

        var out: FpAbsVal = .{ .fmt = a.fmt };
        out.may_nan = a.may_nan or b.may_nan or (a_zero and b_zero) or (a_inf and b_inf);
        if (a_inf or b_zero) {
            out.may_pos_inf = true;
            out.may_neg_inf = true;
        }
        if (a_zero or b_inf) {
            out.may_pos_zero = true;
            out.may_neg_zero = true;
        }
        if (b_zero) {
            const mf = formatMaxFinite(a.fmt);
            out.lo = -mf;
            out.hi = mf;
            out.may_pos_zero = true;
            out.may_neg_zero = true;
            return out;
        }
        if (a.hasFinite() and b.hasFinite()) {
            const q1 = a.lo / b.lo;
            const q2 = a.lo / b.hi;
            const q3 = a.hi / b.lo;
            const q4 = a.hi / b.hi;
            const qlo = @min(@min(q1, q2), @min(q3, q4));
            const qhi = @max(@max(q1, q2), @max(q3, q4));
            const fin = widenRneBounds(a.fmt, qlo, qhi);
            out.lo = fin.lo;
            out.hi = fin.hi;
            out.may_pos_zero = out.may_pos_zero or fin.may_pos_zero;
            out.may_neg_zero = out.may_neg_zero or fin.may_neg_zero;
            out.may_pos_inf = out.may_pos_inf or fin.may_pos_inf;
            out.may_neg_inf = out.may_neg_inf or fin.may_neg_inf;
            out.may_nan = out.may_nan or fin.may_nan;
        }
        return out;
    }

    pub fn sqrt(a: FpAbsVal) FpAbsVal {
        const has_neg = a.may_neg_inf or (a.hasFinite() and a.lo < 0.0);
        var out: FpAbsVal = .{ .fmt = a.fmt };
        out.may_nan = a.may_nan or has_neg;
        out.may_pos_inf = a.may_pos_inf;
        out.may_neg_inf = false;
        out.may_neg_zero = a.may_neg_zero;
        out.may_pos_zero = a.may_pos_zero or (a.hasFinite() and a.lo <= 0.0 and a.hi >= 0.0);
        if (a.hasFinite() and a.hi >= 0.0) {
            const pos_lo = @max(0.0, a.lo);
            const fin = widenRneBounds(a.fmt, @sqrt(pos_lo), @sqrt(a.hi));
            out.lo = @max(0.0, fin.lo);
            out.hi = @max(0.0, fin.hi);
            out.may_pos_inf = out.may_pos_inf or fin.may_pos_inf;
            out.may_nan = out.may_nan or fin.may_nan;
        }
        return out;
    }

    pub fn roundToIntegral(a: FpAbsVal) FpAbsVal {
        var out: FpAbsVal = a;
        if (a.hasFinite()) {
            out.lo = @floor(a.lo);
            out.hi = @ceil(a.hi);
            if (out.lo <= 0.0 and out.hi >= 0.0) {
                out.may_pos_zero = true;
                out.may_neg_zero = true;
            }
        }
        return out;
    }

    pub fn minNum(a: FpAbsVal, b: FpAbsVal) FpAbsVal {
        std.debug.assert(a.fmt == b.fmt);
        var out = min(a, b);
        out.may_nan = a.may_nan and b.may_nan;
        if (b.may_nan and a.hasFinite()) {
            out.lo = if (out.hasFinite()) @min(out.lo, a.lo) else a.lo;
            out.hi = if (out.hasFinite()) @max(out.hi, a.hi) else a.hi;
        }
        if (a.may_nan and b.hasFinite()) {
            out.lo = if (out.hasFinite()) @min(out.lo, b.lo) else b.lo;
            out.hi = if (out.hasFinite()) @max(out.hi, b.hi) else b.hi;
        }
        if (b.may_nan) {
            out.may_pos_zero = out.may_pos_zero or a.may_pos_zero;
            out.may_pos_inf = out.may_pos_inf or a.may_pos_inf;
        }
        if (a.may_nan) {
            out.may_pos_zero = out.may_pos_zero or b.may_pos_zero;
            out.may_pos_inf = out.may_pos_inf or b.may_pos_inf;
        }
        return out;
    }

    pub fn maxNum(a: FpAbsVal, b: FpAbsVal) FpAbsVal {
        std.debug.assert(a.fmt == b.fmt);
        var out = max(a, b);
        out.may_nan = a.may_nan and b.may_nan;
        if (b.may_nan and a.hasFinite()) {
            out.lo = if (out.hasFinite()) @min(out.lo, a.lo) else a.lo;
            out.hi = if (out.hasFinite()) @max(out.hi, a.hi) else a.hi;
        }
        if (a.may_nan and b.hasFinite()) {
            out.lo = if (out.hasFinite()) @min(out.lo, b.lo) else b.lo;
            out.hi = if (out.hasFinite()) @max(out.hi, b.hi) else b.hi;
        }
        if (b.may_nan) {
            out.may_neg_zero = out.may_neg_zero or a.may_neg_zero;
            out.may_neg_inf = out.may_neg_inf or a.may_neg_inf;
        }
        if (a.may_nan) {
            out.may_neg_zero = out.may_neg_zero or b.may_neg_zero;
            out.may_neg_inf = out.may_neg_inf or b.may_neg_inf;
        }
        return out;
    }

    pub fn cast(self: FpAbsVal, dst_fmt: FpFormat) FpAbsVal {
        if (self.fmt == dst_fmt) return self;
        const dst_fi = dst_fmt.info();
        const mf = formatMaxFinite(dst_fmt);
        var out: FpAbsVal = .{ .fmt = dst_fmt };
        out.may_nan = dst_fi.has_nan and (self.may_nan or (!dst_fi.has_inf and (self.may_pos_inf or self.may_neg_inf)));
        out.may_pos_inf = dst_fi.has_inf and self.may_pos_inf;
        out.may_neg_inf = dst_fi.has_inf and self.may_neg_inf;
        out.may_pos_zero = self.may_pos_zero or (!dst_fi.has_nan and self.may_nan);
        out.may_neg_zero = self.may_neg_zero;
        if (self.hasFinite()) {
            const fin = widenRneBounds(dst_fmt, self.lo, self.hi);
            out.lo = fin.lo;
            out.hi = fin.hi;
            out.may_pos_zero = out.may_pos_zero or fin.may_pos_zero;
            out.may_neg_zero = out.may_neg_zero or fin.may_neg_zero;
            out.may_pos_inf = out.may_pos_inf or fin.may_pos_inf;
            out.may_neg_inf = out.may_neg_inf or fin.may_neg_inf;
            out.may_nan = out.may_nan or fin.may_nan;
        }
        if (!dst_fi.has_nan) {
            if (self.may_pos_inf) {
                out.lo = if (out.hasFinite()) @min(out.lo, mf) else mf;
                out.hi = if (out.hasFinite()) @max(out.hi, mf) else mf;
            }
            if (self.may_neg_inf) {
                out.lo = if (out.hasFinite()) @min(out.lo, -mf) else -mf;
                out.hi = if (out.hasFinite()) @max(out.hi, -mf) else -mf;
            }
        }
        return out;
    }

    pub fn castSatfinite(self: FpAbsVal, dst_fmt: FpFormat) FpAbsVal {
        var out = self.cast(dst_fmt);
        const dst_fi = dst_fmt.info();
        const mf = formatMaxFinite(dst_fmt);
        if (out.may_pos_inf or (!dst_fi.has_inf and dst_fi.has_nan and !self.may_nan and out.may_nan)) {
            out.lo = if (out.hasFinite()) @min(out.lo, -mf) else -mf;
            out.hi = if (out.hasFinite()) @max(out.hi, mf) else mf;
        }
        if (out.may_neg_inf) {
            out.lo = if (out.hasFinite()) @min(out.lo, -mf) else -mf;
            out.hi = if (out.hasFinite()) @max(out.hi, -mf) else -mf;
        }
        out.may_pos_inf = false;
        out.may_neg_inf = false;
        out.may_nan = dst_fi.has_nan and self.may_nan;
        return out;
    }
};

// ---------------------------------------------------------------------------
// Phase 10 (`v1.0.0`): Hybrid `FpAbsVal` + `SoftFloat` + Lazy `FpBuilder` Theory Engine (`QF_FP`)
// ---------------------------------------------------------------------------

pub const FpNodeId = u32;
pub const FpRmId = u32;

pub const FpTheoryEngine = struct {
    pub const RmNode = union(enum) {
        concrete: RoundingMode,
        symbolic_var: struct {
            var_idx: u32,
            cached_bv: ?BvVal = null,
        },
    };

    pub const RmUnaryPayload = struct { rm: FpRmId, a: FpNodeId };
    pub const RmBinPayload = struct { rm: FpRmId, a: FpNodeId, b: FpNodeId };
    pub const RmTernaryPayload = struct { rm: FpRmId, a: FpNodeId, b: FpNodeId, c: FpNodeId };
    pub const BinPayload = struct { a: FpNodeId, b: FpNodeId };
    pub const CastPayload = struct { rm: FpRmId, src: FpNodeId };

    pub const NodeOp = union(enum) {
        const_: u64,
        var_: u32,
        neg: FpNodeId,
        abs: FpNodeId,
        add: RmBinPayload,
        sub: RmBinPayload,
        mul: RmBinPayload,
        div: RmBinPayload,
        fma: RmTernaryPayload,
        sqrt: RmUnaryPayload,
        round_to_integral: RmUnaryPayload,
        min_num: BinPayload,
        max_num: BinPayload,
        cast: CastPayload,
        cast_satfinite: CastPayload,
        bv_bits: BvVal,
        bv_conv: struct { rm: FpRmId, src_bv: BvVal, is_signed: bool, satfinite: bool = false },
    };

    pub const Node = struct {
        fmt: FpFormat,
        op: NodeOp,
        cached_fp: ?FpVal = null,
    };

    pub const AtomKind = enum(u8) {
        smt_eq, // (= a b)
        fp_eq, // (fp.eq a b)
        fp_lt, // (fp.lt a b)
        fp_le, // (fp.leq a b)
        ulp_le, // ulpDistance(a, b) <= imm_ulps
        is_nan,
        is_inf,
        is_zero,
        is_normal,
        is_subnormal,
        is_neg,
        is_pos,
    };

    pub const Atom = struct {
        pos_lit_raw: u32,
        kind: AtomKind,
        a: FpNodeId,
        b: FpNodeId = 0,
        imm_ulps: u64 = 0,
        blasted: bool = false,
    };

    pub const Stats = struct {
        abs_pruned_unsat: u64 = 0,
        softfloat_witness_sat: u64 = 0,
        bitblast_fallbacks: u64 = 0,
    };

    allocator: std.mem.Allocator,
    rm_nodes: std.ArrayList(RmNode) = .empty,
    rm_var_count: u32 = 0,
    nodes: std.ArrayList(Node) = .empty,
    var_nodes: std.ArrayList(FpNodeId) = .empty,
    atoms: std.ArrayList(Atom) = .empty,
    enable_abs_pruning: bool = true,
    enable_softfloat_search: bool = true,
    stats: Stats = .{},

    pub fn init(allocator: std.mem.Allocator) FpTheoryEngine {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *FpTheoryEngine) void {
        self.rm_nodes.deinit(self.allocator);
        self.nodes.deinit(self.allocator);
        self.var_nodes.deinit(self.allocator);
        self.atoms.deinit(self.allocator);
    }

    pub fn reset(self: *FpTheoryEngine) void {
        self.rm_nodes.clearRetainingCapacity();
        self.rm_var_count = 0;
        self.nodes.clearRetainingCapacity();
        self.var_nodes.clearRetainingCapacity();
        self.atoms.clearRetainingCapacity();
        self.stats = .{};
    }

    pub fn mkRmConst(self: *FpTheoryEngine, rm: RoundingMode) std.mem.Allocator.Error!FpRmId {
        for (self.rm_nodes.items, 0..) |rn, idx| {
            if (rn == .concrete and rn.concrete == rm) return @intCast(idx);
        }
        const id: FpRmId = @intCast(self.rm_nodes.items.len);
        try self.rm_nodes.append(self.allocator, .{ .concrete = rm });
        return id;
    }

    pub fn mkRmVar(self: *FpTheoryEngine) std.mem.Allocator.Error!FpRmId {
        const id: FpRmId = @intCast(self.rm_nodes.items.len);
        const vidx = self.rm_var_count;
        try self.rm_nodes.append(self.allocator, .{ .symbolic_var = .{ .var_idx = vidx } });
        self.rm_var_count += 1;
        return id;
    }

    pub fn mkConst(self: *FpTheoryEngine, fmt: FpFormat, raw: u64) std.mem.Allocator.Error!FpNodeId {
        const masked = raw & SoftFloat.maskOf(fmt);
        for (self.nodes.items, 0..) |nd, idx| {
            if (nd.fmt == fmt and nd.op == .const_ and nd.op.const_ == masked) return @intCast(idx);
        }
        const id: FpNodeId = @intCast(self.nodes.items.len);
        try self.nodes.append(self.allocator, .{ .fmt = fmt, .op = .{ .const_ = masked } });
        return id;
    }

    pub fn mkVar(self: *FpTheoryEngine, fmt: FpFormat) std.mem.Allocator.Error!FpNodeId {
        const vidx: u32 = @intCast(self.var_nodes.items.len);
        const id: FpNodeId = @intCast(self.nodes.items.len);
        try self.nodes.append(self.allocator, .{ .fmt = fmt, .op = .{ .var_ = vidx } });
        errdefer _ = self.nodes.pop();
        try self.var_nodes.append(self.allocator, id);
        return id;
    }

    pub fn mkNode(self: *FpTheoryEngine, fmt: FpFormat, op: NodeOp) std.mem.Allocator.Error!FpNodeId {
        for (self.nodes.items, 0..) |nd, idx| {
            if (nd.fmt == fmt and std.meta.eql(nd.op, op)) return @intCast(idx);
        }
        const id: FpNodeId = @intCast(self.nodes.items.len);
        try self.nodes.append(self.allocator, .{ .fmt = fmt, .op = op });
        return id;
    }

    pub fn addAtom(self: *FpTheoryEngine, pos_lit_raw: u32, kind: AtomKind, a: FpNodeId, b: FpNodeId) std.mem.Allocator.Error!usize {
        for (self.atoms.items, 0..) |at, idx| {
            if (at.kind == kind and at.a == a and at.b == b and at.imm_ulps == 0) return idx;
        }
        const idx = self.atoms.items.len;
        try self.atoms.append(self.allocator, .{
            .pos_lit_raw = pos_lit_raw,
            .kind = kind,
            .a = a,
            .b = b,
        });
        return idx;
    }

    pub fn addUlpAtom(self: *FpTheoryEngine, pos_lit_raw: u32, a: FpNodeId, b: FpNodeId, max_ulps: u64) std.mem.Allocator.Error!usize {
        for (self.atoms.items, 0..) |at, idx| {
            if (at.kind == .ulp_le and at.a == a and at.b == b and at.imm_ulps == max_ulps) return idx;
        }
        const idx = self.atoms.items.len;
        try self.atoms.append(self.allocator, .{
            .pos_lit_raw = pos_lit_raw,
            .kind = .ulp_le,
            .a = a,
            .b = b,
            .imm_ulps = max_ulps,
        });
        return idx;
    }

    pub fn hasExternalBvNodes(self: *const FpTheoryEngine) bool {
        for (self.nodes.items) |nd| {
            if (nd.op == .bv_bits or nd.op == .bv_conv) return true;
        }
        return false;
    }

    fn maxRealUpper(d: FpAbsVal) ?f64 {
        if (d.may_pos_inf) return std.math.inf(f64);
        var best: ?f64 = null;
        if (d.hasFinite()) best = d.hi;
        if (d.may_pos_zero or d.may_neg_zero) {
            best = if (best) |b| @max(b, 0.0) else 0.0;
        }
        if (d.may_neg_inf and best == null) return -std.math.inf(f64);
        return best;
    }

    fn minRealLower(d: FpAbsVal) ?f64 {
        if (d.may_neg_inf) return -std.math.inf(f64);
        var best: ?f64 = null;
        if (d.hasFinite()) best = d.lo;
        if (d.may_pos_zero or d.may_neg_zero) {
            best = if (best) |b| @min(b, 0.0) else 0.0;
        }
        if (d.may_pos_inf and best == null) return std.math.inf(f64);
        return best;
    }

    fn tightenUpperReal(d: *FpAbsVal, ub: f64, strict: bool) void {
        d.may_nan = false;
        if (std.math.isInf(ub) and ub > 0.0) {
            if (strict) d.may_pos_inf = false;
            return;
        }
        d.may_pos_inf = false;
        if (std.math.isInf(ub) and ub < 0.0) {
            d.lo = 1.0;
            d.hi = -1.0;
            d.may_pos_zero = false;
            d.may_neg_zero = false;
            if (strict) d.may_neg_inf = false;
            return;
        }
        if (ub < 0.0 or (strict and ub == 0.0)) {
            d.may_pos_zero = false;
            d.may_neg_zero = false;
        }
        if (d.hasFinite()) {
            d.hi = @min(d.hi, ub);
            if (strict and d.lo == ub and d.hi == ub) {
                d.lo = 1.0;
                d.hi = -1.0;
            }
        }
    }

    fn tightenLowerReal(d: *FpAbsVal, lb: f64, strict: bool) void {
        d.may_nan = false;
        if (std.math.isInf(lb) and lb < 0.0) {
            if (strict) d.may_neg_inf = false;
            return;
        }
        d.may_neg_inf = false;
        if (std.math.isInf(lb) and lb > 0.0) {
            d.lo = 1.0;
            d.hi = -1.0;
            d.may_pos_zero = false;
            d.may_neg_zero = false;
            if (strict) d.may_pos_inf = false;
            return;
        }
        if (lb > 0.0 or (strict and lb == 0.0)) {
            d.may_pos_zero = false;
            d.may_neg_zero = false;
        }
        if (d.hasFinite()) {
            d.lo = @max(d.lo, lb);
            if (strict and d.lo == lb and d.hi == lb) {
                d.lo = 1.0;
                d.hi = -1.0;
            }
        }
    }

    fn evalNodeAbs(nd: Node, doms: []const FpAbsVal) FpAbsVal {
        return switch (nd.op) {
            .const_ => |raw| FpAbsVal.fromConst(nd.fmt, raw),
            .var_, .bv_bits, .bv_conv => domsOfFmtTop(nd.fmt),
            .neg => |a| doms[a].neg(),
            .abs => |a| doms[a].abs(),
            .add => |p| FpAbsVal.addAnyRm(doms[p.a], doms[p.b]),
            .sub => |p| FpAbsVal.addAnyRm(doms[p.a], doms[p.b].neg()),
            .mul => |p| FpAbsVal.mul(doms[p.a], doms[p.b]),
            .div => |p| FpAbsVal.div(doms[p.a], doms[p.b]),
            .fma => |p| FpAbsVal.addAnyRm(FpAbsVal.mul(doms[p.a], doms[p.b]), doms[p.c]),
            .sqrt => |p| FpAbsVal.sqrt(doms[p.a]),
            .round_to_integral => |p| FpAbsVal.roundToIntegral(doms[p.a]),
            .min_num => |p| FpAbsVal.minNum(doms[p.a], doms[p.b]),
            .max_num => |p| FpAbsVal.maxNum(doms[p.a], doms[p.b]),
            .cast => |p| doms[p.src].cast(nd.fmt),
            .cast_satfinite => |p| doms[p.src].castSatfinite(nd.fmt),
        };
    }

    fn domsOfFmtTop(fmt: FpFormat) FpAbsVal {
        return FpAbsVal.top(fmt);
    }

    /// Runs sound forward+backward `FpAbsVal` interval/sign/NaN tightening on active atoms.
    /// Populates `out_doms` (len `self.nodes.items.len`) and returns `true` iff `UNSAT` is proved!
    pub fn propagateAbstractDomains(
        self: *const FpTheoryEngine,
        active_idxs: []const usize,
        active_signs: []const bool,
        out_doms: []FpAbsVal,
    ) bool {
        for (self.nodes.items, 0..) |nd, idx| {
            out_doms[idx] = if (nd.op == .const_)
                FpAbsVal.fromConst(nd.fmt, nd.op.const_)
            else
                FpAbsVal.top(nd.fmt);
        }

        var pass: usize = 0;
        while (pass < 6) : (pass += 1) {
            // 1. Forward abstract evaluation:
            for (self.nodes.items, 0..) |nd, idx| {
                if (nd.op != .var_ and nd.op != .const_ and nd.op != .bv_bits and nd.op != .bv_conv) {
                    const fwd = evalNodeAbs(nd, out_doms);
                    out_doms[idx] = FpAbsVal.meet(out_doms[idx], fwd);
                }
                if (out_doms[idx].isEmpty()) return true;
            }

            // 2. Atom constraint tightening & contradiction check:
            for (active_idxs, active_signs) |aidx, sign| {
                const at = self.atoms.items[aidx];
                const da = &out_doms[at.a];
                switch (at.kind) {
                    .is_nan => {
                        if (sign) {
                            if (!da.may_nan) return true;
                            da.* = .{ .fmt = da.fmt, .may_nan = true };
                        } else {
                            da.may_nan = false;
                        }
                    },
                    .is_inf => {
                        if (sign) {
                            if (!da.may_pos_inf and !da.may_neg_inf) return true;
                            da.* = .{ .fmt = da.fmt, .may_pos_inf = da.may_pos_inf, .may_neg_inf = da.may_neg_inf };
                        } else {
                            da.may_pos_inf = false;
                            da.may_neg_inf = false;
                        }
                    },
                    .is_zero => {
                        const z_possible = da.may_pos_zero or da.may_neg_zero or (da.hasFinite() and da.lo <= 0.0 and da.hi >= 0.0);
                        if (sign) {
                            if (!z_possible) return true;
                            const pz = da.may_pos_zero or (da.hasFinite() and da.lo <= 0.0 and da.hi >= 0.0);
                            const nz = da.may_neg_zero or (da.hasFinite() and da.lo <= 0.0 and da.hi >= 0.0);
                            da.* = .{ .fmt = da.fmt, .lo = 0.0, .hi = 0.0, .may_pos_zero = pz, .may_neg_zero = nz };
                        } else {
                            da.may_pos_zero = false;
                            da.may_neg_zero = false;
                            if (da.hasFinite() and da.lo == 0.0 and da.hi == 0.0) {
                                da.lo = 1.0;
                                da.hi = -1.0;
                            }
                        }
                    },
                    .is_normal => {
                        if (sign) {
                            da.may_nan = false;
                            da.may_pos_inf = false;
                            da.may_neg_inf = false;
                            da.may_pos_zero = false;
                            da.may_neg_zero = false;
                            const fi = da.fmt.info();
                            const min_n = SoftFloat.toF64(da.fmt, @as(u64, 1) << @intCast(fi.frac_bits));
                            if (da.hasFinite() and da.lo > -min_n and da.hi < min_n) return true;
                        }
                    },
                    .is_subnormal => {
                        if (sign) {
                            da.may_nan = false;
                            da.may_pos_inf = false;
                            da.may_neg_inf = false;
                            da.may_pos_zero = false;
                            da.may_neg_zero = false;
                            const fi = da.fmt.info();
                            const max_sub = SoftFloat.toF64(da.fmt, fi.frac_all_ones);
                            if (!da.hasFinite()) return true;
                            da.lo = @max(da.lo, -max_sub);
                            da.hi = @min(da.hi, max_sub);
                        }
                    },
                    .is_pos => {
                        if (sign) {
                            da.may_nan = false;
                            da.may_neg_inf = false;
                            da.may_neg_zero = false;
                            if (da.hasFinite()) da.lo = @max(da.lo, 0.0);
                        } else {
                            // `!(fp.isPositive a)` => `a` is NaN, `-0.0`, or `< 0`!
                            da.may_pos_inf = false;
                            da.may_pos_zero = false;
                            if (da.hasFinite() and da.lo > 0.0) {
                                da.lo = 1.0;
                                da.hi = -1.0;
                            } else if (da.hasFinite()) {
                                da.hi = @min(da.hi, 0.0);
                                if (da.lo == 0.0 and da.hi == 0.0 and !da.may_neg_zero) {
                                    da.lo = 1.0;
                                    da.hi = -1.0;
                                }
                            }
                        }
                    },
                    .is_neg => {
                        if (sign) {
                            da.may_nan = false;
                            da.may_pos_inf = false;
                            da.may_pos_zero = false;
                            if (da.hasFinite()) da.hi = @min(da.hi, 0.0);
                        } else {
                            da.may_neg_inf = false;
                            da.may_neg_zero = false;
                            if (da.hasFinite() and da.hi < 0.0) {
                                da.lo = 1.0;
                                da.hi = -1.0;
                            } else if (da.hasFinite()) {
                                da.lo = @max(da.lo, 0.0);
                                if (da.lo == 0.0 and da.hi == 0.0 and !da.may_pos_zero) {
                                    da.lo = 1.0;
                                    da.hi = -1.0;
                                }
                            }
                        }
                    },
                    .smt_eq => {
                        const db = &out_doms[at.b];
                        if (sign) {
                            const m = FpAbsVal.meet(da.*, db.*);
                            da.* = m;
                            db.* = m;
                        } else if (at.a == at.b) {
                            return true;
                        }
                    },
                    .fp_eq => {
                        const db = &out_doms[at.b];
                        if (sign) {
                            da.may_nan = false;
                            db.may_nan = false;
                            const a_z = da.may_pos_zero or da.may_neg_zero or (da.hasFinite() and da.lo <= 0.0 and da.hi >= 0.0);
                            const b_z = db.may_pos_zero or db.may_neg_zero or (db.hasFinite() and db.lo <= 0.0 and db.hi >= 0.0);
                            var m = FpAbsVal.meet(da.*, db.*);
                            if (a_z and b_z) {
                                m.may_pos_zero = da.may_pos_zero or (da.hasFinite() and da.lo <= 0.0 and da.hi >= 0.0);
                                m.may_neg_zero = da.may_neg_zero or (da.hasFinite() and da.lo <= 0.0 and da.hi >= 0.0);
                            }
                            var mb = m;
                            if (a_z and b_z) {
                                mb.may_pos_zero = db.may_pos_zero or (db.hasFinite() and db.lo <= 0.0 and db.hi >= 0.0);
                                mb.may_neg_zero = db.may_neg_zero or (db.hasFinite() and db.lo <= 0.0 and db.hi >= 0.0);
                            }
                            da.* = m;
                            db.* = mb;
                        } else if (!da.may_nan and !db.may_nan) {
                            if (at.a == at.b) return true;
                        }
                    },
                    .fp_lt, .fp_le => {
                        const strict = (at.kind == .fp_lt);
                        const db = &out_doms[at.b];
                        if (sign) {
                            da.may_nan = false;
                            db.may_nan = false;
                            const b_ub = maxRealUpper(db.*) orelse return true;
                            tightenUpperReal(da, b_ub, strict);
                            const a_lb = minRealLower(da.*) orelse return true;
                            tightenLowerReal(db, a_lb, strict);
                        } else {
                            // `!(a < b)`: either `a` is NaN, `b` is NaN, or `a >= b`!
                            if (!da.may_nan and !db.may_nan) {
                                const neg_strict = !strict; // `!(a < b) => a >= b`; `!(a <= b) => a > b`
                                const b_lb = minRealLower(db.*) orelse return true;
                                tightenLowerReal(da, b_lb, neg_strict);
                                const a_ub = maxRealUpper(da.*) orelse return true;
                                tightenUpperReal(db, a_ub, neg_strict);
                            }
                        }
                    },
                    .ulp_le => {
                        const db = &out_doms[at.b];
                        if (!sign) {
                            // Asserting `ulpDistance(a, b) > max_ulps`:
                            if (at.a == at.b) return true;
                            if (da.canProveFinite() and db.canProveFinite() and da.hasFinite() and db.hasFinite()) {
                                const fmt = da.fmt;
                                const min_ab = @min(da.lo, db.lo);
                                const max_ab = @max(da.hi, db.hi);
                                const lo_b = SoftFloat.fromF64Rne(fmt, min_ab);
                                const hi_b = SoftFloat.fromF64Rne(fmt, max_ab);
                                if (SoftFloat.ulpDistance(fmt, lo_b, hi_b) <= at.imm_ulps) {
                                    return true;
                                }
                            }
                        } else {
                            if (!da.may_nan) db.may_nan = false;
                            if (!db.may_nan) da.may_nan = false;
                            if (!da.may_pos_inf) db.may_pos_inf = false;
                            if (!db.may_pos_inf) da.may_pos_inf = false;
                            if (!da.may_neg_inf) db.may_neg_inf = false;
                            if (!db.may_neg_inf) da.may_neg_inf = false;
                        }
                    },
                }
                if (out_doms[at.a].isEmpty()) return true;
                if (at.b < out_doms.len and out_doms[at.b].isEmpty()) return true;
            }

            // 3. Backward operator tightening (reverse topological order):
            var ridx = self.nodes.items.len;
            while (ridx > 0) {
                ridx -= 1;
                const nd = self.nodes.items[ridx];
                const dout = out_doms[ridx];
                if (dout.isEmpty()) return true;
                switch (nd.op) {
                    .neg => |u| {
                        out_doms[u] = FpAbsVal.meet(out_doms[u], dout.neg());
                        if (out_doms[u].isEmpty()) return true;
                    },
                    .abs => |u| {
                        if (!dout.may_nan) out_doms[u].may_nan = false;
                        if (!dout.may_pos_inf) {
                            out_doms[u].may_pos_inf = false;
                            out_doms[u].may_neg_inf = false;
                        }
                        if (!dout.may_pos_zero and !(dout.hasFinite() and dout.lo <= 0.0)) {
                            out_doms[u].may_pos_zero = false;
                            out_doms[u].may_neg_zero = false;
                        }
                        if (dout.hasFinite() and !dout.may_pos_inf and !dout.may_nan) {
                            if (out_doms[u].hasFinite()) {
                                out_doms[u].lo = @max(out_doms[u].lo, -dout.hi);
                                out_doms[u].hi = @min(out_doms[u].hi, dout.hi);
                            }
                        }
                        if (out_doms[u].isEmpty()) return true;
                    },
                    .sqrt => |p| {
                        if (!dout.may_nan) {
                            // `sqrt(u)` is NOT NaN => `u` cannot be NaN and cannot be `< 0` (`-0.0` IS allowed)!
                            out_doms[p.a].may_nan = false;
                            out_doms[p.a].may_neg_inf = false;
                            if (out_doms[p.a].hasFinite()) {
                                out_doms[p.a].lo = @max(out_doms[p.a].lo, 0.0);
                            }
                            if (out_doms[p.a].isEmpty()) return true;
                        }
                    },
                    .add, .sub, .mul, .div => |p| {
                        if (!dout.may_nan) {
                            out_doms[p.a].may_nan = false;
                            out_doms[p.b].may_nan = false;
                            if (out_doms[p.a].isEmpty() or out_doms[p.b].isEmpty()) return true;
                        }
                    },
                    .fma => |p| {
                        if (!dout.may_nan) {
                            out_doms[p.a].may_nan = false;
                            out_doms[p.b].may_nan = false;
                            out_doms[p.c].may_nan = false;
                            if (out_doms[p.a].isEmpty() or out_doms[p.b].isEmpty() or out_doms[p.c].isEmpty()) return true;
                        }
                    },
                    .cast => |p| {
                        if (!dout.may_nan and nd.fmt.info().has_nan) {
                            out_doms[p.src].may_nan = false;
                            if (!nd.fmt.info().has_inf) {
                                out_doms[p.src].may_pos_inf = false;
                                out_doms[p.src].may_neg_inf = false;
                            }
                            if (out_doms[p.src].isEmpty()) return true;
                        }
                    },
                    .cast_satfinite => |p| {
                        if (!dout.may_nan and nd.fmt.info().has_nan) {
                            out_doms[p.src].may_nan = false;
                            if (out_doms[p.src].isEmpty()) return true;
                        }
                    },
                    else => {},
                }
            }
        }
        return false;
    }

    pub fn evalSoftFloatDag(
        self: *const FpTheoryEngine,
        var_vals: []const u64,
        rm_var_vals: []const RoundingMode,
        out_node_vals: []u64,
    ) void {
        for (self.nodes.items, 0..) |nd, idx| {
            out_node_vals[idx] = switch (nd.op) {
                .const_ => |raw| raw,
                .var_ => |vidx| var_vals[vidx] & SoftFloat.maskOf(nd.fmt),
                .neg => |a| SoftFloat.neg(nd.fmt, out_node_vals[a]),
                .abs => |a| SoftFloat.abs(nd.fmt, out_node_vals[a]),
                .add => |p| SoftFloat.addRm(self.resolveRm(p.rm, rm_var_vals), nd.fmt, out_node_vals[p.a], out_node_vals[p.b]),
                .sub => |p| SoftFloat.subRm(self.resolveRm(p.rm, rm_var_vals), nd.fmt, out_node_vals[p.a], out_node_vals[p.b]),
                .mul => |p| SoftFloat.mulRm(self.resolveRm(p.rm, rm_var_vals), nd.fmt, out_node_vals[p.a], out_node_vals[p.b]),
                .div => |p| SoftFloat.divRm(self.resolveRm(p.rm, rm_var_vals), nd.fmt, out_node_vals[p.a], out_node_vals[p.b]),
                .fma => |p| SoftFloat.fmaRm(self.resolveRm(p.rm, rm_var_vals), nd.fmt, out_node_vals[p.a], out_node_vals[p.b], out_node_vals[p.c]),
                .sqrt => |p| SoftFloat.sqrtRm(self.resolveRm(p.rm, rm_var_vals), nd.fmt, out_node_vals[p.a]),
                .round_to_integral => |p| SoftFloat.roundToIntegralRm(self.resolveRm(p.rm, rm_var_vals), nd.fmt, out_node_vals[p.a]),
                .min_num => |p| SoftFloat.minNum(nd.fmt, out_node_vals[p.a], out_node_vals[p.b]),
                .max_num => |p| SoftFloat.maxNum(nd.fmt, out_node_vals[p.a], out_node_vals[p.b]),
                .cast => |p| SoftFloat.castRm(self.resolveRm(p.rm, rm_var_vals), self.nodes.items[p.src].fmt, out_node_vals[p.src], nd.fmt),
                .cast_satfinite => |p| SoftFloat.castRmPolicy(self.resolveRm(p.rm, rm_var_vals), self.nodes.items[p.src].fmt, out_node_vals[p.src], nd.fmt, .satfinite),
                .bv_bits, .bv_conv => 0,
            };
        }
    }

    fn resolveRm(self: *const FpTheoryEngine, rm_id: FpRmId, rm_var_vals: []const RoundingMode) RoundingMode {
        return switch (self.rm_nodes.items[rm_id]) {
            .concrete => |c| c,
            .symbolic_var => |sv| rm_var_vals[sv.var_idx],
        };
    }

    pub fn evalAtomSoftFloat(self: *const FpTheoryEngine, at: Atom, node_vals: []const u64) bool {
        const fmt = self.nodes.items[at.a].fmt;
        const va = node_vals[at.a];
        const vb = if (at.b < node_vals.len) node_vals[at.b] else 0;
        return switch (at.kind) {
            .smt_eq => SoftFloat.smtEq(fmt, va, vb),
            .fp_eq => SoftFloat.ieeeEq(fmt, va, vb),
            .fp_lt => SoftFloat.lt(fmt, va, vb),
            .fp_le => SoftFloat.le(fmt, va, vb),
            .ulp_le => SoftFloat.ulpDistance(fmt, va, vb) <= at.imm_ulps,
            .is_nan => SoftFloat.isNaN(fmt, va),
            .is_inf => SoftFloat.isInf(fmt, va),
            .is_zero => SoftFloat.isZero(fmt, va),
            .is_normal => blk: {
                const cls = SoftFloat.classify(fmt, va);
                break :blk cls == .pos_norm or cls == .neg_norm;
            },
            .is_subnormal => SoftFloat.isSubnormal(fmt, va),
            .is_pos => !SoftFloat.isNaN(fmt, va) and SoftFloat.signBit(fmt, va) == 0,
            .is_neg => !SoftFloat.isNaN(fmt, va) and SoftFloat.signBit(fmt, va) == 1,
        };
    }

    fn nodeDependsOnVar(self: *const FpTheoryEngine, nid: FpNodeId, target_vidx: u32) bool {
        const nd = self.nodes.items[nid];
        return switch (nd.op) {
            .const_, .bv_bits, .bv_conv => false,
            .var_ => |v| v == target_vidx,
            .neg, .abs => |a| self.nodeDependsOnVar(a, target_vidx),
            .sqrt, .round_to_integral => |p| self.nodeDependsOnVar(p.a, target_vidx),
            .cast, .cast_satfinite => |p| self.nodeDependsOnVar(p.src, target_vidx),
            .min_num, .max_num => |p| self.nodeDependsOnVar(p.a, target_vidx) or self.nodeDependsOnVar(p.b, target_vidx),
            .add, .sub, .mul, .div => |p| self.nodeDependsOnVar(p.a, target_vidx) or self.nodeDependsOnVar(p.b, target_vidx),
            .fma => |p| self.nodeDependsOnVar(p.a, target_vidx) or self.nodeDependsOnVar(p.b, target_vidx) or self.nodeDependsOnVar(p.c, target_vidx),
        };
    }

    /// Searches for an exact 0-ULP `SoftFloat` witness satisfying all active atoms (`SAT` fast path!).
    pub fn tryFindSoftFloatWitness(
        self: *const FpTheoryEngine,
        active_idxs: []const usize,
        active_signs: []const bool,
        abs_doms: []const FpAbsVal,
        out_node_vals: []u64,
        out_rm_vals: []RoundingMode,
    ) std.mem.Allocator.Error!bool {
        if (self.hasExternalBvNodes()) return false;
        const nv = self.var_nodes.items.len;
        const var_vals = try self.allocator.alloc(u64, nv);
        defer self.allocator.free(var_vals);
        @memset(var_vals, 0);
        @memset(out_rm_vals, .rne);

        // Detect functional equality definitions `v = rhs` where `rhs` doesn't depend on `v`:
        const def_rhs = try self.allocator.alloc(?FpNodeId, nv);
        defer self.allocator.free(def_rhs);
        @memset(def_rhs, null);
        for (active_idxs, active_signs) |aidx, sign| {
            if (!sign) continue;
            const at = self.atoms.items[aidx];
            if (at.kind == .smt_eq or at.kind == .fp_eq) {
                const na = self.nodes.items[at.a];
                const nb = self.nodes.items[at.b];
                if (na.op == .var_ and def_rhs[na.op.var_] == null and !self.nodeDependsOnVar(at.b, na.op.var_)) {
                    def_rhs[na.op.var_] = at.b;
                } else if (nb.op == .var_ and def_rhs[nb.op.var_] == null and !self.nodeDependsOnVar(at.a, nb.op.var_)) {
                    def_rhs[nb.op.var_] = at.a;
                }
            }
        }

        const all_rms = [_]RoundingMode{ .rne, .rtp, .rtn, .rtz, .rna };
        var prng = std.Random.DefaultPrng.init(0x9E37_79B9_7F4A_7C15);
        const rnd = prng.random();

        const total_trials: usize = if (nv == 0 and self.rm_var_count == 0) 1 else 160;
        var trial: usize = 0;
        while (trial < total_trials) : (trial += 1) {
            for (0..self.rm_var_count) |rv| {
                out_rm_vals[rv] = if (trial < all_rms.len) all_rms[trial] else all_rms[rnd.uintLessThan(usize, all_rms.len)];
            }
            for (0..nv) |vi| {
                const vnode = self.var_nodes.items[vi];
                const fmt = self.nodes.items[vnode].fmt;
                const d = abs_doms[vnode];
                var_vals[vi] = sampleDomainValue(fmt, d, trial, vi, rnd);
            }

            // Propagate directed equality definitions up to `nv + 1` sweeps:
            self.evalSoftFloatDag(var_vals, out_rm_vals, out_node_vals);
            var sweep: usize = 0;
            while (sweep < nv) : (sweep += 1) {
                var changed = false;
                for (0..nv) |vi| {
                    if (def_rhs[vi]) |rhs_id| {
                        if (var_vals[vi] != out_node_vals[rhs_id]) {
                            var_vals[vi] = out_node_vals[rhs_id];
                            changed = true;
                        }
                    }
                }
                if (!changed) break;
                self.evalSoftFloatDag(var_vals, out_rm_vals, out_node_vals);
            }

            var all_ok = true;
            for (active_idxs, active_signs) |aidx, sign| {
                if (self.evalAtomSoftFloat(self.atoms.items[aidx], out_node_vals) != sign) {
                    all_ok = false;
                    break;
                }
            }
            if (all_ok) return true;
        }
        return false;
    }

    fn sampleDomainValue(fmt: FpFormat, d: FpAbsVal, trial: usize, vi: usize, rnd: std.Random) u64 {
        const fi = fmt.info();
        const bsamples = SoftFloat.boundarySamples(fmt);
        if (trial == 0) {
            if (d.hasFinite()) {
                const mid = 0.5 * d.lo + 0.5 * d.hi;
                if (!std.math.isNan(mid) and !std.math.isInf(mid)) return SoftFloat.fromF64Rne(fmt, mid);
            }
            if (d.may_pos_zero) return fi.pos_zero;
            if (d.may_neg_zero) return fi.neg_zero;
            if (d.may_pos_inf) return fi.pos_inf;
            if (d.may_neg_inf) return fi.neg_inf;
            if (d.may_nan) return fi.canonical_qnan;
        } else if (trial == 1 and d.hasFinite()) {
            return SoftFloat.fromF64Rne(fmt, d.lo);
        } else if (trial == 2 and d.hasFinite()) {
            return SoftFloat.fromF64Rne(fmt, d.hi);
        } else if (trial >= 3 and trial < 3 + bsamples.len) {
            return bsamples[(trial - 3 + vi * 3) % bsamples.len];
        }
        if (d.hasFinite()) {
            const lo_c = @max(d.lo, -1.0e12);
            const hi_c = @min(d.hi, 1.0e12);
            if (lo_c <= hi_c) {
                const u = rnd.float(f64);
                const val = lo_c + u * (hi_c - lo_c);
                return SoftFloat.fromF64Rne(fmt, val);
            }
        }
        return bsamples[rnd.uintLessThan(usize, bsamples.len)];
    }

    pub fn ensureRmLowered(self: *FpTheoryEngine, fp_b: *FpBuilder, rm_id: FpRmId) FpError!RmVal {
        switch (self.rm_nodes.items[rm_id]) {
            .concrete => |c| return .{ .concrete = c },
            .symbolic_var => |*sv| {
                if (sv.cached_bv) |cb| return .{ .symbolic = cb };
                const b = try fp_b.bvb.bvFresh(3);
                sv.cached_bv = b;
                return .{ .symbolic = b };
            },
        }
    }

    pub fn ensureNodeLowered(self: *FpTheoryEngine, fp_b: *FpBuilder, nid: FpNodeId) FpError!FpVal {
        if (self.nodes.items[nid].cached_fp) |cf| return cf;
        const nd = self.nodes.items[nid];
        const built: FpVal = switch (nd.op) {
            .const_ => |raw| try FpBuilder.fpConst(nd.fmt, raw),
            .var_ => try fp_b.fpFresh(nd.fmt),
            .neg => |a| FpBuilder.fpNeg(try self.ensureNodeLowered(fp_b, a)),
            .abs => |a| FpBuilder.fpAbs(try self.ensureNodeLowered(fp_b, a)),
            .add => |p| try fp_b.fpAddRm(try self.ensureRmLowered(fp_b, p.rm), try self.ensureNodeLowered(fp_b, p.a), try self.ensureNodeLowered(fp_b, p.b)),
            .sub => |p| try fp_b.fpSubRm(try self.ensureRmLowered(fp_b, p.rm), try self.ensureNodeLowered(fp_b, p.a), try self.ensureNodeLowered(fp_b, p.b)),
            .mul => |p| try fp_b.fpMulRm(try self.ensureRmLowered(fp_b, p.rm), try self.ensureNodeLowered(fp_b, p.a), try self.ensureNodeLowered(fp_b, p.b)),
            .div => |p| try fp_b.fpDivRm(try self.ensureRmLowered(fp_b, p.rm), try self.ensureNodeLowered(fp_b, p.a), try self.ensureNodeLowered(fp_b, p.b)),
            .fma => |p| try fp_b.fpFmaRm(try self.ensureRmLowered(fp_b, p.rm), try self.ensureNodeLowered(fp_b, p.a), try self.ensureNodeLowered(fp_b, p.b), try self.ensureNodeLowered(fp_b, p.c)),
            .sqrt => |p| try fp_b.fpSqrtRm(try self.ensureRmLowered(fp_b, p.rm), try self.ensureNodeLowered(fp_b, p.a)),
            .round_to_integral => |p| try fp_b.fpRoundToIntegralRm(try self.ensureRmLowered(fp_b, p.rm), try self.ensureNodeLowered(fp_b, p.a)),
            .min_num => |p| try fp_b.fpMinNum(try self.ensureNodeLowered(fp_b, p.a), try self.ensureNodeLowered(fp_b, p.b)),
            .max_num => |p| try fp_b.fpMaxNum(try self.ensureNodeLowered(fp_b, p.a), try self.ensureNodeLowered(fp_b, p.b)),
            .cast => |p| try fp_b.fpCastRm(try self.ensureRmLowered(fp_b, p.rm), try self.ensureNodeLowered(fp_b, p.src), nd.fmt),
            .cast_satfinite => |p| try fp_b.fpCastRmPolicy(try self.ensureRmLowered(fp_b, p.rm), try self.ensureNodeLowered(fp_b, p.src), nd.fmt, .satfinite),
            .bv_bits => |b| try FpBuilder.fpFromBits(nd.fmt, b),
            .bv_conv => |p| try fp_b.fpFromBvIntRmPolicy(try self.ensureRmLowered(fp_b, p.rm), p.src_bv, p.is_signed, nd.fmt, if (p.satfinite) .satfinite else .ieee_or_nan),
        };
        self.nodes.items[nid].cached_fp = built;
        return built;
    }

    pub fn lowerAtomToAig(self: *FpTheoryEngine, fp_b: *FpBuilder, atom_idx: usize) FpError!AigLit {
        const at = self.atoms.items[atom_idx];
        const va = try self.ensureNodeLowered(fp_b, at.a);
        return switch (at.kind) {
            .smt_eq => fp_b.fpCanonicalEq(va, try self.ensureNodeLowered(fp_b, at.b)),
            .fp_eq => fp_b.fpEq(va, try self.ensureNodeLowered(fp_b, at.b)),
            .fp_lt => fp_b.fpLt(va, try self.ensureNodeLowered(fp_b, at.b)),
            .fp_le => fp_b.fpLe(va, try self.ensureNodeLowered(fp_b, at.b)),
            .ulp_le => fp_b.fpUlpLe(va, try self.ensureNodeLowered(fp_b, at.b), at.imm_ulps),
            .is_nan => fp_b.fpIsNaN(va),
            .is_inf => fp_b.fpIsInf(va),
            .is_zero => fp_b.fpIsZero(va),
            .is_normal => fp_b.fpIsNormal(va),
            .is_subnormal => fp_b.fpIsSubnormal(va),
            .is_pos => fp_b.fpIsPositive(va),
            .is_neg => fp_b.fpIsNegative(va),
        };
    }
};

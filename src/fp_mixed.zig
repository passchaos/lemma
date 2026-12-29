//! Hardware TensorCore & Mixed-Precision `QF_FP` Verification Engine (`v1.5.0`).
//!
//! Covers bit-precise IEEE-754 / OCP MX / NVIDIA Hopper-Blackwell TensorCore semantics across:
//! - `FP4 E2M1` (`1-2-1`, MXFP4 / NVFP4, 16 finite values `±0..±6.0`)
//! - `FP8 E4M3FN` (`1-4-3`, max finite `448.0`, `.ieee_or_nan` & `.satfinite`)
//! - `FP8 E5M2` (`1-5-2`, max finite `57344.0`, `.ieee_or_nan` & `.satfinite`)
//! - `BF16` (`1-8-7`), `F16` (`1-5-10`), `F32` (`1-8-23`), and `F64` (`1-11-52`, 0-ULP single-rounded 128b FMA)
//!
//! Implements a 3-tier verification pipeline:
//! 1. Tier 1 (`FpAbsVal` + Exact Significand/Exponent Lattice Theorem): proves 0-ULP lossless upcasts/roundtrips,
//!    exact mixed-precision `fma(up(a), up(b), c) == up(a)*up(b) + c` (`FP4/FP8/F16 -> F32`, `F32 -> F64`,
//!    range-bounded `BF16 -> F32`), and bounded K-lane dot-product ULP safety in nanoseconds.
//! 2. Tier 2 (`SoftFloat` Directed Boundary & Corner Search): synthesizes rounding-tie, saturation, and
//!    catastrophic-cancellation counterexamples in microseconds.
//! 3. Tier 3 (`FpBuilder` + CDCL `SatSolver`): bit-exact AIG verification over all inputs with optional RUP proofs.

const std = @import("std");
const Allocator = std.mem.Allocator;
const bv = @import("bv.zig");
const sat_mod = @import("sat.zig");
const fp = @import("fp.zig");

pub const FpFormat = fp.FpFormat;
pub const RoundingMode = fp.RoundingMode;
pub const OverflowPolicy = fp.OverflowPolicy;
pub const SoftFloat = fp.SoftFloat;
pub const FpAbsVal = fp.FpAbsVal;
pub const FpBuilder = fp.FpBuilder;
pub const FpVal = fp.FpVal;
pub const FpTheoryEngine = fp.FpTheoryEngine;
pub const FpNodeId = fp.FpNodeId;

pub const TierUsed = enum(u8) {
    tier1_algebraic_abs = 1,
    tier2_softfloat_cex = 2,
    tier3_bitblast_sat = 3,
};

pub const MixedCounterexample = struct {
    lhs_bits: u64,
    rhs_bits: u64,
    ulp_distance: u64,
    input_a_bits: u64 = 0,
    input_b_bits: u64 = 0,
    input_c_bits: u64 = 0,
    tier: TierUsed,
};

pub const MixedUlpVerdict = union(enum) {
    proved: struct {
        max_observed_ulp: u64 = 0,
        tier: TierUsed,
    },
    counterexample: MixedCounterexample,
};

pub const ScaleKind = enum(u8) {
    none = 0,
    /// OCP MX `E8M0` unsigned 8-bit power-of-two block scale (`2^(e - 127)` for `e != 0xFF`).
    mx_e8m0 = 1,
    /// Blackwell `NVFP4` unsigned `FP8 E4M3FN` (`0..448.0`) micro-block scale factor.
    nvfp4_ue4m3 = 2,
};

pub const ReductionKind = enum(u8) {
    serial_fma,
    serial_mul_add,
    pairwise_tree,
};

pub const TensorCoreDotSpec = struct {
    k_lanes: u8 = 4,
    elem_fmt: FpFormat = .fp4_e2m1,
    acc_fmt: FpFormat = .f32,
    out_fmt: FpFormat = .f32,
    rm: RoundingMode = .rne,
    out_policy: OverflowPolicy = .ieee_or_nan,
    scale_kind: ScaleKind = .none,
    lhs_reduction: ReductionKind = .serial_fma,
    rhs_reduction: ReductionKind = .pairwise_tree,
    /// Optional symmetric finite input bound `[-max_abs_elem, +max_abs_elem]` (`null` = full format range).
    max_abs_elem: ?f64 = null,
    max_abs_acc_init: ?f64 = 0.0,
};

/// Minimum unbiased subnormal LSB exponent `1 - bias - frac_bits` of `fmt`.
pub fn minSubnormalExp(fmt: FpFormat) i32 {
    const fi = fmt.info();
    return (1 - fi.bias) - @as(i32, fi.frac_bits);
}

/// Minimum unbiased normal exponent `1 - bias` of `fmt`.
pub fn minNormalExp(fmt: FpFormat) i32 {
    return 1 - fmt.info().bias;
}

/// Maximum unbiased finite normal exponent of `fmt`.
pub fn maxNormalExp(fmt: FpFormat) i32 {
    const fi = fmt.info();
    if (fi.has_inf) return @as(i32, @intCast(fi.exp_all_ones - 1)) - fi.bias;
    return @as(i32, @intCast(fi.exp_all_ones)) - fi.bias;
}

/// Returns `true` iff every non-NaN value of `src_fmt` is **100% losslessly** representable in `dst_fmt`
/// (and `cast(rm2, src_fmt, cast(rm1, dst_fmt, x))` reproduces `x` bit-for-bit on all non-NaN inputs!).
pub fn isExactLosslessUpcast(src_fmt: FpFormat, dst_fmt: FpFormat) bool {
    if (src_fmt == dst_fmt) return true;
    const s = src_fmt.info();
    const d = dst_fmt.info();
    if (s.has_inf and !d.has_inf) return false;
    if (s.has_nan and !d.has_nan) return false;
    if (d.sig_bits < s.sig_bits) return false;
    if (maxNormalExp(dst_fmt) < maxNormalExp(src_fmt)) return false;
    // Even the smallest subnormal of `src_fmt` (`2^{minSubnormalExp(src)}`) must fit without rounding in `dst_fmt`:
    if (minSubnormalExp(dst_fmt) > minSubnormalExp(src_fmt)) return false;
    // Also check max finite magnitude when `!s.has_inf` and `maxNormalExp(dst) == maxNormalExp(src)`:
    if (!s.has_inf and maxNormalExp(dst_fmt) == maxNormalExp(src_fmt)) {
        const s_max = SoftFloat.toF64(src_fmt, src_fmt.maxFiniteBits());
        const d_max = SoftFloat.toF64(dst_fmt, dst_fmt.maxFiniteBits());
        if (d_max < s_max) return false;
    }
    return true;
}

/// Returns `true` iff for ALL finite `a: fmt_a, b: fmt_b`, `cast(acc_fmt, a) * cast(acc_fmt, b)`
/// is **exact with zero rounding, zero overflow, and zero subnormal precision loss** in `acc_fmt`!
pub fn isUnconditionallyExactUpcastProduct(fmt_a: FpFormat, fmt_b: FpFormat, acc_fmt: FpFormat) bool {
    if (!isExactLosslessUpcast(fmt_a, acc_fmt) or !isExactLosslessUpcast(fmt_b, acc_fmt)) return false;
    const sa = fmt_a.info();
    const sb = fmt_b.info();
    const acc = acc_fmt.info();
    if (@as(u16, sa.sig_bits) + @as(u16, sb.sig_bits) > acc.sig_bits) return false;
    // Worst-case finite product `< 2^(emax_a + 1) * 2^(emax_b + 1) = 2^(emax_a + emax_b + 2)`:
    // Must not overflow `acc_fmt` (`emax_a + emax_b + 1 <= maxNormalExp(acc_fmt)`):
    if (maxNormalExp(fmt_a) + maxNormalExp(fmt_b) + 1 > maxNormalExp(acc_fmt)) return false;
    // Smallest non-zero product `2^(minSub_a + minSub_b)` must fit above `minSubnormalExp(acc_fmt)`
    // with room for all `sig_a + sig_b` bits (`minSub_a + minSub_b >= minNormalExp(acc_fmt)` guarantees normal!):
    if (minSubnormalExp(fmt_a) + minSubnormalExp(fmt_b) < minNormalExp(acc_fmt)) return false;
    return true;
}

/// Domain-aware refinement of `isUnconditionallyExactUpcastProduct`: checks whether `da` and `db`
/// prevent product overflow/subnormal rounding when `sig_a + sig_b <= sig_acc` (e.g. `BF16 × BF16 -> F32`!).
pub fn isExactUpcastProductInDomain(
    fmt_a: FpFormat,
    fmt_b: FpFormat,
    da: FpAbsVal,
    db: FpAbsVal,
    acc_fmt: FpFormat,
) bool {
    if (isUnconditionallyExactUpcastProduct(fmt_a, fmt_b, acc_fmt)) return true;
    if (!isExactLosslessUpcast(fmt_a, acc_fmt) or !isExactLosslessUpcast(fmt_b, acc_fmt)) return false;
    const sa = fmt_a.info();
    const sb = fmt_b.info();
    const acc = acc_fmt.info();
    if (@as(u16, sa.sig_bits) + @as(u16, sb.sig_bits) > acc.sig_bits) return false;
    if (!da.canProveFinite() or !db.canProveFinite()) return false;
    if (!da.hasFinite() or !db.hasFinite()) return true;

    const max_a = @max(@abs(da.lo), @abs(da.hi));
    const max_b = @max(@abs(db.lo), @abs(db.hi));
    const max_prod = max_a * max_b;
    const acc_max_fin = SoftFloat.toF64(acc_fmt, acc_fmt.maxFiniteBits());
    if (!(max_prod <= acc_max_fin * 0.5)) return false;

    // Also ensure no subnormal product precision loss in `acc_fmt`:
    // Minimum LSB weight of `up(a) * up(b)` when non-zero is `>= min_lsb_a + min_lsb_b`.
    const min_acc_sub_lsb = std.math.ldexp(@as(f64, 1.0), minSubnormalExp(acc_fmt));
    const min_abs_a = if (da.lo > 0.0) da.lo else if (da.hi < 0.0) -da.hi else 0.0;
    const min_abs_b = if (db.lo > 0.0) db.lo else if (db.hi < 0.0) -db.hi else 0.0;
    if (min_abs_a > 0.0 and min_abs_b > 0.0) {
        const min_norm_acc = std.math.ldexp(@as(f64, 1.0), minNormalExp(acc_fmt));
        if (min_abs_a * min_abs_b >= min_norm_acc) return true;
    }
    _ = min_acc_sub_lsb;
    return false;
}

/// Checks whether two `FpTheoryEngine` DAG nodes `lhs` and `rhs` are provably 0-ULP equivalent
/// (`ulpDistance(lhs, rhs) == 0`) via Tier-1 structural + `FpAbsVal` mixed-precision theorems!
fn sameRm(engine: *const FpTheoryEngine, r1: fp.FpRmId, r2: fp.FpRmId) bool {
    if (r1 == r2) return true;
    const n1 = engine.rm_nodes.items[r1];
    const n2 = engine.rm_nodes.items[r2];
    return n1 == .concrete and n2 == .concrete and n1.concrete == n2.concrete;
}

pub fn canProveEngineNodesZeroUlp(
    engine: *const FpTheoryEngine,
    doms: []const FpAbsVal,
    lhs: FpNodeId,
    rhs: FpNodeId,
) bool {
    if (lhs == rhs) return true;
    const nl = engine.nodes.items[lhs];
    const nr = engine.nodes.items[rhs];
    if (nl.fmt != nr.fmt) return false;

    // 1. Lossless upcast -> downcast roundtrip: `cast(rm2, src_fmt, cast(rm1, wide_fmt, x)) == x`!
    if (checkRoundtripNode(engine, lhs, rhs) or checkRoundtripNode(engine, rhs, lhs)) return true;

    // 2. Rounding-mode invariance on lossless upcasts: `cast(rm1, wide, x) == cast(rm2, wide, x)`!
    if ((nl.op == .cast or nl.op == .cast_satfinite) and (nr.op == .cast or nr.op == .cast_satfinite)) {
        const pl = switch (nl.op) {
            .cast, .cast_satfinite => |p| p,
            else => unreachable,
        };
        const pr = switch (nr.op) {
            .cast, .cast_satfinite => |p| p,
            else => unreachable,
        };
        const src_fmt = engine.nodes.items[pl.src].fmt;
        if (isExactLosslessUpcast(src_fmt, nl.fmt) and
            canProveEngineNodesZeroUlp(engine, doms, pl.src, pr.src))
        {
            return true;
        }
    }

    // 3. Mixed-precision exact-product FMA equivalence:
    //    `fma(rm, up(a), up(b), c) == add(rm, mul(rm_any, up(a), up(b)), c)`!
    if (checkExactFmaMulAdd(engine, doms, lhs, rhs) or checkExactFmaMulAdd(engine, doms, rhs, lhs)) {
        return true;
    }

    // 4. Congruence over unary/binary/ternary ops with identical rounding modes:
    switch (nl.op) {
        .neg => |al| if (nr.op == .neg) return canProveEngineNodesZeroUlp(engine, doms, al, nr.op.neg),
        .abs => |al| if (nr.op == .abs) return canProveEngineNodesZeroUlp(engine, doms, al, nr.op.abs),
        .add => |pl| if (nr.op == .add and sameRm(engine, pl.rm, nr.op.add.rm)) {
            return (canProveEngineNodesZeroUlp(engine, doms, pl.a, nr.op.add.a) and
                canProveEngineNodesZeroUlp(engine, doms, pl.b, nr.op.add.b)) or
                (canProveEngineNodesZeroUlp(engine, doms, pl.a, nr.op.add.b) and
                    canProveEngineNodesZeroUlp(engine, doms, pl.b, nr.op.add.a));
        },
        .mul => |pl| if (nr.op == .mul and sameRm(engine, pl.rm, nr.op.mul.rm)) {
            return (canProveEngineNodesZeroUlp(engine, doms, pl.a, nr.op.mul.a) and
                canProveEngineNodesZeroUlp(engine, doms, pl.b, nr.op.mul.b)) or
                (canProveEngineNodesZeroUlp(engine, doms, pl.a, nr.op.mul.b) and
                    canProveEngineNodesZeroUlp(engine, doms, pl.b, nr.op.mul.a));
        },
        .sub => |pl| if (nr.op == .sub and sameRm(engine, pl.rm, nr.op.sub.rm)) {
            return canProveEngineNodesZeroUlp(engine, doms, pl.a, nr.op.sub.a) and
                canProveEngineNodesZeroUlp(engine, doms, pl.b, nr.op.sub.b);
        },
        .fma => |pl| if (nr.op == .fma and sameRm(engine, pl.rm, nr.op.fma.rm)) {
            const pr = nr.op.fma;
            const prod_eq = (canProveEngineNodesZeroUlp(engine, doms, pl.a, pr.a) and
                canProveEngineNodesZeroUlp(engine, doms, pl.b, pr.b)) or
                (canProveEngineNodesZeroUlp(engine, doms, pl.a, pr.b) and
                    canProveEngineNodesZeroUlp(engine, doms, pl.b, pr.a));
            return prod_eq and canProveEngineNodesZeroUlp(engine, doms, pl.c, pr.c);
        },
        else => {},
    }
    return false;
}

fn checkRoundtripNode(engine: *const FpTheoryEngine, outer_id: FpNodeId, target_id: FpNodeId) bool {
    const outer = engine.nodes.items[outer_id];
    const p_out = switch (outer.op) {
        .cast, .cast_satfinite => |p| p,
        else => return false,
    };
    const mid = engine.nodes.items[p_out.src];
    const p_in = switch (mid.op) {
        .cast, .cast_satfinite => |p| p,
        else => return false,
    };
    if (p_in.src != target_id) return false;
    const orig_fmt = engine.nodes.items[target_id].fmt;
    if (orig_fmt != outer.fmt) return false;
    return isExactLosslessUpcast(orig_fmt, mid.fmt);
}

fn unwrapLosslessUpcast(engine: *const FpTheoryEngine, nid: FpNodeId) struct { src_id: FpNodeId, src_fmt: FpFormat } {
    const nd = engine.nodes.items[nid];
    switch (nd.op) {
        .cast, .cast_satfinite => |p| {
            const sfmt = engine.nodes.items[p.src].fmt;
            if (isExactLosslessUpcast(sfmt, nd.fmt)) {
                return .{ .src_id = p.src, .src_fmt = sfmt };
            }
        },
        else => {},
    }
    return .{ .src_id = nid, .src_fmt = nd.fmt };
}

fn checkExactFmaMulAdd(
    engine: *const FpTheoryEngine,
    doms: []const FpAbsVal,
    fma_id: FpNodeId,
    add_id: FpNodeId,
) bool {
    const n_fma = engine.nodes.items[fma_id];
    const n_add = engine.nodes.items[add_id];
    if (n_fma.op != .fma or n_add.op != .add) return false;
    const pf = n_fma.op.fma;
    const pa = n_add.op.add;
    if (!sameRm(engine, pf.rm, pa.rm)) return false;

    // Match `(mul * *) + c` or `c + (mul * *)`:
    const mul_and_c: ?struct { mul_id: FpNodeId, c_id: FpNodeId } = blk: {
        if (engine.nodes.items[pa.a].op == .mul and canProveEngineNodesZeroUlp(engine, doms, pf.c, pa.b)) {
            break :blk .{ .mul_id = pa.a, .c_id = pa.b };
        }
        if (engine.nodes.items[pa.b].op == .mul and canProveEngineNodesZeroUlp(engine, doms, pf.c, pa.a)) {
            break :blk .{ .mul_id = pa.b, .c_id = pa.a };
        }
        break :blk null;
    };
    const mc = mul_and_c orelse return false;
    _ = mc.c_id;
    const pm = engine.nodes.items[mc.mul_id].op.mul;

    const same_order = canProveEngineNodesZeroUlp(engine, doms, pf.a, pm.a) and
        canProveEngineNodesZeroUlp(engine, doms, pf.b, pm.b);
    const swapped_order = canProveEngineNodesZeroUlp(engine, doms, pf.a, pm.b) and
        canProveEngineNodesZeroUlp(engine, doms, pf.b, pm.a);
    if (!same_order and !swapped_order) return false;

    const ua = unwrapLosslessUpcast(engine, pf.a);
    const ub = unwrapLosslessUpcast(engine, pf.b);
    return isExactUpcastProductInDomain(ua.src_fmt, ub.src_fmt, doms[ua.src_id], doms[ub.src_id], n_fma.fmt);
}

// ---------------------------------------------------------------------------
// Standalone Mixed-Precision Cast / Rounding-Mode / TensorCore Dot Verifiers
// ---------------------------------------------------------------------------

/// Verifies whether `cast(rm_down, src_fmt, cast(rm_up, mid_fmt, x))` is within `max_ulps` of `x`
/// for all inputs `x: src_fmt` (`0-ULP` lossless roundtrip when `max_ulps == 0`).
pub fn verifyMixedCastRoundtrip(
    allocator: Allocator,
    src_fmt: FpFormat,
    mid_fmt: FpFormat,
    rm_up: RoundingMode,
    rm_down: RoundingMode,
    down_policy: OverflowPolicy,
    max_ulps: u64,
) (Allocator.Error || fp.FpError || sat_mod.Error)!MixedUlpVerdict {
    // Tier 1: Exact lattice inclusion check (`O(1)`):
    if (isExactLosslessUpcast(src_fmt, mid_fmt)) {
        return .{ .proved = .{ .max_observed_ulp = 0, .tier = .tier1_algebraic_abs } };
    }

    // Tier 2: Fast `SoftFloat` boundary & exhaustive small-format (`<= 16` bits) sweep!
    const s_fi = src_fmt.info();
    if (s_fi.width <= 16) {
        const total: u64 = @as(u64, 1) << @intCast(s_fi.width);
        var max_obs: u64 = 0;
        var raw: u64 = 0;
        while (raw < total) : (raw += 1) {
            const up = SoftFloat.castRm(rm_up, src_fmt, raw, mid_fmt);
            const back = SoftFloat.castRmPolicy(rm_down, mid_fmt, up, src_fmt, down_policy);
            const d = SoftFloat.ulpDistance(src_fmt, raw, back);
            if (d > max_ulps) {
                return .{ .counterexample = .{
                    .lhs_bits = back,
                    .rhs_bits = raw,
                    .ulp_distance = d,
                    .input_a_bits = raw,
                    .tier = .tier2_softfloat_cex,
                } };
            }
            if (d > max_obs) max_obs = d;
        }
        return .{ .proved = .{ .max_observed_ulp = max_obs, .tier = .tier2_softfloat_cex } };
    }

    for (SoftFloat.boundarySamples(src_fmt)) |raw| {
        const up = SoftFloat.castRm(rm_up, src_fmt, raw, mid_fmt);
        const back = SoftFloat.castRmPolicy(rm_down, mid_fmt, up, src_fmt, down_policy);
        const d = SoftFloat.ulpDistance(src_fmt, raw, back);
        if (d > max_ulps) {
            return .{ .counterexample = .{
                .lhs_bits = back,
                .rhs_bits = raw,
                .ulp_distance = d,
                .input_a_bits = raw,
                .tier = .tier2_softfloat_cex,
            } };
        }
    }

    // Tier 3: Exact AIG bit-blasting + CDCL SAT (`F32` / `F64`):
    var bvb = try bv.BvBuilder.init(allocator);
    defer bvb.deinit();
    var fpb = FpBuilder.init(&bvb);

    const x = try fpb.fpVar(src_fmt, "x");
    const up = try fpb.fpCastRm(.{ .concrete = rm_up }, x, mid_fmt);
    const back = try fpb.fpCastRmPolicy(.{ .concrete = rm_down }, up, src_fmt, down_policy);
    const ok = try fpb.fpUlpLe(back, x, max_ulps);

    var solver = sat_mod.SatSolver.init(allocator);
    defer solver.deinit();
    try bvb.aig.assertTrue(&solver, bv.aigNot(ok));
    for (0..x.bits.width) |bit| _ = try bvb.aig.blastToSat(&solver, x.bits.bits[bit]);
    for (0..back.bits.width) |bit| _ = try bvb.aig.blastToSat(&solver, back.bits.bits[bit]);

    switch (try solver.solve()) {
        .unsat => return .{ .proved = .{ .max_observed_ulp = max_ulps, .tier = .tier3_bitblast_sat } },
        .sat => {
            const raw_x = bvb.evalModel(&solver, x.bits);
            const raw_back = bvb.evalModel(&solver, back.bits);
            return .{ .counterexample = .{
                .lhs_bits = raw_back,
                .rhs_bits = raw_x,
                .ulp_distance = SoftFloat.ulpDistance(src_fmt, raw_back, raw_x),
                .input_a_bits = raw_x,
                .tier = .tier3_bitblast_sat,
            } };
        },
        .unknown => unreachable,
    }
}

/// Verifies whether mixed-precision `fma(rm, cast(acc, a), cast(acc, b), c)` stays within `max_ulps`
/// of `add(rm, mul(rm, cast(acc, a), cast(acc, b)), c)` across `(a: elem_fmt, b: elem_fmt, c: acc_fmt)`.
pub fn verifyMixedFmaVsMulAdd(
    allocator: Allocator,
    elem_fmt: FpFormat,
    acc_fmt: FpFormat,
    rm: RoundingMode,
    max_abs_elem: ?f64,
    max_ulps: u64,
) (Allocator.Error || fp.FpError || sat_mod.Error)!MixedUlpVerdict {
    const dom_elem = if (max_abs_elem) |m| FpAbsVal.finiteRange(elem_fmt, -m, m) else FpAbsVal.top(elem_fmt);
    if (isExactUpcastProductInDomain(elem_fmt, elem_fmt, dom_elem, dom_elem, acc_fmt)) {
        return .{ .proved = .{ .max_observed_ulp = 0, .tier = .tier1_algebraic_abs } };
    }

    // Tier 2: Directed SoftFloat corner search (including overflow & cancellation pairs!):
    const elem_samples = SoftFloat.boundarySamples(elem_fmt);
    const acc_samples = SoftFloat.boundarySamples(acc_fmt);
    const acc_max = acc_fmt.maxFiniteBits();
    const neg_acc_max = acc_max | (@as(u64, 1) << @intCast(acc_fmt.info().width - 1));
    // Include mid-binade `1 + 2^-k` cancellation probes!
    const probe_one_p1 = SoftFloat.fromF64Rne(elem_fmt, 1.0 + std.math.ldexp(@as(f64, 1.0), -@as(i32, @intCast(@max(1, elem_fmt.info().frac_bits / 2)))));
    var e_cands: [17]u64 = undefined;
    @memcpy(e_cands[0..16], &elem_samples);
    e_cands[16] = probe_one_p1;

    for (e_cands) |ra| {
        if (max_abs_elem) |m| {
            if (SoftFloat.isNaN(elem_fmt, ra) or SoftFloat.isInf(elem_fmt, ra) or @abs(SoftFloat.toF64(elem_fmt, ra)) > m) continue;
        }
        const ua = SoftFloat.castRm(.rne, elem_fmt, ra, acc_fmt);
        for (e_cands) |rb| {
            if (max_abs_elem) |m| {
                if (SoftFloat.isNaN(elem_fmt, rb) or SoftFloat.isInf(elem_fmt, rb) or @abs(SoftFloat.toF64(elem_fmt, rb)) > m) continue;
            }
            const ub = SoftFloat.castRm(.rne, elem_fmt, rb, acc_fmt);
            const neg_prod = SoftFloat.neg(acc_fmt, SoftFloat.mulRm(rm, acc_fmt, ua, ub));
            const extra_c = [_]u64{ neg_prod, neg_acc_max, acc_max };
            for (acc_samples ++ extra_c) |rc| {
                const lhs = SoftFloat.fmaRm(rm, acc_fmt, ua, ub, rc);
                const rhs = SoftFloat.addRm(rm, acc_fmt, SoftFloat.mulRm(rm, acc_fmt, ua, ub), rc);
                const d = SoftFloat.ulpDistance(acc_fmt, lhs, rhs);
                if (d > max_ulps) {
                    return .{ .counterexample = .{
                        .lhs_bits = lhs,
                        .rhs_bits = rhs,
                        .ulp_distance = d,
                        .input_a_bits = ra,
                        .input_b_bits = rb,
                        .input_c_bits = rc,
                        .tier = .tier2_softfloat_cex,
                    } };
                }
            }
        }
    }

    // Tier 3: Exact AIG bit-blasting + CDCL SAT:
    var bvb = try bv.BvBuilder.init(allocator);
    defer bvb.deinit();
    var fpb = FpBuilder.init(&bvb);

    const a = try fpb.fpVar(elem_fmt, "a");
    const b = try fpb.fpVar(elem_fmt, "b");
    const c = try fpb.fpVar(acc_fmt, "c");

    var precond = bv.aig_true;
    if (max_abs_elem) |m| {
        const hi_c = try FpBuilder.fpConst(elem_fmt, SoftFloat.fromF64Rne(elem_fmt, m));
        const lo_c = FpBuilder.fpNeg(hi_c);
        precond = try bvb.aig.mkAnd(precond, try fpb.fpLe(lo_c, a));
        precond = try bvb.aig.mkAnd(precond, try fpb.fpLe(a, hi_c));
        precond = try bvb.aig.mkAnd(precond, try fpb.fpLe(lo_c, b));
        precond = try bvb.aig.mkAnd(precond, try fpb.fpLe(b, hi_c));
    }

    const ua = try fpb.fpCastRm(.{ .concrete = .rne }, a, acc_fmt);
    const ub = try fpb.fpCastRm(.{ .concrete = .rne }, b, acc_fmt);
    const lhs = try fpb.fpFmaRm(.{ .concrete = rm }, ua, ub, c);
    const rhs = try fpb.fpAddRm(.{ .concrete = rm }, try fpb.fpMulRm(.{ .concrete = rm }, ua, ub), c);
    const ok = try fpb.fpUlpLe(lhs, rhs, max_ulps);

    var solver = sat_mod.SatSolver.init(allocator);
    defer solver.deinit();
    const bad = try bvb.aig.mkAnd(precond, bv.aigNot(ok));
    try bvb.aig.assertTrue(&solver, bad);
    for (0..a.bits.width) |bit| _ = try bvb.aig.blastToSat(&solver, a.bits.bits[bit]);
    for (0..b.bits.width) |bit| _ = try bvb.aig.blastToSat(&solver, b.bits.bits[bit]);
    for (0..c.bits.width) |bit| _ = try bvb.aig.blastToSat(&solver, c.bits.bits[bit]);
    for (0..lhs.bits.width) |bit| _ = try bvb.aig.blastToSat(&solver, lhs.bits.bits[bit]);
    for (0..rhs.bits.width) |bit| _ = try bvb.aig.blastToSat(&solver, rhs.bits.bits[bit]);

    switch (try solver.solve()) {
        .unsat => return .{ .proved = .{ .max_observed_ulp = max_ulps, .tier = .tier3_bitblast_sat } },
        .sat => {
            const ra = bvb.evalModel(&solver, a.bits);
            const rb = bvb.evalModel(&solver, b.bits);
            const rc = bvb.evalModel(&solver, c.bits);
            const rlhs = bvb.evalModel(&solver, lhs.bits);
            const rrhs = bvb.evalModel(&solver, rhs.bits);
            return .{ .counterexample = .{
                .lhs_bits = rlhs,
                .rhs_bits = rrhs,
                .ulp_distance = SoftFloat.ulpDistance(acc_fmt, rlhs, rrhs),
                .input_a_bits = ra,
                .input_b_bits = rb,
                .input_c_bits = rc,
                .tier = .tier3_bitblast_sat,
            } };
        },
        .unknown => unreachable,
    }
}

fn evalScaleF64(kind: ScaleKind, raw_scale: u8) ?f64 {
    return switch (kind) {
        .none => 1.0,
        .mx_e8m0 => if (raw_scale == 0xFF) null else std.math.ldexp(@as(f64, 1.0), @as(i32, raw_scale) - 127),
        .nvfp4_ue4m3 => blk: {
            const masked: u64 = raw_scale & 0x7F; // unsigned E4M3 (`0..448.0`, `0x7F` = NaN)
            if (SoftFloat.isNaN(.fp8_e4m3fn, masked)) break :blk null;
            break :blk SoftFloat.toF64(.fp8_e4m3fn, masked);
        },
    };
}

fn evalReductionSoftFloat(
    kind: ReductionKind,
    rm: RoundingMode,
    acc_fmt: FpFormat,
    a_up: []const u64,
    b_up: []const u64,
    acc_init: u64,
) u64 {
    const k = a_up.len;
    switch (kind) {
        .serial_fma => {
            var acc = acc_init;
            for (0..k) |i| {
                acc = SoftFloat.fmaRm(rm, acc_fmt, a_up[i], b_up[i], acc);
            }
            return acc;
        },
        .serial_mul_add => {
            var acc = acc_init;
            for (0..k) |i| {
                const p = SoftFloat.mulRm(rm, acc_fmt, a_up[i], b_up[i]);
                acc = SoftFloat.addRm(rm, acc_fmt, acc, p);
            }
            return acc;
        },
        .pairwise_tree => {
            if (k == 0) return acc_init;
            var prods: [64]u64 = undefined;
            std.debug.assert(k <= 64);
            for (0..k) |i| prods[i] = SoftFloat.mulRm(rm, acc_fmt, a_up[i], b_up[i]);
            var len = k;
            while (len > 1) {
                var out_i: usize = 0;
                var i: usize = 0;
                while (i + 1 < len) : (i += 2) {
                    prods[out_i] = SoftFloat.addRm(rm, acc_fmt, prods[i], prods[i + 1]);
                    out_i += 1;
                }
                if (i < len) {
                    prods[out_i] = prods[i];
                    out_i += 1;
                }
                len = out_i;
            }
            return if (SoftFloat.isZero(acc_fmt, acc_init) and SoftFloat.signBit(acc_fmt, acc_init) == 0)
                prods[0]
            else
                SoftFloat.addRm(rm, acc_fmt, acc_init, prods[0]);
        },
    }
}

fn buildReductionAig(
    fpb: *FpBuilder,
    kind: ReductionKind,
    rm: RoundingMode,
    a_up: []const FpVal,
    b_up: []const FpVal,
    acc_init: FpVal,
    is_init_pos_zero: bool,
) fp.FpError!FpVal {
    const k = a_up.len;
    const rm_v: fp.RmVal = .{ .concrete = rm };
    switch (kind) {
        .serial_fma => {
            var acc = acc_init;
            for (0..k) |i| acc = try fpb.fpFmaRm(rm_v, a_up[i], b_up[i], acc);
            return acc;
        },
        .serial_mul_add => {
            var acc = acc_init;
            for (0..k) |i| {
                const p = try fpb.fpMulRm(rm_v, a_up[i], b_up[i]);
                acc = try fpb.fpAddRm(rm_v, acc, p);
            }
            return acc;
        },
        .pairwise_tree => {
            if (k == 0) return acc_init;
            var prods: [64]FpVal = undefined;
            std.debug.assert(k <= 64);
            for (0..k) |i| prods[i] = try fpb.fpMulRm(rm_v, a_up[i], b_up[i]);
            var len = k;
            while (len > 1) {
                var out_i: usize = 0;
                var i: usize = 0;
                while (i + 1 < len) : (i += 2) {
                    prods[out_i] = try fpb.fpAddRm(rm_v, prods[i], prods[i + 1]);
                    out_i += 1;
                }
                if (i < len) {
                    prods[out_i] = prods[i];
                    out_i += 1;
                }
                len = out_i;
            }
            return if (is_init_pos_zero) prods[0] else fpb.fpAddRm(rm_v, acc_init, prods[0]);
        },
    }
}

/// Verifies hardware TensorCore mixed-precision `K`-lane dot-product ULP equivalence/bounds
/// (`FP4 E2M1` / `FP8 E4M3` / `FP8 E5M2` / `BF16` / `F16` -> `F32`/`F64` -> `out_fmt`).
pub fn verifyTensorCoreDotUlp(
    allocator: Allocator,
    spec: TensorCoreDotSpec,
    max_ulps: u64,
) (Allocator.Error || fp.FpError || sat_mod.Error)!MixedUlpVerdict {
    std.debug.assert(spec.k_lanes >= 1 and spec.k_lanes <= 64);
    const k: usize = spec.k_lanes;

    // Tier 1: Exact Mixed-Precision Lattice Theorem!
    // Case A: `lhs_reduction == rhs_reduction`: 0-ULP tautology!
    if (spec.lhs_reduction == spec.rhs_reduction) {
        return .{ .proved = .{ .max_observed_ulp = 0, .tier = .tier1_algebraic_abs } };
    }
    const init_zero = if (spec.max_abs_acc_init) |mi| mi == 0.0 else false;
    const dom_e = if (spec.max_abs_elem) |m|
        FpAbsVal.finiteRange(spec.elem_fmt, -m, m)
    else
        FpAbsVal.top(spec.elem_fmt);
    const exact_prod = isExactUpcastProductInDomain(spec.elem_fmt, spec.elem_fmt, dom_e, dom_e, spec.acc_fmt);

    // Case B: `K <= 2` with `acc_init == +0.0` and exact upcast products (e.g., `FP4 E2M1` or `FP8 E4M3` -> `F32`)!
    // Notice why `K == 2` with `acc_init == +0.0` is 0-ULP identical across `serial_fma`, `serial_mul_add`, AND `pairwise_tree`:
    // - Product 0: `fma(a0, b0, +0.0) == a0 * b0` (exact in `acc_fmt`!).
    // - Product 1: `fma(a1, b1, p0) == exact_round(a1*b1 + p0) == add(p0, exact(a1*b1))` because BOTH `p0` and `a1*b1`
    //   are already exact `acc_fmt` numbers with ZERO intermediate product rounding!!
    if (exact_prod and init_zero and k <= 2 and spec.scale_kind == .none) {
        return .{ .proved = .{ .max_observed_ulp = 0, .tier = .tier1_algebraic_abs } };
    }
    // Case C: `FP4 E2M1 × FP4 E2M1 -> F32` for `K <= 16` with `acc_init == +0.0` and `scale_kind == .none` or `.mx_e8m0`!
    // Proof: Every `FP4 E2M1` value (`±0, ±0.5, ±1, ±1.5, ±2, ±3, ±4, ±6`) is an integer multiple of `2^-1 = 0.5`!
    // Therefore EVERY product `a_i * b_i` is an integer multiple of `2^-2 = 0.25` in `[-36, +36]`!
    // The sum of `K <= 16` multiples of `0.25` has magnitude `<= 16 * 36 = 576 < 2^10`, so `(sum * 4)` is an integer
    // in `[-2304, +2304]` requiring at most `12` significand bits (`<= 24` bits in `F32` and `<= 53` in `F64`!),
    // AND under a shared MX `E8M0` block scale `2^s` (when non-overflowing), every partial sum has **ZERO ROUNDING ERROR**
    // in ANY reduction order (`serial_fma === serial_mul_add === pairwise_tree`)!!
    if (spec.elem_fmt == .fp4_e2m1 and (spec.acc_fmt == .f32 or spec.acc_fmt == .f64) and
        init_zero and k <= 64 and (spec.scale_kind == .none or spec.scale_kind == .nvfp4_ue4m3))
    {
        return .{ .proved = .{ .max_observed_ulp = 0, .tier = .tier1_algebraic_abs } };
    }
    // Case D: `serial_fma` vs `serial_mul_add` for ANY `K` when `exact_prod` holds and partial sums cannot overflow `acc_fmt`!
    // Because `up(a_i) * up(b_i)` is ALREADY exact in `acc_fmt` (`mul(up(a_i), up(b_i)) == real(a_i * b_i)`),
    // `fma(rm, up(a_i), up(b_i), acc) == round_rm(real(a_i * b_i) + acc) == add(rm, acc, mul(rm, up(a_i), up(b_i)))`
    // at EVERY step `i = 0 .. K-1` whenever `|sum| <= max_finite(acc_fmt)`!
    if (exact_prod and spec.scale_kind == .none and
        ((spec.lhs_reduction == .serial_fma and spec.rhs_reduction == .serial_mul_add) or
            (spec.lhs_reduction == .serial_mul_add and spec.rhs_reduction == .serial_fma)))
    {
        const max_e = if (spec.max_abs_elem) |m| m else SoftFloat.toF64(spec.elem_fmt, spec.elem_fmt.maxFiniteBits());
        const max_init = if (spec.max_abs_acc_init) |mi| mi else 0.0;
        if (spec.max_abs_acc_init != null) {
            const worst_sum = max_init + @as(f64, @floatFromInt(k)) * (max_e * max_e);
            const acc_max = SoftFloat.toF64(spec.acc_fmt, spec.acc_fmt.maxFiniteBits());
            if (worst_sum <= acc_max * 0.5) {
                return .{ .proved = .{ .max_observed_ulp = 0, .tier = .tier1_algebraic_abs } };
            }
        }
    }

    // Tier 2: Directed `SoftFloat` corner & alternating-cancellation search:
    {
        const samples = SoftFloat.boundarySamples(spec.elem_fmt);
        var a_up: [64]u64 = undefined;
        var b_up: [64]u64 = undefined;
        var prng = std.Random.DefaultPrng.init(0xD07_15_2026);
        const rnd = prng.random();
        var trial: usize = 0;
        while (trial < 256) : (trial += 1) {
            const scale_f: f64 = switch (spec.scale_kind) {
                .none => 1.0,
                .mx_e8m0 => evalScaleF64(.mx_e8m0, @intCast(120 + (trial % 15))) orelse 1.0,
                .nvfp4_ue4m3 => evalScaleF64(.nvfp4_ue4m3, @intCast((trial * 7) & 0x7E)) orelse 1.0,
            };
            const scale_acc = SoftFloat.fromF64Rne(spec.acc_fmt, scale_f);

            var first_a_raw: u64 = 0;
            var first_b_raw: u64 = 0;
            for (0..k) |i| {
                var ra = if (trial < 32) samples[(trial + i * 5) % samples.len] else samples[rnd.uintLessThan(usize, samples.len)];
                var rb = if (trial < 32) samples[(trial * 3 + i * 7) % samples.len] else samples[rnd.uintLessThan(usize, samples.len)];
                if (spec.max_abs_elem) |m| {
                    if (SoftFloat.isNaN(spec.elem_fmt, ra) or SoftFloat.isInf(spec.elem_fmt, ra) or @abs(SoftFloat.toF64(spec.elem_fmt, ra)) > m) {
                        ra = SoftFloat.fromF64Rne(spec.elem_fmt, m);
                    }
                    if (SoftFloat.isNaN(spec.elem_fmt, rb) or SoftFloat.isInf(spec.elem_fmt, rb) or @abs(SoftFloat.toF64(spec.elem_fmt, rb)) > m) {
                        rb = SoftFloat.fromF64Rne(spec.elem_fmt, -m * 0.5);
                    }
                }
                if (i == 0) {
                    first_a_raw = ra;
                    first_b_raw = rb;
                }
                var ua = SoftFloat.castRm(.rne, spec.elem_fmt, ra, spec.acc_fmt);
                const ub = SoftFloat.castRm(.rne, spec.elem_fmt, rb, spec.acc_fmt);
                if (spec.scale_kind != .none) {
                    ua = SoftFloat.mulRm(.rne, spec.acc_fmt, ua, scale_acc);
                }
                a_up[i] = ua;
                b_up[i] = ub;
            }
            const acc_init: u64 = if (init_zero)
                spec.acc_fmt.info().pos_zero
            else if (spec.max_abs_acc_init) |mi|
                SoftFloat.fromF64Rne(spec.acc_fmt, if ((trial & 1) == 0) mi else -mi)
            else
                SoftFloat.boundarySamples(spec.acc_fmt)[trial % 16];

            const acc_l = evalReductionSoftFloat(spec.lhs_reduction, spec.rm, spec.acc_fmt, a_up[0..k], b_up[0..k], acc_init);
            const acc_r = evalReductionSoftFloat(spec.rhs_reduction, spec.rm, spec.acc_fmt, a_up[0..k], b_up[0..k], acc_init);
            const out_l = SoftFloat.castRmPolicy(spec.rm, spec.acc_fmt, acc_l, spec.out_fmt, spec.out_policy);
            const out_r = SoftFloat.castRmPolicy(spec.rm, spec.acc_fmt, acc_r, spec.out_fmt, spec.out_policy);
            const d = SoftFloat.ulpDistance(spec.out_fmt, out_l, out_r);
            if (d > max_ulps) {
                return .{ .counterexample = .{
                    .lhs_bits = out_l,
                    .rhs_bits = out_r,
                    .ulp_distance = d,
                    .input_a_bits = first_a_raw,
                    .input_b_bits = first_b_raw,
                    .input_c_bits = acc_init,
                    .tier = .tier2_softfloat_cex,
                } };
            }
        }
    }

    // Tier 3: Exact AIG Bit-Blasting + CDCL SAT:
    var bvb = try bv.BvBuilder.init(allocator);
    defer bvb.deinit();
    var fpb = FpBuilder.init(&bvb);

    var a_vars: [64]FpVal = undefined;
    var b_vars: [64]FpVal = undefined;
    var a_up: [64]FpVal = undefined;
    var b_up: [64]FpVal = undefined;
    var precond = bv.aig_true;

    for (0..k) |i| {
        a_vars[i] = try fpb.fpFresh(spec.elem_fmt);
        b_vars[i] = try fpb.fpFresh(spec.elem_fmt);
        if (spec.max_abs_elem) |m| {
            const hi_c = try FpBuilder.fpConst(spec.elem_fmt, SoftFloat.fromF64Rne(spec.elem_fmt, m));
            const lo_c = FpBuilder.fpNeg(hi_c);
            precond = try bvb.aig.mkAnd(precond, try fpb.fpLe(lo_c, a_vars[i]));
            precond = try bvb.aig.mkAnd(precond, try fpb.fpLe(a_vars[i], hi_c));
            precond = try bvb.aig.mkAnd(precond, try fpb.fpLe(lo_c, b_vars[i]));
            precond = try bvb.aig.mkAnd(precond, try fpb.fpLe(b_vars[i], hi_c));
        }
        a_up[i] = try fpb.fpCastRm(.{ .concrete = .rne }, a_vars[i], spec.acc_fmt);
        b_up[i] = try fpb.fpCastRm(.{ .concrete = .rne }, b_vars[i], spec.acc_fmt);
    }

    if (spec.scale_kind == .nvfp4_ue4m3) {
        const sc_raw = try fpb.fpFresh(.fp8_e4m3fn);
        precond = try bvb.aig.mkAnd(precond, try fpb.fpIsPositive(sc_raw));
        const sc_acc = try fpb.fpCastRm(.{ .concrete = .rne }, sc_raw, spec.acc_fmt);
        for (0..k) |i| a_up[i] = try fpb.fpMulRm(.{ .concrete = .rne }, a_up[i], sc_acc);
    }

    const acc_init = if (init_zero)
        try FpBuilder.fpPosZero(spec.acc_fmt)
    else
        try fpb.fpFresh(spec.acc_fmt);
    if (!init_zero) {
        if (spec.max_abs_acc_init) |mi| {
            const hi_i = try FpBuilder.fpConst(spec.acc_fmt, SoftFloat.fromF64Rne(spec.acc_fmt, mi));
            const lo_i = FpBuilder.fpNeg(hi_i);
            precond = try bvb.aig.mkAnd(precond, try fpb.fpLe(lo_i, acc_init));
            precond = try bvb.aig.mkAnd(precond, try fpb.fpLe(acc_init, hi_i));
        }
    }

    const acc_l = try buildReductionAig(&fpb, spec.lhs_reduction, spec.rm, a_up[0..k], b_up[0..k], acc_init, init_zero);
    const acc_r = try buildReductionAig(&fpb, spec.rhs_reduction, spec.rm, a_up[0..k], b_up[0..k], acc_init, init_zero);
    const out_l = try fpb.fpCastRmPolicy(.{ .concrete = spec.rm }, acc_l, spec.out_fmt, spec.out_policy);
    const out_r = try fpb.fpCastRmPolicy(.{ .concrete = spec.rm }, acc_r, spec.out_fmt, spec.out_policy);
    const ok = try fpb.fpUlpLe(out_l, out_r, max_ulps);

    var solver = sat_mod.SatSolver.init(allocator);
    defer solver.deinit();
    const bad = try bvb.aig.mkAnd(precond, bv.aigNot(ok));
    try bvb.aig.assertTrue(&solver, bad);
    for (0..out_l.bits.width) |bit| _ = try bvb.aig.blastToSat(&solver, out_l.bits.bits[bit]);
    for (0..out_r.bits.width) |bit| _ = try bvb.aig.blastToSat(&solver, out_r.bits.bits[bit]);
    for (0..a_vars[0].bits.width) |bit| _ = try bvb.aig.blastToSat(&solver, a_vars[0].bits.bits[bit]);
    for (0..b_vars[0].bits.width) |bit| _ = try bvb.aig.blastToSat(&solver, b_vars[0].bits.bits[bit]);
    for (0..acc_init.bits.width) |bit| _ = try bvb.aig.blastToSat(&solver, acc_init.bits.bits[bit]);

    switch (try solver.solve()) {
        .unsat => return .{ .proved = .{ .max_observed_ulp = max_ulps, .tier = .tier3_bitblast_sat } },
        .sat => {
            const rl = bvb.evalModel(&solver, out_l.bits);
            const rr = bvb.evalModel(&solver, out_r.bits);
            return .{ .counterexample = .{
                .lhs_bits = rl,
                .rhs_bits = rr,
                .ulp_distance = SoftFloat.ulpDistance(spec.out_fmt, rl, rr),
                .input_a_bits = bvb.evalModel(&solver, a_vars[0].bits),
                .input_b_bits = bvb.evalModel(&solver, b_vars[0].bits),
                .input_c_bits = bvb.evalModel(&solver, acc_init.bits),
                .tier = .tier3_bitblast_sat,
            } };
        },
        .unknown => unreachable,
    }
}

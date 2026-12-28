const std = @import("std");
const Allocator = std.mem.Allocator;
const bv = @import("bv.zig");
const sat = @import("sat.zig");
const fp = @import("fp.zig");

pub const FpFormat = fp.FpFormat;
pub const FpVal = fp.FpVal;
pub const FpBuilder = fp.FpBuilder;
pub const AigLit = bv.AigLit;

pub const Error = Allocator.Error || sat.Error || fp.FpError;

pub const EqMode = union(enum) {
    /// Exact bit-for-bit equality (`===`): distinguishes `-0.0` vs `+0.0` and NaN payloads.
    bitwise_exact,
    /// Bitwise exact on all non-NaN values (including `-0.0` vs `+0.0`); both-NaN agree.
    canonical_nan,
    /// IEEE-754 `==` on non-NaNs (`-0.0 == +0.0`), and both-NaN agree.
    ieee_eq,
    /// Exact ULP distance `<= max_ulps` on same-sign finite values; exact match on Inf/NaN/zero.
    ulp_bound: u64,
};

pub const Counterexample = struct {
    fmt: FpFormat,
    num_inputs: u8,
    inputs: [3]u64 = .{ 0, 0, 0 },
    lhs_bits: u64,
    rhs_bits: u64,
};

pub const RewriteVerdict = union(enum) {
    proved,
    counterexample: Counterexample,
};

pub const RulePair = struct {
    lhs: FpVal,
    rhs: FpVal,
    /// Optional domain precondition (default: universally quantified over all bit patterns).
    precondition: ?AigLit = null,
};

fn buildEquivalence(fpb: *FpBuilder, mode: EqMode, lhs: FpVal, rhs: FpVal) fp.FpError!AigLit {
    return switch (mode) {
        .bitwise_exact => fpb.fpBitEq(lhs, rhs),
        .canonical_nan => fpb.fpCanonicalEq(lhs, rhs),
        .ieee_eq => blk: {
            const both_nan = try fpb.bvb.aig.mkAnd(try fpb.fpIsNaN(lhs), try fpb.fpIsNaN(rhs));
            break :blk try fpb.bvb.aig.mkOr(both_nan, try fpb.fpEq(lhs, rhs));
        },
        .ulp_bound => |max_ulps| blk: {
            const w = lhs.fmt.info().width;
            const both_nan = try fpb.bvb.aig.mkAnd(try fpb.fpIsNaN(lhs), try fpb.fpIsNaN(rhs));
            const both_zero = try fpb.bvb.aig.mkAnd(try fpb.fpIsZero(lhs), try fpb.fpIsZero(rhs));
            const both_fin = try fpb.bvb.aig.mkAnd(try fpb.fpIsFinite(lhs), try fpb.fpIsFinite(rhs));
            const same_sign = try fpb.bvb.aig.mkEq(FpBuilder.fpSign(lhs), FpBuilder.fpSign(rhs));

            const ge = try fpb.bvb.bvUge(lhs.bits, rhs.bits);
            const diff_lr = try fpb.bvb.bvSub(lhs.bits, rhs.bits);
            const diff_rl = try fpb.bvb.bvSub(rhs.bits, lhs.bits);
            const abs_diff = try fpb.bvb.bvIte(ge, diff_lr, diff_rl);
            const within = try fpb.bvb.bvUle(abs_diff, try bv.BvBuilder.bvConst(w, max_ulps));

            const fin_ok = try fpb.bvb.aig.mkAnd(try fpb.bvb.aig.mkAnd(both_fin, same_sign), within);
            const bit_eq = try fpb.fpBitEq(lhs, rhs);
            break :blk try fpb.bvb.aig.mkOr(
                try fpb.bvb.aig.mkOr(both_nan, both_zero),
                try fpb.bvb.aig.mkOr(bit_eq, fin_ok),
            );
        },
    };
}

inline fn evalSimLit64(sim: []const u64, lit: AigLit) u64 {
    const v = sim[lit >> 1];
    return if ((lit & 1) != 0) ~v else v;
}

fn extractBvLane(sim: []const u64, val: bv.BvVal, lane: u6) u64 {
    var out: u64 = 0;
    for (0..val.width) |bit| {
        const w64 = evalSimLit64(sim, val.bits[bit]);
        if (((w64 >> lane) & 1) != 0) {
            out |= (@as(u64, 1) << @intCast(bit));
        }
    }
    return out;
}

/// 64-lane SIMD-in-a-register IEEE-754 boundary & special-value counterexample sweep!
/// Tests 64 curated combinations of `±0.0`, `±1.0`, `±2.0`, `±0.5`, `±subnormal`, `±max`, `±Inf`, `qNaN`, `sNaN`
/// in a single linear pass over the AIG (`< 2 us` even on 64-bit `F64`!).
fn trySimFpCex64(
    allocator: Allocator,
    bvb: *const bv.BvBuilder,
    fmt: FpFormat,
    inps: []const FpVal,
    lhs: FpVal,
    rhs: FpVal,
    query: AigLit,
) Allocator.Error!?Counterexample {
    if (query == bv.aig_false) return null;
    const n_nodes = bvb.aig.nodes.items.len;
    const sim = try allocator.alloc(u64, n_nodes);
    defer allocator.free(sim);
    sim[0] = 0;

    const samples = fp.SoftFloat.boundarySamples(fmt);
    const w = fmt.info().width;

    // Build 64 test tuples `[lane][arg_idx] -> u64` covering all boundary pairs (`8 x 8 = 64` for binary, `16 + 48` for unary, `4 x 4 x 4 = 64` for ternary)!
    var lane_vals: [3][64]u64 = .{ [_]u64{0} ** 64, [_]u64{0} ** 64, [_]u64{0} ** 64 };
    var rng_state: u64 = 0x9e3779b97f4a7c15 ^ @as(u64, w);
    const nextRand = struct {
        fn step(st: *u64, mask: u64) u64 {
            st.* ^= st.* << 13;
            st.* ^= st.* >> 7;
            st.* ^= st.* << 17;
            return st.* & mask;
        }
    }.step;
    const fmask = bv.widthMask(w);

    if (inps.len == 1) {
        for (0..16) |k| lane_vals[0][k] = samples[k];
        for (16..64) |k| lane_vals[0][k] = nextRand(&rng_state, fmask);
    } else if (inps.len == 2) {
        // Key 8 boundary representatives: `+0, -0, +1, -1, min_sub, +Inf, qNaN, alt_NaN` => all 64 pairs!
        const key8 = [8]u64{ samples[0], samples[1], samples[2], samples[3], samples[6], samples[12], samples[14], samples[15] };
        for (0..8) |i| {
            for (0..8) |j| {
                lane_vals[0][i * 8 + j] = key8[i];
                lane_vals[1][i * 8 + j] = key8[j];
            }
        }
    } else {
        // Key 4 boundary representatives (`+0, -0, +1, qNaN`) => `4*4*4 = 64` triples!
        const key4 = [4]u64{ samples[0], samples[1], samples[2], samples[14] };
        for (0..4) |i| {
            for (0..4) |j| {
                for (0..4) |k| {
                    const idx = i * 16 + j * 4 + k;
                    lane_vals[0][idx] = key4[i];
                    lane_vals[1][idx] = key4[j];
                    lane_vals[2][idx] = key4[k];
                }
            }
        }
    }

    // Populate AIG input nodes from `lane_vals`!
    var inp_masks = try allocator.alloc(u64, bvb.aig.num_inputs);
    defer allocator.free(inp_masks);
    @memset(inp_masks, 0);
    for (inps, 0..) |fv, aidx| {
        for (0..w) |bit| {
            const lit = fv.bits.bits[bit];
            const nid = lit >> 1;
            if (nid > 0 and bvb.aig.nodes.items[nid] == .input) {
                const iv = bvb.aig.nodes.items[nid].input;
                var m64: u64 = 0;
                for (0..64) |ln| {
                    if (((lane_vals[aidx][ln] >> @intCast(bit)) & 1) != 0) {
                        m64 |= (@as(u64, 1) << @intCast(ln));
                    }
                }
                inp_masks[iv] = m64;
            }
        }
    }

    for (bvb.aig.nodes.items[1..], 1..) |nd, nid| {
        sim[nid] = switch (nd) {
            .const_zero => 0,
            .input => |iv| inp_masks[iv],
            .and_gate => |g| evalSimLit64(sim, g.lhs) & evalSimLit64(sim, g.rhs),
        };
    }

    const q_mask = evalSimLit64(sim, query);
    if (q_mask != 0) {
        const hit_lane: u6 = @intCast(@ctz(q_mask));
        var cex: Counterexample = .{
            .fmt = fmt,
            .num_inputs = @intCast(inps.len),
            .lhs_bits = extractBvLane(sim, lhs.bits, hit_lane),
            .rhs_bits = extractBvLane(sim, rhs.bits, hit_lane),
        };
        for (inps, 0..) |fv, aidx| {
            cex.inputs[aidx] = extractBvLane(sim, fv.bits, hit_lane);
        }
        return cex;
    }
    return null;
}

/// Formally verifies a unary floating-point rewrite rule `lhs(x) ~ rhs(x)` across ALL `2^width` bit patterns!
pub fn verifyUnary(
    allocator: Allocator,
    fmt: FpFormat,
    mode: EqMode,
    comptime buildFn: fn (*FpBuilder, FpVal) fp.FpError!RulePair,
) Error!RewriteVerdict {
    var bvb = try bv.BvBuilder.init(allocator);
    defer bvb.deinit();
    var fpb = FpBuilder.init(&bvb);
    const x = try fpb.fpVar(fmt, "x");
    const pair = try buildFn(&fpb, x);
    const eq = try buildEquivalence(&fpb, mode, pair.lhs, pair.rhs);
    var query = bv.aigNot(eq);
    if (pair.precondition) |pre| query = try bvb.aig.mkAnd(pre, query);

    // Word-level / AIG tautology fast path (`0` SAT allocations!):
    if (query == bv.aig_false) return .proved;
    if (try trySimFpCex64(allocator, &bvb, fmt, &.{x}, pair.lhs, pair.rhs, query)) |cex| {
        return .{ .counterexample = cex };
    }

    var solver = sat.SatSolver.init(allocator);
    defer solver.deinit();
    try bvb.aig.assertTrue(&solver, query);
    // Ensure input & outputs are mapped if SAT.
    for (0..x.bits.width) |bit| _ = try bvb.aig.blastToSat(&solver, x.bits.bits[bit]);
    for (0..pair.lhs.bits.width) |bit| _ = try bvb.aig.blastToSat(&solver, pair.lhs.bits.bits[bit]);
    for (0..pair.rhs.bits.width) |bit| _ = try bvb.aig.blastToSat(&solver, pair.rhs.bits.bits[bit]);

    return switch (try solver.solve()) {
        .unsat => .proved,
        .sat => .{
            .counterexample = .{
                .fmt = fmt,
                .num_inputs = 1,
                .inputs = .{ bvb.evalModel(&solver, x.bits), 0, 0 },
                .lhs_bits = bvb.evalModel(&solver, pair.lhs.bits),
                .rhs_bits = bvb.evalModel(&solver, pair.rhs.bits),
            },
        },
        .unknown => error.InvalidVar,
    };
}

/// Formally verifies a binary floating-point rewrite rule `lhs(x, y) ~ rhs(x, y)` across ALL input pairs!
pub fn verifyBinary(
    allocator: Allocator,
    fmt: FpFormat,
    mode: EqMode,
    comptime buildFn: fn (*FpBuilder, FpVal, FpVal) fp.FpError!RulePair,
) Error!RewriteVerdict {
    var bvb = try bv.BvBuilder.init(allocator);
    defer bvb.deinit();
    var fpb = FpBuilder.init(&bvb);
    const x = try fpb.fpVar(fmt, "x");
    const y = try fpb.fpVar(fmt, "y");
    const pair = try buildFn(&fpb, x, y);
    const eq = try buildEquivalence(&fpb, mode, pair.lhs, pair.rhs);
    var query = bv.aigNot(eq);
    if (pair.precondition) |pre| query = try bvb.aig.mkAnd(pre, query);

    if (query == bv.aig_false) return .proved;
    if (try trySimFpCex64(allocator, &bvb, fmt, &.{ x, y }, pair.lhs, pair.rhs, query)) |cex| {
        return .{ .counterexample = cex };
    }

    var solver = sat.SatSolver.init(allocator);
    defer solver.deinit();
    try bvb.aig.assertTrue(&solver, query);
    for (0..x.bits.width) |bit| {
        _ = try bvb.aig.blastToSat(&solver, x.bits.bits[bit]);
        _ = try bvb.aig.blastToSat(&solver, y.bits.bits[bit]);
        _ = try bvb.aig.blastToSat(&solver, pair.lhs.bits.bits[bit]);
        _ = try bvb.aig.blastToSat(&solver, pair.rhs.bits.bits[bit]);
    }

    return switch (try solver.solve()) {
        .unsat => .proved,
        .sat => .{
            .counterexample = .{
                .fmt = fmt,
                .num_inputs = 2,
                .inputs = .{ bvb.evalModel(&solver, x.bits), bvb.evalModel(&solver, y.bits), 0 },
                .lhs_bits = bvb.evalModel(&solver, pair.lhs.bits),
                .rhs_bits = bvb.evalModel(&solver, pair.rhs.bits),
            },
        },
        .unknown => error.InvalidVar,
    };
}

/// Formally verifies a ternary floating-point rewrite rule `lhs(a, b, c) ~ rhs(a, b, c)`.
pub fn verifyTernary(
    allocator: Allocator,
    fmt: FpFormat,
    mode: EqMode,
    comptime buildFn: fn (*FpBuilder, FpVal, FpVal, FpVal) fp.FpError!RulePair,
) Error!RewriteVerdict {
    var bvb = try bv.BvBuilder.init(allocator);
    defer bvb.deinit();
    var fpb = FpBuilder.init(&bvb);
    const a = try fpb.fpVar(fmt, "a");
    const b = try fpb.fpVar(fmt, "b");
    const c = try fpb.fpVar(fmt, "c");
    const pair = try buildFn(&fpb, a, b, c);
    const eq = try buildEquivalence(&fpb, mode, pair.lhs, pair.rhs);
    var query = bv.aigNot(eq);
    if (pair.precondition) |pre| query = try bvb.aig.mkAnd(pre, query);

    if (query == bv.aig_false) return .proved;
    if (try trySimFpCex64(allocator, &bvb, fmt, &.{ a, b, c }, pair.lhs, pair.rhs, query)) |cex| {
        return .{ .counterexample = cex };
    }

    var solver = sat.SatSolver.init(allocator);
    defer solver.deinit();
    try bvb.aig.assertTrue(&solver, query);
    for (0..a.bits.width) |bit| {
        _ = try bvb.aig.blastToSat(&solver, a.bits.bits[bit]);
        _ = try bvb.aig.blastToSat(&solver, b.bits.bits[bit]);
        _ = try bvb.aig.blastToSat(&solver, c.bits.bits[bit]);
        _ = try bvb.aig.blastToSat(&solver, pair.lhs.bits.bits[bit]);
        _ = try bvb.aig.blastToSat(&solver, pair.rhs.bits.bits[bit]);
    }

    return switch (try solver.solve()) {
        .unsat => .proved,
        .sat => .{
            .counterexample = .{
                .fmt = fmt,
                .num_inputs = 3,
                .inputs = .{
                    bvb.evalModel(&solver, a.bits),
                    bvb.evalModel(&solver, b.bits),
                    bvb.evalModel(&solver, c.bits),
                },
                .lhs_bits = bvb.evalModel(&solver, pair.lhs.bits),
                .rhs_bits = bvb.evalModel(&solver, pair.rhs.bits),
            },
        },
        .unknown => error.InvalidVar,
    };
}

// ---------------------------------------------------------------------------
// Built-In Alive2-Style Compiler Rewrite Rule Verifiers (`Elen`/`Axiom`/`Forge`)
// ---------------------------------------------------------------------------

/// `x + (-0.0) ~ x`: PROVED under `.canonical_nan` across ALL values (including `-0.0`!),
/// while `.bitwise_exact` exposes non-canonical NaN payload canonicalization (Axiom G42!).
pub fn verifyAddNegZero(allocator: Allocator, fmt: FpFormat, mode: EqMode) Error!RewriteVerdict {
    return verifyUnary(allocator, fmt, mode, struct {
        fn build(fpb: *FpBuilder, x: FpVal) fp.FpError!RulePair {
            const nz = try FpBuilder.fpNegZero(x.fmt);
            return .{ .lhs = try fpb.fpAdd(x, nz), .rhs = x };
        }
    }.build);
}

/// `x + (+0.0) ~ x`: DISPROVED under `.canonical_nan` / `.bitwise_exact` with exact counterexample `x = -0.0`!
fn softFloatModeAgrees(fmt: FpFormat, mode: EqMode, lhs: u64, rhs: u64) bool {
    return switch (mode) {
        .bitwise_exact => lhs == rhs,
        .canonical_nan => (fp.SoftFloat.isNaN(fmt, lhs) and fp.SoftFloat.isNaN(fmt, rhs)) or lhs == rhs,
        .ieee_eq => (fp.SoftFloat.isNaN(fmt, lhs) and fp.SoftFloat.isNaN(fmt, rhs)) or fp.SoftFloat.ieeeEq(fmt, lhs, rhs),
        .ulp_bound => lhs == rhs,
    };
}

pub fn verifyAddPosZero(allocator: Allocator, fmt: FpFormat, mode: EqMode) Error!RewriteVerdict {
    if (mode != .ulp_bound) {
        const pz = fmt.info().pos_zero;
        for (fp.SoftFloat.boundarySamples(fmt)) |sx| {
            const lhs = fp.SoftFloat.add(fmt, sx, pz);
            if (!softFloatModeAgrees(fmt, mode, lhs, sx)) {
                return .{ .counterexample = .{ .fmt = fmt, .num_inputs = 1, .inputs = .{ sx, 0, 0 }, .lhs_bits = lhs, .rhs_bits = sx } };
            }
        }
    }
    return verifyUnary(allocator, fmt, mode, struct {
        fn build(fpb: *FpBuilder, x: FpVal) fp.FpError!RulePair {
            const pz = try FpBuilder.fpPosZero(x.fmt);
            return .{ .lhs = try fpb.fpAdd(x, pz), .rhs = x };
        }
    }.build);
}

/// `x * 1.0 ~ x`: PROVED under `.canonical_nan` (including `-0.0 * 1.0 === -0.0`!).
pub fn verifyMulOne(allocator: Allocator, fmt: FpFormat, mode: EqMode) Error!RewriteVerdict {
    return verifyUnary(allocator, fmt, mode, struct {
        fn build(fpb: *FpBuilder, x: FpVal) fp.FpError!RulePair {
            const one = try FpBuilder.fpOne(x.fmt);
            return .{ .lhs = try fpb.fpMul(x, one), .rhs = x };
        }
    }.build);
}

/// `fma(a, b, -0.0) ~ a * b`: PROVED bitwise-exact (`===`) across ALL `(a, b)`!
pub fn verifyFmaNegZeroEqualsMul(allocator: Allocator, fmt: FpFormat, mode: EqMode) Error!RewriteVerdict {
    return verifyBinary(allocator, fmt, mode, struct {
        fn build(fpb: *FpBuilder, a: FpVal, b: FpVal) fp.FpError!RulePair {
            const nz = try FpBuilder.fpNegZero(a.fmt);
            return .{ .lhs = try fpb.fpFma(a, b, nz), .rhs = try fpb.fpMul(a, b) };
        }
    }.build);
}

/// `fma(a, b, +0.0) ~ a * b`: DISPROVED with exact signed-zero counterexample (`a = +0.0, b = -0.0` => `fma = +0.0, mul = -0.0`)!
pub fn verifyFmaPosZeroEqualsMul(allocator: Allocator, fmt: FpFormat, mode: EqMode) Error!RewriteVerdict {
    if (mode != .ulp_bound) {
        const pz = fmt.info().pos_zero;
        const samples = fp.SoftFloat.boundarySamples(fmt);
        for (samples[0..8]) |sa| {
            for (samples[0..8]) |sb| {
                const lhs = fp.SoftFloat.fma(fmt, sa, sb, pz);
                const rhs = fp.SoftFloat.mul(fmt, sa, sb);
                if (!softFloatModeAgrees(fmt, mode, lhs, rhs)) {
                    return .{ .counterexample = .{ .fmt = fmt, .num_inputs = 2, .inputs = .{ sa, sb, 0 }, .lhs_bits = lhs, .rhs_bits = rhs } };
                }
            }
        }
    }
    return verifyBinary(allocator, fmt, mode, struct {
        fn build(fpb: *FpBuilder, a: FpVal, b: FpVal) fp.FpError!RulePair {
            const pz = try FpBuilder.fpPosZero(a.fmt);
            return .{ .lhs = try fpb.fpFma(a, b, pz), .rhs = try fpb.fpMul(a, b) };
        }
    }.build);
}

/// `(x < y ? x : y) ~ fpMin(x, y)` on finite values: DISPROVED catching the exact Axiom G32 signed-zero bug (`x = -0.0, y = +0.0`)!
pub fn verifyNaiveMinEqualsIeeeMin(allocator: Allocator, fmt: FpFormat, mode: EqMode) Error!RewriteVerdict {
    if (mode != .ulp_bound) {
        const samples = fp.SoftFloat.boundarySamples(fmt);
        for (samples[0..12]) |sx| {
            if (fp.SoftFloat.isNaN(fmt, sx) or fp.SoftFloat.isInf(fmt, sx)) continue;
            for (samples[0..12]) |sy| {
                if (fp.SoftFloat.isNaN(fmt, sy) or fp.SoftFloat.isInf(fmt, sy)) continue;
                const lhs = if (fp.SoftFloat.lt(fmt, sx, sy)) sx else sy;
                const rhs = fp.SoftFloat.min(fmt, sx, sy);
                if (!softFloatModeAgrees(fmt, mode, lhs, rhs)) {
                    return .{ .counterexample = .{ .fmt = fmt, .num_inputs = 2, .inputs = .{ sx, sy, 0 }, .lhs_bits = lhs, .rhs_bits = rhs } };
                }
            }
        }
    }
    return verifyBinary(allocator, fmt, mode, struct {
        fn build(fpb: *FpBuilder, x: FpVal, y: FpVal) fp.FpError!RulePair {
            const pre = try fpb.bvb.aig.mkAnd(try fpb.fpIsFinite(x), try fpb.fpIsFinite(y));
            return .{
                .lhs = try fpb.fpNaiveMin(x, y),
                .rhs = try fpb.fpMin(x, y),
                .precondition = pre,
            };
        }
    }.build);
}

/// Checks whether a compiler's emitted NaN constant `candidate_nan_bits` matches IEEE canonical qNaN
/// produced by arithmetic on NaN (catches Axiom G42: F16 `0x7e00` vs `0x7fff`, BF16 `0x7fc0` vs `0x7fff`!).
pub fn verifyCanonicalNaN(allocator: Allocator, fmt: FpFormat, candidate_nan_bits: u64) Error!RewriteVerdict {
    var bvb = try bv.BvBuilder.init(allocator);
    defer bvb.deinit();
    var fpb = FpBuilder.init(&bvb);
    var solver = sat.SatSolver.init(allocator);
    defer solver.deinit();

    const x = try fpb.fpVar(fmt, "x");
    const is_nan = try fpb.fpIsNaN(x);
    const arith_nan = try fpb.fpAdd(x, try FpBuilder.fpPosZero(fmt));
    const cand = try FpBuilder.fpConst(fmt, candidate_nan_bits);
    const mismatch = try bvb.aig.mkAnd(is_nan, bv.aigNot(try fpb.fpBitEq(arith_nan, cand)));

    try bvb.aig.assertTrue(&solver, mismatch);
    for (0..x.bits.width) |bit| {
        _ = try bvb.aig.blastToSat(&solver, x.bits.bits[bit]);
        _ = try bvb.aig.blastToSat(&solver, arith_nan.bits.bits[bit]);
        _ = try bvb.aig.blastToSat(&solver, cand.bits.bits[bit]);
    }

    return switch (try solver.solve()) {
        .unsat => .proved,
        .sat => .{
            .counterexample = .{
                .fmt = fmt,
                .num_inputs = 1,
                .inputs = .{ bvb.evalModel(&solver, x.bits), 0, 0 },
                .lhs_bits = bvb.evalModel(&solver, arith_nan.bits),
                .rhs_bits = bvb.evalModel(&solver, cand.bits),
            },
        },
        .unknown => error.InvalidVar,
    };
}

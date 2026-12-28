const std = @import("std");
const Allocator = std.mem.Allocator;
const expr = @import("expr.zig");
const analyzer_mod = @import("analyzer.zig");
const lia = @import("lia.zig");
const proof = @import("proof.zig");

const ExprArena = expr.ExprArena;
const Analyzer = analyzer_mod.Analyzer;
const Modular = analyzer_mod.Modular;
const LiaSolver = lia.LiaSolver;
const ProofChecker = proof.ProofChecker;

// ---------------------------------------------------------------------------
// 1. TMA & Vectorized Load Alignment + Inner-Loop Tail Bounds Elimination
// ---------------------------------------------------------------------------

pub const TiledScheduleSpec = struct {
    bm: i128,
    bk: i128,
    cta_threads: i128,
    elem_bytes: i128,
    vec_elems: i128,
    base_align_bytes: i128 = 128,
    required_align_bytes: i128 = 16,
    /// Optional concrete M/K dimensions; when `null`, proven symbolically for all `M, K >= 0`.
    m_concrete: ?i128 = null,
    k_concrete: ?i128 = null,
    /// Symbolic divisibility assumptions (used when `m_concrete` / `k_concrete` is `null`).
    m_divisible_by_bm: bool = true,
    k_divisible_by_bk: bool = true,
    /// Optional explicit leading dimension in elements; when `null`, row stride equals `K`.
    stride_elems: ?i128 = null,
};

pub const TmaAlignmentReport = struct {
    aligned_16b: bool,
    aligned_128b: bool,
    tma_box_aligned_128b: bool,
    aligned_required: bool,
    cta_fits_tile: bool,
    m_tail_eliminated: bool,
    k_tail_eliminated: bool,
    all_verified: bool,
    addr_modular: Modular,
    tma_box_modular: Modular,
    failure_reason: ?[]const u8,
};

/// Symbolically proves 16B/128B byte alignment and eliminates M/K inner-loop tail
/// bounds checks for a tiled GPU schedule using `ExprArena` + `Analyzer`.
pub fn verifyTmaAndVectorAlignment(
    allocator: Allocator,
    spec: TiledScheduleSpec,
) (Allocator.Error || expr.Error)!TmaAlignmentReport {
    if (spec.bm <= 0 or spec.bk <= 0 or spec.cta_threads <= 0 or
        spec.elem_bytes <= 0 or spec.vec_elems <= 0 or spec.required_align_bytes <= 0)
    {
        return .{
            .aligned_16b = false,
            .aligned_128b = false,
            .tma_box_aligned_128b = false,
            .aligned_required = false,
            .cta_fits_tile = false,
            .m_tail_eliminated = false,
            .k_tail_eliminated = false,
            .all_verified = false,
            .addr_modular = Modular.top,
            .tma_box_modular = Modular.top,
            .failure_reason = "invalid non-positive schedule parameter",
        };
    }

    if (@rem(spec.bk, spec.vec_elems) != 0) {
        return .{
            .aligned_16b = false,
            .aligned_128b = false,
            .tma_box_aligned_128b = false,
            .aligned_required = false,
            .cta_fits_tile = false,
            .m_tail_eliminated = false,
            .k_tail_eliminated = false,
            .all_verified = false,
            .addr_modular = Modular.top,
            .tma_box_modular = Modular.top,
            .failure_reason = "BK is not divisible by vec_elems",
        };
    }

    const vecs_per_row = @divExact(spec.bk, spec.vec_elems);

    var arena = ExprArena.init(allocator);
    defer arena.deinit();

    const v_m = try arena.declareIntVar("M");
    const v_k = try arena.declareIntVar("K");
    const v_tile_m = try arena.declareIntVar("tile_m");
    const v_k_tile = try arena.declareIntVar("k_tile");
    const v_tid = try arena.declareIntVar("tid");
    const v_base = try arena.declareIntVar("base");

    const e_m = try arena.varExpr(v_m);
    const e_k = try arena.varExpr(v_k);
    const e_tile_m = try arena.varExpr(v_tile_m);
    const e_k_tile = try arena.varExpr(v_k_tile);
    const e_tid = try arena.varExpr(v_tid);
    const e_base = try arena.varExpr(v_base);

    const e_bm = try arena.intConst(spec.bm);
    const e_bk = try arena.intConst(spec.bk);
    const e_vpr = try arena.intConst(vecs_per_row);
    const e_ve = try arena.intConst(spec.vec_elems);
    const e_eb = try arena.intConst(spec.elem_bytes);

    // Tile coordinates derived from thread index `tid in [0, CTA)`.
    const e_row_in_tile = try arena.floordiv(e_tid, e_vpr);
    const e_col_vec = try arena.mod(e_tid, e_vpr);
    const e_col_in_tile = try arena.mul(e_col_vec, e_ve);

    const e_global_row = try arena.add(try arena.mul(e_tile_m, e_bm), e_row_in_tile);
    const e_global_col = try arena.add(try arena.mul(e_k_tile, e_bk), e_col_in_tile);
    const e_global_col_end = try arena.add(e_global_col, e_ve);

    const e_stride = if (spec.stride_elems) |s| try arena.intConst(s) else e_k;

    // Thread vectorized load byte address and TMA 2D tile-box origin byte address.
    const e_elem_off = try arena.add(try arena.mul(e_global_row, e_stride), e_global_col);
    const e_byte_addr = try arena.add(e_base, try arena.mul(e_elem_off, e_eb));

    const e_tma_off = try arena.add(
        try arena.mul(try arena.mul(e_tile_m, e_bm), e_stride),
        try arena.mul(e_k_tile, e_bk),
    );
    const e_tma_addr = try arena.add(e_base, try arena.mul(e_tma_off, e_eb));

    // Bounds & tail-elimination queries.
    const e_m_tiles = try arena.floordiv(e_m, e_bm);
    const e_k_tiles = try arena.floordiv(e_k, e_bk);
    const q_row_in_bm = try arena.lt(e_row_in_tile, e_bm);
    const q_col_in_bk = try arena.le(try arena.add(e_col_in_tile, e_ve), e_bk);
    const q_m_in_bounds = try arena.lt(e_global_row, e_m);
    const q_k_in_bounds = try arena.le(e_global_col_end, e_k);
    const e_m_rem = try arena.mod(e_m, e_bm);
    const e_k_rem = try arena.mod(e_k, e_bk);

    var an = Analyzer.init(allocator, &arena);
    defer an.deinit();

    // Base pointer alignment & thread bounds `0 <= tid < CTA`.
    try an.assumeDivisible(e_base, spec.base_align_bytes);
    try an.assumeRange(v_tid, 0, spec.cta_threads - 1);

    // M and K assumptions.
    if (spec.m_concrete) |mc| {
        try an.assumeRange(v_m, mc, mc);
    } else {
        try an.assumeRange(v_m, 0, analyzer_mod.Interval.max_finite);
        if (spec.m_divisible_by_bm) try an.assumeDivisible(e_m, spec.bm);
    }
    if (spec.k_concrete) |kc| {
        try an.assumeRange(v_k, kc, kc);
    } else {
        try an.assumeRange(v_k, 0, analyzer_mod.Interval.max_finite);
        if (spec.k_divisible_by_bk) try an.assumeDivisible(e_k, spec.bk);
    }

    // Tile loop induction bounds: `0 <= tile_m < M / BM`, `0 <= k_tile < K / BK`.
    try an.assumeRange(v_tile_m, 0, analyzer_mod.Interval.max_finite);
    try an.assumeLt(e_tile_m, e_m_tiles);
    try an.assumeRange(v_k_tile, 0, analyzer_mod.Interval.max_finite);
    try an.assumeLt(e_k_tile, e_k_tiles);
    try an.prepare();

    const cta_fits_tile = an.canProve(q_row_in_bm) and an.canProve(q_col_in_bk);
    const m_tail_eliminated = an.canProveZero(e_m_rem) and cta_fits_tile and an.canProve(q_m_in_bounds);
    const k_tail_eliminated = an.canProveZero(e_k_rem) and cta_fits_tile and an.canProve(q_k_in_bounds);

    const addr_info = an.eval(e_byte_addr);
    const tma_info = an.eval(e_tma_addr);

    const aligned_16b = an.canProveAligned(e_byte_addr, 16);
    const aligned_128b = an.canProveAligned(e_byte_addr, 128);
    const tma_box_aligned_128b = an.canProveAligned(e_tma_addr, 128);
    const aligned_required = an.canProveAligned(e_byte_addr, spec.required_align_bytes);

    var failure_reason: ?[]const u8 = null;
    if (!cta_fits_tile) {
        failure_reason = "CTA thread mapping exceeds tile bounds [0, BM) x [0, BK)";
    } else if (!aligned_required) {
        failure_reason = "vectorized load address does not satisfy required byte alignment";
    } else if (!m_tail_eliminated) {
        failure_reason = "M inner-loop tail guard cannot be eliminated";
    } else if (!k_tail_eliminated) {
        failure_reason = "K inner-loop tail guard cannot be eliminated";
    }

    return .{
        .aligned_16b = aligned_16b,
        .aligned_128b = aligned_128b,
        .tma_box_aligned_128b = tma_box_aligned_128b,
        .aligned_required = aligned_required,
        .cta_fits_tile = cta_fits_tile,
        .m_tail_eliminated = m_tail_eliminated,
        .k_tail_eliminated = k_tail_eliminated,
        .all_verified = failure_reason == null,
        .addr_modular = addr_info.modular,
        .tma_box_modular = tma_info.modular,
        .failure_reason = failure_reason,
    };
}

// ---------------------------------------------------------------------------
// 2. Blackwell / Hopper Warp-Specialized `mbarrier` Protocol Verifier
// ---------------------------------------------------------------------------

pub const BarrierDecl = struct {
    id: u32,
    init_arrive_count: u32,
    initial_phase: u1 = 0,
};

pub const MbarrierOp = union(enum) {
    /// Normal `mbarrier.arrive` incrementing arrive count by `count`.
    arrive: struct { barrier_id: u32, phase: u32, count: u32 = 1 },
    /// `mbarrier.arrive.expect_tx` incrementing arrive count AND expected async tx bytes.
    arrive_expect_tx: struct { barrier_id: u32, phase: u32, count: u32 = 1, tx_bytes: u64 },
    /// `mbarrier.expect_tx` / `.noinc` — adds expected tx bytes WITHOUT incrementing arrive count!
    expect_tx_noinc: struct { barrier_id: u32, phase: u32, tx_bytes: u64 },
    /// Async TMA (`cp.async.bulk.tensor`) transaction byte completion.
    tma_complete_tx: struct { barrier_id: u32, phase: u32, tx_bytes: u64 },
    /// Consumer `mbarrier.try_wait.parity` waiting for `phase` with `expected_parity`.
    wait_parity: struct { barrier_id: u32, phase: u32, expected_parity: u1 },
};

pub const MbarrierProtocol = struct {
    barriers: []const BarrierDecl,
    ops: []const MbarrierOp,
};

pub const MbarrierViolationKind = enum {
    unknown_barrier,
    zero_init_arrive_count,
    under_arrive_deadlock,
    over_arrive_corruption,
    tx_bytes_underflow_deadlock,
    tx_bytes_overflow_corruption,
    parity_mismatch,
    missing_prior_phase,
};

pub const MbarrierViolation = struct {
    kind: MbarrierViolationKind,
    barrier_id: u32,
    phase: u32,
    expected: u64,
    actual: u64,
};

pub const MbarrierReport = struct {
    ok: bool,
    phases_checked: usize,
    violation: ?MbarrierViolation,
};

const PhaseKey = struct {
    barrier_id: u32,
    phase: u32,
};

const PhaseAccum = struct {
    arrive_count: u64 = 0,
    expected_tx_bytes: u64 = 0,
    completed_tx_bytes: u64 = 0,
    wait_count: u32 = 0,
};

/// Statically verifies every `(barrier, phase)` transition in a warp-specialized `mbarrier` protocol.
/// Catches G73 `.noinc` under-arrive deadlocks, over-arrivals, TMA `tx_bytes` mismatches,
/// wrong wait parity bits, and skipped prior phases.
pub fn verifyMbarrierProtocol(
    allocator: Allocator,
    protocol: MbarrierProtocol,
) Allocator.Error!MbarrierReport {
    var decl_map: std.AutoHashMapUnmanaged(u32, BarrierDecl) = .empty;
    defer decl_map.deinit(allocator);

    for (protocol.barriers) |decl| {
        if (decl.init_arrive_count == 0) {
            return .{
                .ok = false,
                .phases_checked = 0,
                .violation = .{
                    .kind = .zero_init_arrive_count,
                    .barrier_id = decl.id,
                    .phase = 0,
                    .expected = 1,
                    .actual = 0,
                },
            };
        }
        try decl_map.put(allocator, decl.id, decl);
    }

    var phases: std.AutoHashMapUnmanaged(PhaseKey, PhaseAccum) = .empty;
    defer phases.deinit(allocator);
    var max_phase_by_bar: std.AutoHashMapUnmanaged(u32, u32) = .empty;
    defer max_phase_by_bar.deinit(allocator);

    for (protocol.ops) |op| {
        const key: PhaseKey = switch (op) {
            .arrive => |a| .{ .barrier_id = a.barrier_id, .phase = a.phase },
            .arrive_expect_tx => |a| .{ .barrier_id = a.barrier_id, .phase = a.phase },
            .expect_tx_noinc => |a| .{ .barrier_id = a.barrier_id, .phase = a.phase },
            .tma_complete_tx => |a| .{ .barrier_id = a.barrier_id, .phase = a.phase },
            .wait_parity => |w| .{ .barrier_id = w.barrier_id, .phase = w.phase },
        };

        const decl = decl_map.get(key.barrier_id) orelse {
            return .{
                .ok = false,
                .phases_checked = 0,
                .violation = .{
                    .kind = .unknown_barrier,
                    .barrier_id = key.barrier_id,
                    .phase = key.phase,
                    .expected = 0,
                    .actual = 0,
                },
            };
        };

        if (op == .wait_parity) {
            const expected_p: u1 = @truncate((key.phase & 1) ^ @as(u32, decl.initial_phase));
            if (op.wait_parity.expected_parity != expected_p) {
                return .{
                    .ok = false,
                    .phases_checked = 0,
                    .violation = .{
                        .kind = .parity_mismatch,
                        .barrier_id = key.barrier_id,
                        .phase = key.phase,
                        .expected = expected_p,
                        .actual = op.wait_parity.expected_parity,
                    },
                };
            }
        }

        const entry = try phases.getOrPut(allocator, key);
        if (!entry.found_existing) entry.value_ptr.* = .{};

        switch (op) {
            .arrive => |a| entry.value_ptr.arrive_count +|= a.count,
            .arrive_expect_tx => |a| {
                entry.value_ptr.arrive_count +|= a.count;
                entry.value_ptr.expected_tx_bytes +|= a.tx_bytes;
            },
            .expect_tx_noinc => |a| {
                // `.noinc` intentionally does NOT increment `arrive_count`!
                entry.value_ptr.expected_tx_bytes +|= a.tx_bytes;
            },
            .tma_complete_tx => |a| entry.value_ptr.completed_tx_bytes +|= a.tx_bytes,
            .wait_parity => entry.value_ptr.wait_count +|= 1,
        }

        const mp = try max_phase_by_bar.getOrPut(allocator, key.barrier_id);
        if (!mp.found_existing or key.phase > mp.value_ptr.*) {
            mp.value_ptr.* = key.phase;
        }
    }

    // Check every barrier's phases 0..max_phase in deterministic order.
    var checked: usize = 0;
    for (protocol.barriers) |decl| {
        const max_p = max_phase_by_bar.get(decl.id) orelse continue;
        var phase: u32 = 0;
        while (phase <= max_p) : (phase += 1) {
            const acc = phases.get(.{ .barrier_id = decl.id, .phase = phase }) orelse {
                return .{
                    .ok = false,
                    .phases_checked = checked,
                    .violation = .{
                        .kind = .missing_prior_phase,
                        .barrier_id = decl.id,
                        .phase = phase,
                        .expected = decl.init_arrive_count,
                        .actual = 0,
                    },
                };
            };
            checked += 1;

            if (acc.arrive_count < decl.init_arrive_count) {
                return .{
                    .ok = false,
                    .phases_checked = checked,
                    .violation = .{
                        .kind = .under_arrive_deadlock,
                        .barrier_id = decl.id,
                        .phase = phase,
                        .expected = decl.init_arrive_count,
                        .actual = acc.arrive_count,
                    },
                };
            }
            if (acc.arrive_count > decl.init_arrive_count) {
                return .{
                    .ok = false,
                    .phases_checked = checked,
                    .violation = .{
                        .kind = .over_arrive_corruption,
                        .barrier_id = decl.id,
                        .phase = phase,
                        .expected = decl.init_arrive_count,
                        .actual = acc.arrive_count,
                    },
                };
            }
            if (acc.completed_tx_bytes < acc.expected_tx_bytes) {
                return .{
                    .ok = false,
                    .phases_checked = checked,
                    .violation = .{
                        .kind = .tx_bytes_underflow_deadlock,
                        .barrier_id = decl.id,
                        .phase = phase,
                        .expected = acc.expected_tx_bytes,
                        .actual = acc.completed_tx_bytes,
                    },
                };
            }
            if (acc.completed_tx_bytes > acc.expected_tx_bytes) {
                return .{
                    .ok = false,
                    .phases_checked = checked,
                    .violation = .{
                        .kind = .tx_bytes_overflow_corruption,
                        .barrier_id = decl.id,
                        .phase = phase,
                        .expected = acc.expected_tx_bytes,
                        .actual = acc.completed_tx_bytes,
                    },
                };
            }
        }
    }

    return .{
        .ok = true,
        .phases_checked = checked,
        .violation = null,
    };
}

// ---------------------------------------------------------------------------
// 3. Affine Strided Tensor View Injectivity Verifier (Proof-Carrying!)
// ---------------------------------------------------------------------------

pub const TensorViewSpec = struct {
    offset: i128 = 0,
    shape: []const i128,
    strides: []const i128,
};

pub const AliasingWitness = struct {
    allocator: Allocator,
    point_a: []i128,
    point_b: []i128,
    common_addr: i128,

    pub fn deinit(self: *AliasingWitness) void {
        self.allocator.free(self.point_a);
        self.allocator.free(self.point_b);
    }
};

pub const InjectivityResult = union(enum) {
    injective: struct {
        subproblems_proved: usize,
        proofs_verified: usize,
    },
    non_injective: AliasingWitness,

    pub fn deinit(self: *InjectivityResult) void {
        switch (self.*) {
            .injective => {},
            .non_injective => |*w| w.deinit(),
        }
    }
};

pub const InjectivityError = lia.Error || error{
    ShapeStrideMismatch,
    ProofVerificationFailed,
};

/// Proves whether an affine strided tensor view `offset + sum(idx_k * stride_k)` is
/// injective on `[0, shape_k)` (no write-aliasing hazard).
/// - On `.non_injective`: returns two distinct in-bounds coordinates colliding at `common_addr`.
/// - On `.injective`: proves every symmetry-broken collision subproblem UNSAT with `LiaSolver`
///   and independently verifies every certificate with `ProofChecker.verify`!
pub fn verifyViewInjectivity(
    allocator: Allocator,
    view: TensorViewSpec,
) InjectivityError!InjectivityResult {
    if (view.shape.len != view.strides.len) return error.ShapeStrideMismatch;
    const rank = view.shape.len;

    // Empty domain box is vacuously injective.
    for (view.shape) |dim| {
        if (dim <= 0) return .{ .injective = .{ .subproblems_proved = 0, .proofs_verified = 0 } };
    }

    // Immediate zero-stride broadcast check on any non-trivial dimension (`shape_k >= 2`).
    for (view.shape, view.strides, 0..) |dim, stride, axis| {
        if (dim >= 2 and stride == 0) {
            const pa = try allocator.alloc(i128, rank);
            errdefer allocator.free(pa);
            const pb = try allocator.alloc(i128, rank);
            @memset(pa, 0);
            @memset(pb, 0);
            pb[axis] = 1;
            return .{
                .non_injective = .{
                    .allocator = allocator,
                    .point_a = pa,
                    .point_b = pb,
                    .common_addr = view.offset,
                },
            };
        }
    }

    // Symmetry-broken collision search: first non-zero delta coordinate `lead` satisfies
    // `1 <= delta[lead] <= shape[lead] - 1`, `delta[k] = 0` for `k < lead`,
    // `-(shape[k] - 1) <= delta[k] <= shape[k] - 1` for `k > lead`,
    // and `sum_{k >= lead} stride[k] * delta[k] == 0`.
    var subproblems_proved: usize = 0;
    var proofs_verified: usize = 0;

    for (0..rank) |lead| {
        if (view.shape[lead] <= 1) continue;

        var solver = LiaSolver.init(allocator);
        defer solver.deinit();

        var eq_terms: std.ArrayList(lia.Term) = .empty;
        defer eq_terms.deinit(allocator);

        // `1 <= delta[lead] <= shape[lead] - 1`
        const lead_var: u32 = @intCast(lead);
        try solver.addGe(&.{.{ .var_id = lead_var, .coeff = 1 }}, 1);
        try solver.addLe(&.{.{ .var_id = lead_var, .coeff = 1 }}, view.shape[lead] - 1);
        try eq_terms.append(allocator, .{ .var_id = lead_var, .coeff = view.strides[lead] });

        for (lead + 1..rank) |k| {
            if (view.shape[k] <= 1) continue;
            const k_var: u32 = @intCast(k);
            const bound = view.shape[k] - 1;
            try solver.addGe(&.{.{ .var_id = k_var, .coeff = 1 }}, -bound);
            try solver.addLe(&.{.{ .var_id = k_var, .coeff = 1 }}, bound);
            try eq_terms.append(allocator, .{ .var_id = k_var, .coeff = view.strides[k] });
        }

        try solver.addEq(eq_terms.items, 0);

        var res = try solver.solve();
        defer res.deinit(allocator);

        switch (res) {
            .sat => |model| {
                const pa = try allocator.alloc(i128, rank);
                errdefer allocator.free(pa);
                const pb = try allocator.alloc(i128, rank);
                errdefer allocator.free(pb);
                @memset(pa, 0);
                @memset(pb, 0);

                var addr_a = view.offset;
                var addr_b = view.offset;
                for (lead..rank) |k| {
                    if (view.shape[k] <= 1) continue;
                    const delta = model.get(@intCast(k));
                    if (delta >= 0) {
                        pa[k] = delta;
                        pb[k] = 0;
                    } else {
                        pa[k] = 0;
                        pb[k] = -delta;
                    }
                    addr_a += pa[k] * view.strides[k];
                    addr_b += pb[k] * view.strides[k];
                }
                std.debug.assert(addr_a == addr_b);
                return .{
                    .non_injective = .{
                        .allocator = allocator,
                        .point_a = pa,
                        .point_b = pb,
                        .common_addr = addr_a,
                    },
                };
            },
            .unsat => |cert| {
                var snap = try solver.snapshotProblem();
                defer snap.deinit();
                if (!(try ProofChecker.verifyChecked(allocator, snap.asProblem(), cert))) {
                    return error.ProofVerificationFailed;
                }
                subproblems_proved += 1;
                proofs_verified += 1;
            },
        }
    }

    return .{
        .injective = .{
            .subproblems_proved = subproblems_proved,
            .proofs_verified = proofs_verified,
        },
    };
}

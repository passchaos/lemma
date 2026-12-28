const std = @import("std");
const Io = std.Io;
const lemma = @import("lemma");

fn nsPerOp(start: Io.Timestamp, end: Io.Timestamp, iters: usize) f64 {
    const elapsed_ns = start.durationTo(end).nanoseconds;
    return @as(f64, @floatFromInt(elapsed_ns)) / @as(f64, @floatFromInt(iters));
}

fn printRow(writer: anytype, name: []const u8, iters: usize, ns: f64) !void {
    try writer.print("  {s:<46} {d:>8} iters  {d:>9.3} us/op  ({d:>8.1} ns/op)\n", .{
        name,
        iters,
        ns / 1000.0,
        ns,
    });
}

pub fn main(init: std.process.Init) !void {
    const io = init.io;
    const gpa = init.gpa;

    var stdout_buf: [4096]u8 = undefined;
    var stdout_fw: Io.File.Writer = .init(.stdout(), io, &stdout_buf);
    const out = &stdout_fw.interface;

    try out.print("lemma Phase 1 Microbenchmarks (ReleaseFast)\n", .{});
    try out.print("=======================================================================================\n", .{});

    // 1. Hot-path zero-alloc Analyzer query (TMA 16B/128B alignment + symbolic K-tail elimination)
    {
        var arena = lemma.ExprArena.init(gpa);
        defer arena.deinit();
        const v_k = try arena.declareIntVar("K");
        const v_kt = try arena.declareIntVar("k_tile");
        const v_in = try arena.declareIntVar("inner");
        const v_base = try arena.declareIntVar("base");
        const e_k = try arena.varExpr(v_k);
        const e_kt = try arena.varExpr(v_kt);
        const e_in = try arena.varExpr(v_in);
        const e_base = try arena.varExpr(v_base);
        const c64 = try arena.intConst(64);
        const c2 = try arena.intConst(2);

        const e_col = try arena.add(try arena.mul(e_kt, c64), e_in);
        const q_tail = try arena.lt(e_col, e_k);
        const e_addr = try arena.add(e_base, try arena.mul(e_col, c2));

        var an = lemma.Analyzer.init(gpa, &arena);
        defer an.deinit();
        try an.assumeRange(v_k, 0, lemma.Interval.max_finite);
        try an.assumeDivisible(e_k, 64);
        try an.assumeRange(v_kt, 0, lemma.Interval.max_finite);
        try an.assumeLt(e_kt, try arena.floordiv(e_k, c64));
        try an.assumeRange(v_in, 0, 63);
        try an.assumeModular(v_in, 0, 8);
        try an.assumeDivisible(e_base, 128);
        try an.prepare();

        const iters: usize = 100_000;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const ok1 = an.canProve(q_tail);
            const ok2 = an.canProveAligned(e_addr, 16);
            sink += @intFromBool(ok1 and ok2);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "Analyzer hot query (tail + 16B align, 0-alloc)", iters, nsPerOp(t0, t1, iters));
    }

    // 2. End-to-end verifyTmaAndVectorAlignment (BF16 symbolic GEMM schedule)
    {
        const iters: usize = 5_000;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const rep = try lemma.compiler.verifyTmaAndVectorAlignment(gpa, .{
                .bm = 64,
                .bk = 64,
                .cta_threads = 128,
                .elem_bytes = 2,
                .vec_elems = 8,
            });
            sink += @intFromBool(rep.all_verified);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "verifyTmaAndVectorAlignment (symbolic BF16)", iters, nsPerOp(t0, t1, iters));
    }

    // 3. Blackwell warp-specialized mbarrier protocol verifier (4 phases + G73 .noinc check)
    {
        const bars = [_]lemma.compiler.BarrierDecl{
            .{ .id = 0, .init_arrive_count = 1 },
            .{ .id = 1, .init_arrive_count = 4 },
        };
        const ops = [_]lemma.compiler.MbarrierOp{
            .{ .arrive_expect_tx = .{ .barrier_id = 0, .phase = 0, .count = 1, .tx_bytes = 16384 } },
            .{ .tma_complete_tx = .{ .barrier_id = 0, .phase = 0, .tx_bytes = 16384 } },
            .{ .wait_parity = .{ .barrier_id = 0, .phase = 0, .expected_parity = 0 } },
            .{ .arrive = .{ .barrier_id = 1, .phase = 0, .count = 4 } },
            .{ .wait_parity = .{ .barrier_id = 1, .phase = 0, .expected_parity = 0 } },
            .{ .arrive_expect_tx = .{ .barrier_id = 0, .phase = 1, .count = 1, .tx_bytes = 16384 } },
            .{ .tma_complete_tx = .{ .barrier_id = 0, .phase = 1, .tx_bytes = 16384 } },
            .{ .wait_parity = .{ .barrier_id = 0, .phase = 1, .expected_parity = 1 } },
            .{ .arrive = .{ .barrier_id = 1, .phase = 1, .count = 4 } },
            .{ .wait_parity = .{ .barrier_id = 1, .phase = 1, .expected_parity = 1 } },
            .{ .arrive_expect_tx = .{ .barrier_id = 0, .phase = 2, .count = 1, .tx_bytes = 16384 } },
            .{ .tma_complete_tx = .{ .barrier_id = 0, .phase = 2, .tx_bytes = 16384 } },
            .{ .wait_parity = .{ .barrier_id = 0, .phase = 2, .expected_parity = 0 } },
            .{ .arrive = .{ .barrier_id = 1, .phase = 2, .count = 4 } },
            .{ .wait_parity = .{ .barrier_id = 1, .phase = 2, .expected_parity = 0 } },
        };
        const iters: usize = 20_000;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const rep = try lemma.compiler.verifyMbarrierProtocol(gpa, .{ .barriers = &bars, .ops = &ops });
            sink += @intFromBool(rep.ok);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "verifyMbarrierProtocol (6 phases, 2 barriers)", iters, nsPerOp(t0, t1, iters));
    }

    // 4a. verifyViewInjectivity (3D transposed + padded tensor + ProofChecker)
    {
        const iters: usize = 2_000;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            var res = try lemma.compiler.verifyViewInjectivity(gpa, .{
                .offset = 128,
                .shape = &.{ 8, 16, 32 },
                .strides = &.{ 512, 1, 16 },
            });
            sink += @intFromBool(res == .injective);
            res.deinit();
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "verifyViewInjectivity (3D transposed + proof)", iters, nsPerOp(t0, t1, iters));
    }

    // 4b. verifyViewInjectivity (subtle coprime interleaved [4,3] strides [3,4] + ProofChecker)
    {
        const iters: usize = 2_000;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            var res = try lemma.compiler.verifyViewInjectivity(gpa, .{
                .offset = 0,
                .shape = &.{ 4, 3 },
                .strides = &.{ 3, 4 },
            });
            sink += @intFromBool(res == .injective);
            res.deinit();
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "verifyViewInjectivity (coprime [4,3] + proof)", iters, nsPerOp(t0, t1, iters));
    }

    // 5. Presburger LIA (Gomory fractional cut UNSAT + independent ProofChecker verification)
    {
        const iters: usize = 2_000;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            var s = lemma.LiaSolver.init(gpa);
            defer s.deinit();
            try s.addLe(&.{ .{ .var_id = 0, .coeff = 2 }, .{ .var_id = 1, .coeff = 1 } }, 2);
            try s.addLe(&.{ .{ .var_id = 0, .coeff = -2 }, .{ .var_id = 1, .coeff = 1 } }, 0);
            try s.addGe(&.{.{ .var_id = 1, .coeff = 1 }}, 1);
            var res = try s.solve();
            defer res.deinit(gpa);
            var snap = try s.snapshotProblem();
            defer snap.deinit();
            const verified = lemma.ProofChecker.verify(gpa, snap.asProblem(), res.unsat);
            sink += @intFromBool(verified);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "LiaSolver Gomory-cut UNSAT + ProofChecker", iters, nsPerOp(t0, t1, iters));
    }

    // 6a. 0-1 ILP Multi-root exact E-Graph DAG extraction (8 e-classes, 16 e-nodes, 3 roots)
    {
        const enodes = [_]lemma.ilp.ENodeSpec{
            .{ .eclass = 0, .cost = 12, .child_eclasses = &.{} },
            .{ .eclass = 0, .cost = 3, .child_eclasses = &.{ 3, 4 } },
            .{ .eclass = 1, .cost = 11, .child_eclasses = &.{} },
            .{ .eclass = 1, .cost = 2, .child_eclasses = &.{ 3, 5 } },
            .{ .eclass = 2, .cost = 13, .child_eclasses = &.{} },
            .{ .eclass = 2, .cost = 3, .child_eclasses = &.{ 4, 5 } },
            .{ .eclass = 3, .cost = 8, .child_eclasses = &.{} },
            .{ .eclass = 3, .cost = 2, .child_eclasses = &.{ 6, 7 } },
            .{ .eclass = 4, .cost = 9, .child_eclasses = &.{} },
            .{ .eclass = 4, .cost = 3, .child_eclasses = &.{6} },
            .{ .eclass = 5, .cost = 7, .child_eclasses = &.{} },
            .{ .eclass = 5, .cost = 2, .child_eclasses = &.{7} },
            .{ .eclass = 6, .cost = 4, .child_eclasses = &.{} },
            .{ .eclass = 6, .cost = 5, .child_eclasses = &.{} },
            .{ .eclass = 7, .cost = 4, .child_eclasses = &.{} },
            .{ .eclass = 7, .cost = 6, .child_eclasses = &.{} },
        };
        const iters: usize = 1_000;
        var sink: i128 = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            var res = try lemma.ilp.solveEgraphDagExtraction(gpa, 8, &enodes, &.{ 0, 1, 2 });
            sink += res.optimal.objective;
            res.deinit();
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "IlpSolver E-Graph DAG extraction (8c/16n/3r)", iters, nsPerOp(t0, t1, iters));
    }

    // 6b. 0-1 ILP Multi-dimensional SPMD sharding placement (6-op Transformer block x 3 strategies)
    {
        const ops = [_]lemma.ilp.SpmdOpSpec{
            .{ .strategy_costs = &.{ 10, 14, 18 }, .strategy_memory = &.{ 40, 20, 12 } },
            .{ .strategy_costs = &.{ 12, 11, 16 }, .strategy_memory = &.{ 36, 18, 10 } },
            .{ .strategy_costs = &.{ 9, 13, 15 }, .strategy_memory = &.{ 32, 16, 10 } },
            .{ .strategy_costs = &.{ 15, 16, 14 }, .strategy_memory = &.{ 48, 24, 14 } },
            .{ .strategy_costs = &.{ 11, 12, 17 }, .strategy_memory = &.{ 38, 19, 11 } },
            .{ .strategy_costs = &.{ 14, 13, 15 }, .strategy_memory = &.{ 44, 22, 13 } },
        };
        const reshard = [_]i64{
            0, 6, 8,
            6, 0, 4,
            8, 4, 0,
        };
        const edges = [_]lemma.ilp.SpmdEdgeSpec{
            .{ .src_op = 0, .dst_op = 1, .reshard_costs = &reshard },
            .{ .src_op = 1, .dst_op = 2, .reshard_costs = &reshard },
            .{ .src_op = 2, .dst_op = 3, .reshard_costs = &reshard },
            .{ .src_op = 3, .dst_op = 4, .reshard_costs = &reshard },
            .{ .src_op = 4, .dst_op = 5, .reshard_costs = &reshard },
        };
        const iters: usize = 500;
        var sink: i128 = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            var res = try lemma.ilp.solveSpmdSharding(gpa, &ops, &edges, 108);
            sink += res.optimal.objective;
            res.deinit();
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "IlpSolver SPMD sharding (6 ops x 3 strats)", iters, nsPerOp(t0, t1, iters));
    }

    try out.print("=======================================================================================\n", .{});
    try out.flush();
}

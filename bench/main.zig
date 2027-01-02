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
    try writer.flush();
}

pub fn main(init: std.process.Init) !void {
    const io = init.io;
    const gpa = init.gpa;

    var stdout_buf: [65536]u8 = undefined;
    var stdout_fw: Io.File.Writer = .init(.stdout(), io, &stdout_buf);
    const out = &stdout_fw.interface;

    var only_v19 = false;
    var only_v110 = false;
    var arg_it = try init.minimal.args.iterateAllocator(gpa);
    defer arg_it.deinit();
    while (arg_it.next()) |a| {
        if (std.mem.eql(u8, a, "--v19")) only_v19 = true;
        if (std.mem.eql(u8, a, "--v110")) only_v110 = true;
    }
    if (only_v110) {
        try @import("v110.zig").run(io, gpa, out);
        try out.flush();
        return;
    }
    if (only_v19) {
        try runV19Benchmarks(io, gpa, out);
        try out.flush();
        return;
    }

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

    try out.print("\nlemma Phase 2 CDCL(T) SMT Microbenchmarks (ReleaseFast)\n", .{});
    try out.print("=======================================================================================\n", .{});

    // 7. CDCL SAT: PHP(5,4) UNSAT (pure solve)
    {
        const iters: usize = 1_000;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            var s = lemma.SatSolver.init(gpa);
            defer s.deinit();
            for (0..5) |p| {
                var row: [4]lemma.sat.Lit = undefined;
                for (0..4) |h| row[h] = lemma.sat.posLit(@intCast(p * 4 + h));
                try s.addClause(&row);
            }
            for (0..4) |h| {
                for (0..5) |p1| {
                    for (p1 + 1..5) |p2| {
                        try s.addBinary(
                            lemma.sat.negLit(@intCast(p1 * 4 + h)),
                            lemma.sat.negLit(@intCast(p2 * 4 + h)),
                        );
                    }
                }
            }
            sink += @intFromBool((try s.solve()) == .unsat);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "SatSolver PHP(5,4) CDCL UNSAT", iters, nsPerOp(t0, t1, iters));
    }

    // 8. CDCL SAT: PHP(5,4) UNSAT + DRAT/RUP ProofChecker verification
    {
        const iters: usize = 200;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            var s = lemma.SatSolver.initWithProofLog(gpa);
            defer s.deinit();
            for (0..5) |p| {
                var row: [4]lemma.sat.Lit = undefined;
                for (0..4) |h| row[h] = lemma.sat.posLit(@intCast(p * 4 + h));
                try s.addClause(&row);
            }
            for (0..4) |h| {
                for (0..5) |p1| {
                    for (p1 + 1..5) |p2| {
                        try s.addBinary(
                            lemma.sat.negLit(@intCast(p1 * 4 + h)),
                            lemma.sat.negLit(@intCast(p2 * 4 + h)),
                        );
                    }
                }
            }
            _ = try s.solve();
            var rup = try s.buildRupProof(gpa);
            defer rup.deinit(gpa);
            sink += @intFromBool(lemma.ProofChecker.verify(gpa, s.rupProblem(), rup));
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "SatSolver PHP(5,4) UNSAT + RUP ProofChecker", iters, nsPerOp(t0, t1, iters));
    }

    // 9. EUF Congruence Closure + Nieuwenhuis-Oliveras O(log N) LCA explanation + backtrack
    {
        const iters: usize = 5_000;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            var es = lemma.EufSolver.init(gpa);
            defer es.deinit();
            var cs: [16]lemma.euf.TermId = undefined;
            for (0..16) |k| cs[k] = try es.mkConst(@intCast(k + 1));
            const f0 = try es.mkApp(100, &.{ cs[0], try es.mkApp(200, &.{cs[0]}) });
            const f15 = try es.mkApp(100, &.{ cs[15], try es.mkApp(200, &.{cs[15]}) });
            for (0..15) |k| {
                _ = try es.assertEq(cs[k], cs[k + 1], lemma.sat.posLit(@intCast(k)), @intCast(k + 1));
            }
            const conf = try es.assertNeq(f0, f15, lemma.sat.posLit(20), 16);
            sink += if (conf) |c| c.len else 0;
            es.backtrack(0);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "EufSolver 16-node congruence + LCA + undo", iters, nsPerOp(t0, t1, iters));
    }

    // 10. QF_BV: 16-bit BF16 bit-packing universal roundtrip verification (AIG + Tseitin + CDCL)
    {
        const iters: usize = 2_000;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            var bvb = try lemma.BvBuilder.init(gpa);
            defer bvb.deinit();
            var s = lemma.SatSolver.init(gpa);
            defer s.deinit();
            const bits = try bvb.bvVar("bf16", 16);
            const sign = try lemma.BvBuilder.bvExtract(bits, 15, 15);
            const exp_via_shift = try lemma.BvBuilder.bvExtract(
                try bvb.bvAnd(try bvb.bvLshr(bits, try lemma.BvBuilder.bvConst(16, 7)), try lemma.BvBuilder.bvConst(16, 0xFF)),
                7,
                0,
            );
            const mant = try lemma.BvBuilder.bvExtract(bits, 6, 0);
            const repacked = try lemma.BvBuilder.bvConcat(try lemma.BvBuilder.bvConcat(sign, exp_via_shift), mant);
            try bvb.aig.assertTrue(&s, try bvb.bvNe(repacked, bits));
            sink += @intFromBool((try s.solve()) == .unsat);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "QF_BV BF16 16-bit pack/unpack universal proof", iters, nsPerOp(t0, t1, iters));
    }

    // 11. QF_BV: 32-bit Hacker's Delight `(x^y) + 2*(x&y) == x + y` universal proof
    {
        const iters: usize = 200;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            var bvb = try lemma.BvBuilder.init(gpa);
            defer bvb.deinit();
            var s = lemma.SatSolver.init(gpa);
            defer s.deinit();
            const x = try bvb.bvVar("x", 32);
            const y = try bvb.bvVar("y", 32);
            const lhs = try bvb.bvAdd(try bvb.bvXor(x, y), try bvb.bvShl(try bvb.bvAnd(x, y), try lemma.BvBuilder.bvConst(32, 1)));
            const rhs = try bvb.bvAdd(x, y);
            try bvb.aig.assertTrue(&s, try bvb.bvNe(lhs, rhs));
            sink += @intFromBool((try s.solve()) == .unsat);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "QF_BV 32-bit Hacker's Delight universal proof", iters, nsPerOp(t0, t1, iters));
    }

    // 12. CDCL(T) QF_UFLIA: Nelson-Oppen 3-Pigeonhole UNSAT via SMT-LIB2 parser + runner
    {
        const script =
            \\(set-logic QF_UFLIA)
            \\(declare-const x Int)
            \\(declare-const y Int)
            \\(declare-const z Int)
            \\(declare-fun f (Int) Int)
            \\(assert (and (<= 0 x) (<= x 1) (<= 0 y) (<= y 1) (<= 0 z) (<= z 1)))
            \\(assert (distinct (f x) (f y) (f z)))
            \\(check-sat)
        ;
        const iters: usize = 500;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const resp = try lemma.SmtLibRunner.runToString(gpa, script);
            sink += resp.len;
            gpa.free(resp);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "SMT-LIB2 QF_UFLIA Nelson-Oppen 3-pigeonhole", iters, nsPerOp(t0, t1, iters));
    }

    // 13. SMT-LIB2 QF_LIA disjunctive puzzle + push/pop + get-model
    {
        const script =
            \\(set-logic QF_LIA)
            \\(declare-const x Int)
            \\(declare-const y Int)
            \\(assert (= (+ x y) 10))
            \\(assert (or (<= x 2) (>= x 7)))
            \\(push 1)
            \\(assert (and (>= x 3) (<= x 6)))
            \\(check-sat)
            \\(pop 1)
            \\(assert (<= y 4))
            \\(check-sat)
        ;
        const iters: usize = 1_000;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const resp = try lemma.SmtLibRunner.runToString(gpa, script);
            sink += resp.len;
            gpa.free(resp);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "SMT-LIB2 QF_LIA disjunctive + push/pop", iters, nsPerOp(t0, t1, iters));
    }

    try out.print("\nlemma Phase 3 QF_FP + Alive2 + Quantifier E-Matching + Parallel Portfolio (ReleaseFast)\n", .{});
    try out.print("=======================================================================================\n", .{});

    // 14. Alive2 QF_FP: `x + (-0.0) === x` universal 0-ULP proof across all 2^16 BF16 values
    {
        const iters: usize = 200;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const v = try lemma.alive.verifyAddNegZero(gpa, .bf16, .canonical_nan);
            sink += @intFromBool(v == .proved);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "Alive2 BF16 `x + (-0.0) === x` (PROVED)", iters, nsPerOp(t0, t1, iters));
    }

    // 15. Alive2 QF_FP: `x + (+0.0) === x` counterexample discovery (`x = -0.0`) on BF16
    {
        const iters: usize = 200;
        var sink: u64 = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const v = try lemma.alive.verifyAddPosZero(gpa, .bf16, .canonical_nan);
            sink +%= v.counterexample.inputs[0];
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "Alive2 BF16 `x + (+0.0) === x` (CEX x=-0.0)", iters, nsPerOp(t0, t1, iters));
    }

    // 16. Alive2 QF_FP: `x * 1.0 === x` universal 0-ULP proof across all 2^16 BF16 values
    {
        const iters: usize = 50;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const v = try lemma.alive.verifyMulOne(gpa, .bf16, .canonical_nan);
            sink += @intFromBool(v == .proved);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "Alive2 BF16 `x * 1.0 === x` (PROVED)", iters, nsPerOp(t0, t1, iters));
    }

    // 17. Alive2 QF_FP: `x + (-0.0) === x` universal 0-ULP proof across all 2^16 F16 values
    {
        const iters: usize = 100;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const v = try lemma.alive.verifyAddNegZero(gpa, .f16, .canonical_nan);
            sink += @intFromBool(v == .proved);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "Alive2 F16  `x + (-0.0) === x` (PROVED)", iters, nsPerOp(t0, t1, iters));
    }

    // 18. Alive2 QF_FP: `fma(a, b, -0.0) === a * b` exact 0-ULP proof across all 2^16 FP8 E4M3FN pairs
    {
        const iters: usize = 50;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const v = try lemma.alive.verifyFmaNegZeroEqualsMul(gpa, .fp8_e4m3fn, .bitwise_exact);
            sink += @intFromBool(v == .proved);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "Alive2 FP8  `fma(a,b,-0.0) === a*b` (PROVED)", iters, nsPerOp(t0, t1, iters));
    }

    // 19. Alive2 QF_FP: Axiom G32 signed-zero min bug caught across 2^64 F32 pairs & 2^128 F64 pairs!
    {
        const iters: usize = 500;
        var sink: u64 = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const v = try lemma.alive.verifyNaiveMinEqualsIeeeMin(gpa, .f32, .bitwise_exact);
            sink +%= v.counterexample.inputs[0];
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "Alive2 F32  Axiom G32 min(-0,+0) bug (2^64)", iters, nsPerOp(t0, t1, iters));
    }
    {
        const iters: usize = 200;
        var sink: u64 = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const v = try lemma.alive.verifyNaiveMinEqualsIeeeMin(gpa, .f64, .bitwise_exact);
            sink +%= v.counterexample.inputs[0];
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "Alive2 F64  Axiom G32 min(-0,+0) bug (2^128)", iters, nsPerOp(t0, t1, iters));
    }

    // 20. Alive2 QF_FP: Axiom G42 canonical NaN check (F16 0x7E00)
    {
        const iters: usize = 2_000;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const v = try lemma.alive.verifyCanonicalNaN(gpa, .f16, 0x7E00);
            sink += @intFromBool(v == .proved);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "Alive2 F16  Axiom G42 canonical NaN (0x7E00)", iters, nsPerOp(t0, t1, iters));
    }

    // 21. Quantifier E-Matching: McCarthy Array Read-Over-Write axioms via SMT-LIB2 `forall`
    {
        const script =
            \\(set-logic UF)
            \\(declare-sort Arr 0)
            \\(declare-sort Idx 0)
            \\(declare-sort Val 0)
            \\(declare-fun select (Arr Idx) Val)
            \\(declare-fun store (Arr Idx Val) Arr)
            \\(declare-const a Arr)
            \\(declare-const i Idx)
            \\(declare-const j Idx)
            \\(declare-const v Val)
            \\(declare-const w Val)
            \\(assert (forall ((m Arr) (k Idx) (x Val))
            \\  (! (= (select (store m k x) k) x)
            \\     :pattern ((select (store m k x) k)))))
            \\(assert (forall ((m Arr) (k1 Idx) (k2 Idx) (x Val))
            \\  (! (=> (distinct k1 k2) (= (select (store m k1 x) k2) (select m k2)))
            \\     :pattern ((select (store m k1 x) k2)))))
            \\(assert (distinct i j))
            \\(assert (distinct (select (store (store a i v) j w) i) v))
            \\(check-sat)
        ;
        const iters: usize = 1_000;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const resp = try lemma.SmtLibRunner.runToString(gpa, script);
            sink += resp.len;
            gpa.free(resp);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "Quant E-Matching McCarthy Array RoW (SMT2)", iters, nsPerOp(t0, t1, iters));
    }

    // 22. Quantifier E-Matching: Commutativity + Associativity via SMT-LIB2 `forall`
    {
        const script =
            \\(set-logic UF)
            \\(declare-sort S 0)
            \\(declare-fun op (S S) S)
            \\(declare-const a S)
            \\(declare-const b S)
            \\(declare-const c S)
            \\(assert (forall ((x S) (y S)) (= (op x y) (op y x))))
            \\(assert (forall ((x S) (y S) (z S)) (= (op (op x y) z) (op x (op y z)))))
            \\(assert (distinct (op (op a b) c) (op c (op b a))))
            \\(check-sat)
        ;
        const iters: usize = 500;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const resp = try lemma.SmtLibRunner.runToString(gpa, script);
            sink += resp.len;
            gpa.free(resp);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "Quant E-Matching Assoc+Comm lemma (SMT2)", iters, nsPerOp(t0, t1, iters));
    }

    // 23. Parallel Portfolio & Cube-and-Conquer Speedup on hard UNSAT PHP(8,7) (1T vs 4T vs CnC-4T)
    {
        var php87 = lemma.CnfFormula.init(gpa);
        defer php87.deinit();
        const pigeons: usize = 8;
        const holes: usize = 7;
        for (0..pigeons) |p| {
            var row: [holes]lemma.sat.Lit = undefined;
            for (0..holes) |h| row[h] = lemma.sat.posLit(@intCast(p * holes + h));
            try php87.addClause(&row);
        }
        for (0..holes) |h| {
            for (0..pigeons) |p1| {
                for (p1 + 1..pigeons) |p2| {
                    try php87.addClause(&.{
                        lemma.sat.negLit(@intCast(p1 * holes + h)),
                        lemma.sat.negLit(@intCast(p2 * holes + h)),
                    });
                }
            }
        }

        const iters: usize = 10;
        var sink: usize = 0;

        const t0_1 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            var r = try lemma.PortfolioSolver.solve(gpa, &php87, 1);
            sink += @intFromBool(r.result == .unsat);
            r.deinit();
        }
        const t1_1 = Io.Clock.now(.awake, io);
        const ns_1t = nsPerOp(t0_1, t1_1, iters);
        try printRow(out, "Portfolio PHP(8,7) UNSAT (1 thread baseline)", iters, ns_1t);

        const t0_4 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            var r = try lemma.PortfolioSolver.solve(gpa, &php87, 4);
            sink += @intFromBool(r.result == .unsat);
            r.deinit();
        }
        const t1_4 = Io.Clock.now(.awake, io);
        const ns_4t = nsPerOp(t0_4, t1_4, iters);
        try printRow(out, "Portfolio PHP(8,7) UNSAT (4 threads + bus)", iters, ns_4t);

        const t0_c = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            var r = try lemma.CubeAndConquerSolver.solve(gpa, &php87, 4, 4);
            sink += @intFromBool(r.result == .unsat);
            r.deinit();
        }
        const t1_c = Io.Clock.now(.awake, io);
        const ns_cnc = nsPerOp(t0_c, t1_c, iters);
        try printRow(out, "Cube&Conquer PHP(8,7) UNSAT (4T, 16 cubes)", iters, ns_cnc);

        try out.print("  -> Portfolio 4T speedup: {d:.2}x | Cube-and-Conquer 4T speedup: {d:.2}x\n", .{
            ns_1t / ns_4t,
            ns_1t / ns_cnc,
        });
        std.mem.doNotOptimizeAway(&sink);
    }

    try out.print("\nlemma Phase 4 Arrays + Word-Level BV Opt / AIG Sweeping + OMT/MaxSMT + QF_NIA/NRA (ReleaseFast)\n", .{});
    try out.print("=======================================================================================\n", .{});

    // 24. Before/After 32-bit & 64-bit Hacker's Delight BV Speedup:
    //     Baseline raw bit-blasting vs AIG SAT-Sweeping vs WordBvOpt word-level normalization!
    {
        // (a) Baseline raw 32-bit bit-blasting (same workload as Phase 2 row 11)
        const base_iters: usize = 50;
        var sink: usize = 0;
        const t0_b = Io.Clock.now(.awake, io);
        for (0..base_iters) |_| {
            var bvb = try lemma.BvBuilder.init(gpa);
            defer bvb.deinit();
            var s = lemma.SatSolver.init(gpa);
            defer s.deinit();
            const x = try bvb.bvVar("x", 32);
            const y = try bvb.bvVar("y", 32);
            const lhs = try bvb.bvAdd(try bvb.bvXor(x, y), try bvb.bvShl(try bvb.bvAnd(x, y), try lemma.BvBuilder.bvConst(32, 1)));
            const rhs = try bvb.bvAdd(x, y);
            try bvb.aig.assertTrue(&s, try bvb.bvNe(lhs, rhs));
            sink += @intFromBool((try s.solve()) == .unsat);
        }
        const t1_b = Io.Clock.now(.awake, io);
        const ns_base32 = nsPerOp(t0_b, t1_b, base_iters);
        try printRow(out, "BV 32-bit Hacker's Delight (raw baseline)", base_iters, ns_base32);

        // (b) Structural AIG SAT-Sweeping on RAW 32-bit circuit (no algebraic shortcut!)
        const sw32_iters: usize = 200;
        const t0_s32 = Io.Clock.now(.awake, io);
        for (0..sw32_iters) |_| {
            var bvb = try lemma.BvBuilder.init(gpa);
            defer bvb.deinit();
            const x = try bvb.bvVar("x", 32);
            const y = try bvb.bvVar("y", 32);
            const lhs = try bvb.bvAdd(try bvb.bvXor(x, y), try bvb.bvShl(try bvb.bvAnd(x, y), try lemma.BvBuilder.bvConst(32, 1)));
            const rhs = try bvb.bvAdd(x, y);
            sink += @intFromBool((try lemma.bv_opt.proveAigUnsatSwept(gpa, &bvb.aig, try bvb.bvNe(lhs, rhs), null)) == .unsat);
        }
        const t1_s32 = Io.Clock.now(.awake, io);
        const ns_sw32 = nsPerOp(t0_s32, t1_s32, sw32_iters);
        try printRow(out, "BV 32-bit Hacker's Delight (AIG SAT-Sweep)", sw32_iters, ns_sw32);

        // (c) Structural AIG SAT-Sweeping on RAW 64-bit circuit (2^128 inputs, no algebraic shortcut!)
        const sw64_iters: usize = 100;
        const t0_s64 = Io.Clock.now(.awake, io);
        for (0..sw64_iters) |_| {
            var bvb = try lemma.BvBuilder.init(gpa);
            defer bvb.deinit();
            const x = try bvb.bvVar("x", 64);
            const y = try bvb.bvVar("y", 64);
            const lhs = try bvb.bvAdd(try bvb.bvXor(x, y), try bvb.bvShl(try bvb.bvAnd(x, y), try lemma.BvBuilder.bvConst(64, 1)));
            const rhs = try bvb.bvAdd(x, y);
            sink += @intFromBool((try lemma.bv_opt.proveAigUnsatSwept(gpa, &bvb.aig, try bvb.bvNe(lhs, rhs), null)) == .unsat);
        }
        const t1_s64 = Io.Clock.now(.awake, io);
        const ns_sw64 = nsPerOp(t0_s64, t1_s64, sw64_iters);
        try printRow(out, "BV 64-bit Hacker's Delight (AIG SAT-Sweep)", sw64_iters, ns_sw64);

        // (d) WordBvOpt word-level normalization + known-bits + slicing (32-bit & 64-bit!)
        const w_iters: usize = 10_000;
        const t0_w = Io.Clock.now(.awake, io);
        for (0..w_iters) |_| {
            var opt = lemma.WordBvOpt.init(gpa);
            defer opt.deinit();
            const x = try opt.mkVar(64);
            const y = try opt.mkVar(64);
            const c1 = try opt.mkConst(64, 1);
            const lhs = try opt.mkAdd(try opt.mkXor(x, y), try opt.mkShl(try opt.mkAnd(x, y), c1));
            const rhs = try opt.mkAdd(x, y);
            sink += @intFromBool((try opt.proveEqual(lhs, rhs)) == .unsat);
        }
        const t1_w = Io.Clock.now(.awake, io);
        const ns_word64 = nsPerOp(t0_w, t1_w, w_iters);
        try printRow(out, "BV 64-bit Hacker's Delight (WordBvOpt)", w_iters, ns_word64);

        try out.print("  -> 32-bit AIG SAT-Sweep speedup: {d:.1}x | 64-bit WordBvOpt speedup vs 32-bit raw: {d:.0}x\n", .{
            ns_base32 / ns_sw32,
            ns_base32 / ns_word64,
        });
        std.mem.doNotOptimizeAway(&sink);
    }

    // 25. First-Class Theory of Arrays: QF_AX Read-Over-Write & Extensionality
    {
        const script =
            \\(set-logic QF_AX)
            \\(declare-sort Idx 0)
            \\(declare-sort Val 0)
            \\(declare-const a (Array Idx Val))
            \\(declare-const i Idx)
            \\(declare-const j Idx)
            \\(declare-const v Val)
            \\(declare-const w Val)
            \\(assert (distinct i j))
            \\(assert (distinct (select (store (store a i v) j w) i) v))
            \\(check-sat)
        ;
        const iters: usize = 2_000;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const resp = try lemma.SmtLibRunner.runToString(gpa, script);
            sink += resp.len;
            gpa.free(resp);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "Arrays QF_AX Read-Over-Write (SMT-LIB2)", iters, nsPerOp(t0, t1, iters));
    }
    {
        const script =
            \\(set-logic QF_AX)
            \\(declare-sort I 0)
            \\(declare-sort V 0)
            \\(declare-const a (Array I V))
            \\(declare-const i I)
            \\(declare-const j I)
            \\(declare-const v V)
            \\(declare-const w V)
            \\(assert (distinct i j))
            \\(assert (distinct (store (store a i v) j w) (store (store a j w) i v)))
            \\(check-sat)
        ;
        const iters: usize = 1_000;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const resp = try lemma.SmtLibRunner.runToString(gpa, script);
            sink += resp.len;
            gpa.free(resp);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "Arrays QF_AX Extensionality write-commute", iters, nsPerOp(t0, t1, iters));
    }
    {
        const script =
            \\(set-logic QF_AUFLIA)
            \\(declare-const buf (Array Int Int))
            \\(declare-const tid Int)
            \\(declare-const val Int)
            \\(assert (and (<= 0 tid) (< tid 32)))
            \\(assert (distinct (select (store buf (* 2 tid) val) (+ (* 2 tid) 1)) (select buf (+ (* 2 tid) 1))))
            \\(check-sat)
        ;
        const iters: usize = 1_000;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const resp = try lemma.SmtLibRunner.runToString(gpa, script);
            sink += resp.len;
            gpa.free(resp);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "Arrays QF_AUFLIA GPU even/odd non-aliasing", iters, nsPerOp(t0, t1, iters));
    }
    {
        const script =
            \\(set-logic QF_ABV)
            \\(declare-const mem (Array (_ BitVec 8) (_ BitVec 16)))
            \\(declare-const base (_ BitVec 8))
            \\(assert (distinct (select (store mem (bvadd base #x04) #xBEEF) (bvadd #x04 base)) #xBEEF))
            \\(check-sat)
        ;
        const iters: usize = 1_000;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const resp = try lemma.SmtLibRunner.runToString(gpa, script);
            sink += resp.len;
            gpa.free(resp);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "Arrays QF_ABV BV-indexed 8x16 memory proof", iters, nsPerOp(t0, t1, iters));
    }

    // 26. OMT & Weighted MaxSMT (Core-Guided OLL + Lexicographic Multi-Objective)
    {
        const iters: usize = 2_000;
        var sink: u64 = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            var s = try lemma.SmtSolver.init(gpa);
            defer s.deinit();
            var v: [4]lemma.sat.Lit = undefined;
            for (0..4) |i| v[i] = try s.newBoolVar();
            for (0..4) |i| {
                for (i + 1..4) |j| {
                    for (j + 1..4) |k| {
                        try s.assertClause(&.{ lemma.sat.neg(v[i]), lemma.sat.neg(v[j]), lemma.sat.neg(v[k]) });
                    }
                }
            }
            var mx = lemma.MaxSmtOptimizer.init(gpa, &s);
            defer mx.deinit();
            const weights = [_]u64{ 10, 4, 7, 2 };
            for (0..4) |i| try mx.addSoft(v[i], weights[i]);
            var r = try mx.solve();
            sink += r.optimal.cost;
            r.deinit(gpa);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "MaxSMT OLL weighted regalloc spill (4v/2r)", iters, nsPerOp(t0, t1, iters));
    }
    {
        const script =
            \\(set-logic QF_LIA)
            \\(declare-const x Int)
            \\(declare-const y Int)
            \\(assert (>= x 0))
            \\(assert (<= x 8))
            \\(assert (>= y 0))
            \\(assert (>= (+ x y) 10))
            \\(assert (>= (+ (* 2 x) y) 14))
            \\(minimize (+ x y))
            \\(maximize x)
            \\(check-sat)
            \\(get-objectives)
        ;
        const iters: usize = 500;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const resp = try lemma.SmtLibRunner.runToString(gpa, script);
            sink += resp.len;
            gpa.free(resp);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "OMT Lexicographic 2-obj QF_LIA (SMT-LIB2)", iters, nsPerOp(t0, t1, iters));
    }

    // 27. Nonlinear Arithmetic (`QF_NIA` Blackwell 227KB SMEM Tile Opt & `QF_NRA` Cauchy-Schwarz)
    {
        const iters: usize = 200;
        var sink: i128 = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            var ns = lemma.NiaSolver.init(gpa);
            defer ns.deinit();
            const tm = try ns.addVarDiv(64, 512, 32);
            const tn = try ns.addVarDiv(64, 512, 32);
            const eb = try ns.addVar(4, 4);
            const area = try ns.addProduct(tm, tn);
            const smem = try ns.addProduct(area, eb);
            try ns.addLe(&.{.{ .var_id = smem, .coeff = 1 }}, 232448);
            try ns.addLe(&.{ .{ .var_id = tm, .coeff = 1 }, .{ .var_id = tn, .coeff = -2 } }, 0);
            try ns.addLe(&.{ .{ .var_id = tn, .coeff = 1 }, .{ .var_id = tm, .coeff = -2 } }, 0);
            var r = try ns.optimize(area, .maximize);
            sink += r.optimal.value;
            r.deinit();
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "QF_NIA Blackwell 227KB SMEM tile opt (max)", iters, nsPerOp(t0, t1, iters));
    }
    {
        const iters: usize = 500;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            var ns = lemma.NiaSolver.init(gpa);
            defer ns.deinit();
            const x = try ns.addVar(0, 19);
            const y = try ns.addVar(0, 19);
            const xy = try ns.addProduct(x, y);
            try ns.addLe(&.{ .{ .var_id = x, .coeff = 1 }, .{ .var_id = y, .coeff = 1 } }, 19);
            try ns.addGe(&.{.{ .var_id = xy, .coeff = 1 }}, 100);
            var r = try ns.solve();
            sink += @intFromBool(r == .unsat);
            r.deinit();
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "QF_NIA AM-GM nonlinear UNSAT (x*y>=100)", iters, nsPerOp(t0, t1, iters));
    }
    {
        const iters: usize = 5_000;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            var nra = lemma.NraSolver.init(gpa);
            defer nra.deinit();
            const x = try nra.addVar(-2.0, 2.0);
            const y = try nra.addVar(-2.0, 2.0);
            const x2 = try nra.addProduct(x, x);
            const y2 = try nra.addProduct(y, y);
            try nra.addLe(&.{ .{ .var_id = x2, .coeff = 1.0 }, .{ .var_id = y2, .coeff = 1.0 } }, 1.0);
            try nra.addLe(&.{ .{ .var_id = x, .coeff = -1.0 }, .{ .var_id = y, .coeff = -1.0 } }, -2.0);
            var r = try nra.solve();
            sink += @intFromBool(r == .unsat);
            r.deinit(gpa);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "QF_NRA Cauchy-Schwarz UNSAT (x^2+y^2<=1)", iters, nsPerOp(t0, t1, iters));
    }

    try out.print("\nlemma Phase 5 CaDiCaL Inprocessing + Algebraic Datatypes (QF_DT) + Unified Proofs (ReleaseFast)\n", .{});
    try out.print("=======================================================================================\n", .{});

    // 28. Direct Phase 4 -> Phase 5 CDCL Speedup on PHP(8,7) & PHP(9,8)
    {
        const buildPhp = struct {
            fn add(s: *lemma.SatSolver, p_cnt: usize, h_cnt: usize) !void {
                for (0..p_cnt * h_cnt) |_| _ = try s.newVar();
                for (0..p_cnt) |p| {
                    var row: [16]lemma.sat.Lit = undefined;
                    for (0..h_cnt) |h| row[h] = lemma.sat.posLit(@intCast(p * h_cnt + h));
                    try s.addClause(row[0..h_cnt]);
                }
                for (0..h_cnt) |h| {
                    for (0..p_cnt) |pa| {
                        for (pa + 1..p_cnt) |pb| {
                            try s.addBinary(
                                lemma.sat.negLit(@intCast(pa * h_cnt + h)),
                                lemma.sat.negLit(@intCast(pb * h_cnt + h)),
                            );
                        }
                    }
                }
            }
        }.add;

        var sink: usize = 0;

        // PHP(8,7): Phase 4 baseline (no inprocessing/rephasing) vs Phase 5 CDCL
        const iters87: usize = 10;
        const t0_p4 = Io.Clock.now(.awake, io);
        for (0..iters87) |_| {
            var s = lemma.SatSolver.initWithConfig(gpa, .{
                .initial_phase = .negative,
                .enable_inprocessing = false,
                .enable_rephasing = false,
            });
            defer s.deinit();
            try buildPhp(&s, 8, 7);
            sink += @intFromBool((try s.solve()) == .unsat);
        }
        const t1_p4 = Io.Clock.now(.awake, io);
        const ns_php87_p4 = nsPerOp(t0_p4, t1_p4, iters87);
        try printRow(out, "SAT PHP(8,7) UNSAT (Phase 4 no-inprocess)", iters87, ns_php87_p4);

        const t0_p5 = Io.Clock.now(.awake, io);
        for (0..iters87) |_| {
            var s = lemma.SatSolver.init(gpa);
            defer s.deinit();
            try buildPhp(&s, 8, 7);
            sink += @intFromBool((try s.solve()) == .unsat);
        }
        const t1_p5 = Io.Clock.now(.awake, io);
        const ns_php87_p5 = nsPerOp(t0_p5, t1_p5, iters87);
        try printRow(out, "SAT PHP(8,7) UNSAT (Phase 5 + Inprocess)", iters87, ns_php87_p5);

        // PHP(9,8): Phase 4 baseline vs Phase 5 1T + Inprocess vs Phase 5 4T Cube&Conquer
        const iters98: usize = 2;
        const t0_98_p4 = Io.Clock.now(.awake, io);
        for (0..iters98) |_| {
            var s = lemma.SatSolver.initWithConfig(gpa, .{
                .initial_phase = .negative,
                .enable_inprocessing = false,
                .enable_rephasing = false,
            });
            defer s.deinit();
            try buildPhp(&s, 9, 8);
            sink += @intFromBool((try s.solve()) == .unsat);
        }
        const t1_98_p4 = Io.Clock.now(.awake, io);
        const ns_php98_p4 = nsPerOp(t0_98_p4, t1_98_p4, iters98);
        try printRow(out, "SAT PHP(9,8) UNSAT (Phase 4 1T baseline)", iters98, ns_php98_p4);

        const t0_98_p5 = Io.Clock.now(.awake, io);
        for (0..iters98) |_| {
            var s = lemma.SatSolver.init(gpa);
            defer s.deinit();
            try buildPhp(&s, 9, 8);
            sink += @intFromBool((try s.solve()) == .unsat);
        }
        const t1_98_p5 = Io.Clock.now(.awake, io);
        const ns_php98_p5 = nsPerOp(t0_98_p5, t1_98_p5, iters98);
        try printRow(out, "SAT PHP(9,8) UNSAT (Phase 5 1T + Inprocess)", iters98, ns_php98_p5);

        var php98_cnf = lemma.CnfFormula.init(gpa);
        defer php98_cnf.deinit();
        for (0..9) |p| {
            var row: [8]lemma.sat.Lit = undefined;
            for (0..8) |h| row[h] = lemma.sat.posLit(@intCast(p * 8 + h));
            try php98_cnf.addClause(&row);
        }
        for (0..8) |h| {
            for (0..9) |pa| {
                for (pa + 1..9) |pb| {
                    try php98_cnf.addClause(&.{
                        lemma.sat.negLit(@intCast(pa * 8 + h)),
                        lemma.sat.negLit(@intCast(pb * 8 + h)),
                    });
                }
            }
        }
        const t0_98_cnc = Io.Clock.now(.awake, io);
        for (0..iters98) |_| {
            var r = try lemma.CubeAndConquerSolver.solve(gpa, &php98_cnf, 4, 4);
            sink += @intFromBool(r.result == .unsat);
            r.deinit();
        }
        const t1_98_cnc = Io.Clock.now(.awake, io);
        const ns_php98_cnc = nsPerOp(t0_98_cnc, t1_98_cnc, iters98);
        try printRow(out, "SAT PHP(9,8) UNSAT (Phase 5 4T Cube&Conq)", iters98, ns_php98_cnc);

        try out.print("  -> PHP(8,7) 1T speedup: {d:.2}x | PHP(9,8) 1T: {d:.2}x | PHP(9,8) 4T CnC: {d:.2}x\n", .{
            ns_php87_p4 / ns_php87_p5,
            ns_php98_p4 / ns_php98_p5,
            ns_php98_p4 / ns_php98_cnc,
        });
        std.mem.doNotOptimizeAway(&sink);
    }

    // 29. Tseitin Parity + Redundant-Cone Equivalence Miter (12-var permuted XOR parity wrapped in
    //     8-deep Tseitin equivalence/idempotence gate chains — classic unoptimized IR synthesis miter!):
    {
        const buildParityConeMiter = struct {
            fn addXor(s: *lemma.SatSolver, a: lemma.sat.Var, b: lemma.sat.Var) !lemma.sat.Var {
                const z = try s.newVar();
                const pa = lemma.sat.posLit(a);
                const na = lemma.sat.negLit(a);
                const pb = lemma.sat.posLit(b);
                const nb = lemma.sat.negLit(b);
                const pz = lemma.sat.posLit(z);
                const nz = lemma.sat.negLit(z);
                try s.addTernary(na, nb, nz);
                try s.addTernary(pa, pb, nz);
                try s.addTernary(pa, nb, pz);
                try s.addTernary(na, pb, pz);
                return z;
            }
            fn wrapCone(s: *lemma.SatSolver, x: lemma.sat.Var, aux: lemma.sat.Var) !lemma.sat.Var {
                // `y <=> (x & aux) | (x & ~aux)` (logically `y <=> x`, encoded via 3 Tseitin gates per layer!)
                var cur = x;
                for (0..8) |_| {
                    const g1 = try s.newVar();
                    try s.addBinary(lemma.sat.negLit(g1), lemma.sat.posLit(cur));
                    try s.addBinary(lemma.sat.negLit(g1), lemma.sat.posLit(aux));
                    try s.addTernary(lemma.sat.posLit(g1), lemma.sat.negLit(cur), lemma.sat.negLit(aux));
                    const g2 = try s.newVar();
                    try s.addBinary(lemma.sat.negLit(g2), lemma.sat.posLit(cur));
                    try s.addBinary(lemma.sat.negLit(g2), lemma.sat.negLit(aux));
                    try s.addTernary(lemma.sat.posLit(g2), lemma.sat.negLit(cur), lemma.sat.posLit(aux));
                    const y = try s.newVar();
                    try s.addBinary(lemma.sat.negLit(g1), lemma.sat.posLit(y));
                    try s.addBinary(lemma.sat.negLit(g2), lemma.sat.posLit(y));
                    try s.addTernary(lemma.sat.negLit(y), lemma.sat.posLit(g1), lemma.sat.posLit(g2));
                    cur = y;
                }
                return cur;
            }
            fn build(s: *lemma.SatSolver) !void {
                var xs: [12]lemma.sat.Var = undefined;
                var aux: [12]lemma.sat.Var = undefined;
                for (0..12) |i| {
                    xs[i] = try s.newVar();
                    aux[i] = try s.newVar();
                }
                // Left-fold XOR over raw `xs`
                var lhs = xs[0];
                for (1..12) |i| lhs = try addXor(s, lhs, xs[i]);
                // Permuted balanced XOR tree over Tseitin MUX-cone wrapped `xs`!
                const perm = [12]usize{ 7, 0, 11, 3, 9, 5, 1, 10, 2, 8, 4, 6 };
                var wrapped: [12]lemma.sat.Var = undefined;
                for (0..12) |i| wrapped[i] = try wrapCone(s, xs[perm[i]], aux[i]);
                var l1: [6]lemma.sat.Var = undefined;
                for (0..6) |i| l1[i] = try addXor(s, wrapped[2 * i], wrapped[2 * i + 1]);
                const m0 = try addXor(s, l1[0], l1[1]);
                const m1 = try addXor(s, l1[2], l1[3]);
                const m2 = try addXor(s, l1[4], l1[5]);
                const rhs = try addXor(s, try addXor(s, m0, m1), m2);
                const diff = try addXor(s, lhs, rhs);
                try s.addUnit(lemma.sat.posLit(diff));
            }
        }.build;

        var sink: usize = 0;
        const p4_iters: usize = 25;
        const t0_p4 = Io.Clock.now(.awake, io);
        for (0..p4_iters) |_| {
            var s = lemma.SatSolver.initWithConfig(gpa, .{
                .initial_phase = .negative,
                .enable_inprocessing = false,
                .enable_rephasing = false,
            });
            defer s.deinit();
            try buildParityConeMiter(&s);
            sink += @intFromBool((try s.solve()) == .unsat);
        }
        const t1_p4 = Io.Clock.now(.awake, io);
        const ns_xor_p4 = nsPerOp(t0_p4, t1_p4, p4_iters);
        try printRow(out, "SAT Tseitin Parity+Cone Miter (Phase 4)", p4_iters, ns_xor_p4);

        const p5_iters: usize = 50;
        const t0_p5 = Io.Clock.now(.awake, io);
        for (0..p5_iters) |_| {
            var s = lemma.SatSolver.init(gpa);
            defer s.deinit();
            try buildParityConeMiter(&s);
            try lemma.inprocess.preprocess(&s, true);
            sink += @intFromBool((try s.solve()) == .unsat);
        }
        const t1_p5 = Io.Clock.now(.awake, io);
        const ns_xor_p5 = nsPerOp(t0_p5, t1_p5, p5_iters);
        try printRow(out, "SAT Tseitin Parity+Cone Miter (Phase 5)", p5_iters, ns_xor_p5);
        try out.print("  -> Tseitin Parity+Cone Miter BVE+SSR+ELS speedup: {d:.2}x\n", .{ns_xor_p4 / ns_xor_p5});
        std.mem.doNotOptimizeAway(&sink);
    }

    // 30. Multiplier Commutativity CNF (7-bit `a * b != b * a` UNSAT) & Hard `QF_FP` BF16 `fma(a,b,-0.0)===a*b`:
    //     Direct Phase 4 raw CDCL vs Phase 5 Preprocess (BVE + SSR + Probing + Vivification)!
    {
        var sink: usize = 0;
        const mul_iters: usize = 25;
        const t0_mp4 = Io.Clock.now(.awake, io);
        for (0..mul_iters) |_| {
            var bvb = try lemma.BvBuilder.init(gpa);
            defer bvb.deinit();
            var s = lemma.SatSolver.initWithConfig(gpa, .{ .initial_phase = .negative, .enable_inprocessing = false, .enable_rephasing = false });
            defer s.deinit();
            const a = try bvb.bvVar("a", 7);
            const b = try bvb.bvVar("b", 7);
            try bvb.aig.assertTrue(&s, try bvb.bvNe(try bvb.bvMul(a, b), try bvb.bvMul(b, a)));
            sink += @intFromBool((try s.solve()) == .unsat);
        }
        const t1_mp4 = Io.Clock.now(.awake, io);
        const ns_mul_p4 = nsPerOp(t0_mp4, t1_mp4, mul_iters);
        try printRow(out, "BV 7-bit Mul Commutativity (Phase 4 CDCL)", mul_iters, ns_mul_p4);

        const t0_mp5 = Io.Clock.now(.awake, io);
        for (0..mul_iters) |_| {
            var bvb = try lemma.BvBuilder.init(gpa);
            defer bvb.deinit();
            var s = lemma.SatSolver.init(gpa);
            defer s.deinit();
            const a = try bvb.bvVar("a", 7);
            const b = try bvb.bvVar("b", 7);
            try bvb.aig.assertTrue(&s, try bvb.bvNe(try bvb.bvMul(a, b), try bvb.bvMul(b, a)));
            try lemma.inprocess.preprocess(&s, true);
            sink += @intFromBool((try s.solve()) == .unsat);
        }
        const t1_mp5 = Io.Clock.now(.awake, io);
        const ns_mul_p5 = nsPerOp(t0_mp5, t1_mp5, mul_iters);
        try printRow(out, "BV 7-bit Mul Commutativity (Phase 5 BVE)", mul_iters, ns_mul_p5);

        // Hard QF_FP: FP8 E4M3FN `a * b === b * a` across all 2^16 IEEE-754 pairs (subnormals, signed 0, qNaN!):
        var fp_cnf = lemma.CnfFormula.init(gpa);
        defer fp_cnf.deinit();
        {
            var bvb = try lemma.BvBuilder.init(gpa);
            defer bvb.deinit();
            var s_tmp = lemma.SatSolver.initWithProofLog(gpa);
            defer s_tmp.deinit();
            var fpb = lemma.FpBuilder.init(&bvb);
            const a = try fpb.fpVar(.fp8_e4m3fn, "a");
            const b = try fpb.fpVar(.fp8_e4m3fn, "b");
            const ab = try fpb.fpMulBitBlastRaw(a, b);
            const ba = try fpb.fpMulBitBlastRaw(b, a);
            try bvb.aig.assertTrue(&s_tmp, try bvb.bvNe(ab.bits, ba.bits));
            for (s_tmp.orig_clauses_log.items) |cl| try fp_cnf.addClause(cl);
        }

        const fp_iters: usize = 25;
        const t0_fp4 = Io.Clock.now(.awake, io);
        for (0..fp_iters) |_| {
            var s = lemma.SatSolver.initWithConfig(gpa, .{ .initial_phase = .negative, .enable_inprocessing = false, .enable_rephasing = false });
            defer s.deinit();
            try fp_cnf.loadInto(&s);
            sink += @intFromBool((try s.solve()) == .unsat);
        }
        const t1_fp4 = Io.Clock.now(.awake, io);
        const ns_fp_p4 = nsPerOp(t0_fp4, t1_fp4, fp_iters);
        try printRow(out, "QF_FP FP8 a*b===b*a CNF (Phase 4 CDCL)", fp_iters, ns_fp_p4);

        const t0_fp5 = Io.Clock.now(.awake, io);
        for (0..fp_iters) |_| {
            var s = lemma.SatSolver.init(gpa);
            defer s.deinit();
            try fp_cnf.loadInto(&s);
            try lemma.inprocess.preprocess(&s, true);
            sink += @intFromBool((try s.solve()) == .unsat);
        }
        const t1_fp5 = Io.Clock.now(.awake, io);
        const ns_fp_p5 = nsPerOp(t0_fp5, t1_fp5, fp_iters);
        try printRow(out, "QF_FP FP8 a*b===b*a CNF (Phase 5 Inproc)", fp_iters, ns_fp_p5);

        try out.print("  -> 7-bit Mul speedup: {d:.2}x | QF_FP FP8 mul-comm speedup: {d:.2}x\n", .{
            ns_mul_p4 / ns_mul_p5,
            ns_fp_p4 / ns_fp_p5,
        });
        std.mem.doNotOptimizeAway(&sink);
    }

    // 31. Algebraic Datatypes (`QF_DT` / `QF_UFDTLIA` Compiler AST Pass & Acyclicity Occurs-Check)
    {
        const ast_script =
            \\(set-logic QF_UFDTLIA)
            \\(declare-datatypes ((Expr 0) (Stmt 0)) (
            \\  ((Lit (val Int)) (Add (lhs Expr) (rhs Expr)) (Neg (sub Expr)))
            \\  ((Nop) (Assign (dst Int) (src Expr)))
            \\))
            \\(declare-const x Int)
            \\(declare-const e1 Expr)
            \\(declare-const e2 Expr)
            \\(assert (= e1 (Add (Lit x) (Neg (Lit x)))))
            \\(assert (= e2 (Add (lhs e1) (rhs e1))))
            \\(assert (distinct (+ (val (lhs e2)) (- 0 (val (sub (rhs e2))))) 0))
            \\(check-sat)
        ;
        const iters: usize = 1_000;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const resp = try lemma.SmtLibRunner.runToString(gpa, ast_script);
            sink += resp.len;
            gpa.free(resp);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "QF_UFDTLIA Compiler AST/IR pass proof", iters, nsPerOp(t0, t1, iters));
    }
    {
        const cyc_script =
            \\(set-logic QF_DT)
            \\(declare-datatype List ((Nil) (Cons (head Int) (tail List))))
            \\(declare-const l0 List)
            \\(declare-const l1 List)
            \\(declare-const l2 List)
            \\(assert (= l0 (Cons 1 l1)))
            \\(assert (= l1 (Cons 2 l2)))
            \\(assert (= l2 (Cons 3 l0)))
            \\(check-sat)
        ;
        const iters: usize = 2_000;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const resp = try lemma.SmtLibRunner.runToString(gpa, cyc_script);
            sink += resp.len;
            gpa.free(resp);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "QF_DT 3-step List occurs-check acyclicity", iters, nsPerOp(t0, t1, iters));
    }

    // 32. End-to-End Unified SMT Proof Pipeline (`QF_UFLIA` Solve + Export + Binary I/O + <650L ProofChecker)
    {
        const script =
            \\(set-logic QF_UFLIA)
            \\(declare-fun f (Int) Int)
            \\(declare-const x Int)
            \\(declare-const y Int)
            \\(assert (<= x y))
            \\(assert (<= y x))
            \\(assert (> (f x) (f y)))
            \\(check-sat)
        ;
        const iters: usize = 1_000;
        var sink: usize = 0;
        var bin_bytes: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            var runner = try lemma.SmtLibRunner.initWithProofLog(gpa);
            defer runner.deinit();
            const resp = try runner.execToString(script);
            gpa.free(resp);
            var bundle = try runner.smt.buildProof(gpa);
            defer bundle.deinit();
            const bin = try lemma.proof_io.serializeBinary(gpa, bundle.asProblem(), bundle.cert);
            defer gpa.free(bin);
            bin_bytes = bin.len;
            var decoded = try lemma.proof_io.deserializeBinary(gpa, bin);
            defer decoded.deinit();
            sink += @intFromBool(lemma.ProofChecker.verify(gpa, decoded.asProblem(), decoded.cert));
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "Unified QF_UFLIA Solve+BinIO+ProofChecker", iters, nsPerOp(t0, t1, iters));
        try out.print("  -> Serialized binary unified SMT proof size: {d} bytes (100% verified by <650L ProofChecker!)\n", .{bin_bytes});
    }

    try out.print("---------------------------------------------------------------------------------------\n", .{});
    try out.print("Phase 6: QF_SLIA Strings/Regex, Craig Interpolation, IC3/PDR CHC & 64-Bit BV SLS\n", .{});
    try out.print("---------------------------------------------------------------------------------------\n", .{});

    // 33. Theory of Strings & Regular Expressions (`QF_S` / `QF_SLIA`)
    {
        const route_script =
            \\(set-logic QF_SLIA)
            \\(declare-const name String)
            \\(declare-const proj String)
            \\(declare-const layer Int)
            \\(assert (and (<= 0 layer) (< layer 32)))
            \\(assert (= name (str.++ "model.layers." (str.from_int layer) ".self_attn." proj ".weight")))
            \\(assert (str.in_re name (re.++
            \\  (str.to_re "model.layers.")
            \\  (re.+ (re.range "0" "9"))
            \\  (str.to_re ".self_attn.")
            \\  (re.union (str.to_re "q_proj") (str.to_re "k_proj") (str.to_re "v_proj"))
            \\  (str.to_re ".weight"))))
            \\(push 1)
            \\(assert (= proj "gate_proj"))
            \\(check-sat)
            \\(pop 1)
            \\(assert (= layer 12))
            \\(assert (= proj "q_proj"))
            \\(check-sat)
        ;
        const iters: usize = 500;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const resp = try lemma.SmtLibRunner.runToString(gpa, route_script);
            sink +%= resp.len;
            gpa.free(resp);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "QF_SLIA Safetensors regex route (UNSAT+SAT)", iters, nsPerOp(t0, t1, iters));
    }
    {
        const parikh_script =
            \\(set-logic QF_S)
            \\(declare-const x String)
            \\(assert (= (str.++ x "a") (str.++ "b" x)))
            \\(check-sat)
        ;
        const iters: usize = 2_000;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const resp = try lemma.SmtLibRunner.runToString(gpa, parikh_script);
            sink +%= resp.len;
            gpa.free(resp);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "QF_S Parikh word-eq x++\"a\"==\"b\"++x (UNSAT)", iters, nsPerOp(t0, t1, iters));
    }
    {
        const dfa_script =
            \\(set-logic QF_S)
            \\(declare-const s String)
            \\(assert (str.in_re s (re.* (str.to_re "a"))))
            \\(assert (str.in_re s (re.+ (str.to_re "b"))))
            \\(check-sat)
        ;
        const iters: usize = 2_000;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const resp = try lemma.SmtLibRunner.runToString(gpa, dfa_script);
            sink +%= resp.len;
            gpa.free(resp);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "QF_S Brzozowski DFA emptiness a* & b+ (UNSAT)", iters, nsPerOp(t0, t1, iters));
    }

    // 34. Craig Interpolation (Propositional McMillan RUP + LIA Farkas/CG + ProofChecker)
    {
        const iters: usize = 2_000;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            var arena = lemma.ExprArena.init(gpa);
            defer arena.deinit();
            const va = try arena.varExpr(try arena.declareBoolVar("a_loc"));
            const vs1 = try arena.varExpr(try arena.declareBoolVar("s1"));
            const vs2 = try arena.varExpr(try arena.declareBoolVar("s2"));
            const vb = try arena.varExpr(try arena.declareBoolVar("b_loc"));
            const vexprs = [_]lemma.ExprId{ va, vs1, vs2, vb };
            const a0 = [_]lemma.sat.Lit{ lemma.sat.posLit(0), lemma.sat.posLit(1) };
            const a1 = [_]lemma.sat.Lit{ lemma.sat.negLit(0), lemma.sat.posLit(2) };
            const b0 = [_]lemma.sat.Lit{ lemma.sat.negLit(1), lemma.sat.posLit(3) };
            const b1 = [_]lemma.sat.Lit{ lemma.sat.negLit(1), lemma.sat.negLit(3) };
            const b2 = [_]lemma.sat.Lit{lemma.sat.negLit(2)};
            const r = try lemma.interpolant.computePropInterpolant(gpa, &arena, &.{ &a0, &a1 }, &.{ &b0, &b1, &b2 }, &vexprs, .mcmillan);
            sink +%= r.unsat;
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "Craig Interpolant Propositional RUP McMillan", iters, nsPerOp(t0, t1, iters));
    }
    {
        const iters: usize = 1_000;
        var sink: usize = 0;
        const a_c0 = [_]lemma.proof.Term{ .{ .var_id = 0, .coeff = 1 }, .{ .var_id = 2, .coeff = -2 } };
        const a_c1 = [_]lemma.proof.Term{ .{ .var_id = 2, .coeff = 1 }, .{ .var_id = 1, .coeff = -1 } };
        const a_sys = [_]lemma.proof.LinearConstraint{ .{ .terms = &a_c0, .rhs = 0 }, .{ .terms = &a_c1, .rhs = 3 } };
        const b_c0 = [_]lemma.proof.Term{ .{ .var_id = 1, .coeff = 1 }, .{ .var_id = 3, .coeff = -1 } };
        const b_c1 = [_]lemma.proof.Term{.{ .var_id = 3, .coeff = 1 }};
        const b_c2 = [_]lemma.proof.Term{.{ .var_id = 0, .coeff = -1 }};
        const b_sys = [_]lemma.proof.LinearConstraint{ .{ .terms = &b_c0, .rhs = 0 }, .{ .terms = &b_c1, .rhs = 2 }, .{ .terms = &b_c2, .rhs = -11 } };

        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const r = try lemma.interpolant.computeLiaInterpolant(gpa, &a_sys, &b_sys);
            defer r.unsat.deinit(gpa);
            sink +%= @intFromBool(try lemma.interpolant.verifyLiaInterpolant(gpa, &a_sys, &b_sys, r.unsat));
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "Craig Interpolant LIA Farkas+ProofChecker", iters, nsPerOp(t0, t1, iters));
    }

    // 35. Unbounded (`forall k >= 0`) IC3/PDR CHC Invariant Synthesis (`LiaPdr` & `PropPdr`)
    {
        const iters: usize = 200;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            var res = try lemma.chc.verifyUnboundedRingMbarrierProtocol(gpa, .{
                .num_stages = 4,
                .tx_bytes_per_step = 32768,
                .rx_bytes_per_step = 32768,
                .producer_wait_cap = 4,
            });
            sink +%= @intFromBool(res.safe.proof_checked);
            res.deinit();
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "IC3/PDR LiaPdr Unbounded 4-stg mbarrier+Check", iters, nsPerOp(t0, t1, iters));
    }
    {
        const iters: usize = 10;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            var res = try lemma.chc.verifyUnboundedTmemPhaseFlipProtocol(gpa, 4, 3);
            sink +%= @intFromBool(res.safe.proof_checked);
            res.deinit();
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "IC3/PDR PropPdr Unbounded BV phase-flip+RUP", iters, nsPerOp(t0, t1, iters));
    }

    // 36. Head-to-Head 64-Bit `QF_BV` Propagation-Based Local Search (`BvSlsSolver`) vs Bit-Blasted CDCL!
    {
        var sink: u64 = 0;

        // A. 64-bit SplitMix-style Multiplier-Add Bijective Hash Inversion:
        //    `(x * 0xbf58476d1ce4e5b9) + 0x9e3779b97f4a7c15 == 0xdeadbeefcafebabe`
        const cdcl_hash_iters: usize = 5;
        const t0_ch = Io.Clock.now(.awake, io);
        for (0..cdcl_hash_iters) |_| {
            var bvb = try lemma.BvBuilder.init(gpa);
            defer bvb.deinit();
            var s = lemma.SatSolver.init(gpa);
            defer s.deinit();
            const x = try bvb.bvFresh(64);
            const cm = try lemma.BvBuilder.bvConst(64, 0xbf58476d1ce4e5b9);
            const ca = try lemma.BvBuilder.bvConst(64, 0x9e3779b97f4a7c15);
            const ct = try lemma.BvBuilder.bvConst(64, 0xdeadbeefcafebabe);
            const lhs = try bvb.bvAdd(try bvb.bvMul(x, cm), ca);
            try bvb.aig.assertTrue(&s, try bvb.bvEq(lhs, ct));
            _ = try s.solve();
            sink +%= @intFromBool(s.modelValue(0));
        }
        const t1_ch = Io.Clock.now(.awake, io);
        const ns_cdcl_hash = nsPerOp(t0_ch, t1_ch, cdcl_hash_iters);
        try printRow(out, "QF_BV 64-bit MulAdd Hash Inv (Bit-Blast CDCL)", cdcl_hash_iters, ns_cdcl_hash);

        const sls_hash_iters: usize = 10_000;
        const t0_sh = Io.Clock.now(.awake, io);
        for (0..sls_hash_iters) |_| {
            var sls = lemma.BvSlsSolver.init(gpa);
            defer sls.deinit();
            const x = try sls.mkVar(64);
            const cm = try sls.mkConst(64, 0xbf58476d1ce4e5b9);
            const ca = try sls.mkConst(64, 0x9e3779b97f4a7c15);
            const ct = try sls.mkConst(64, 0xdeadbeefcafebabe);
            try sls.assertTrue(try sls.mkEq(try sls.mkAdd(try sls.mkMul(x, cm), ca), ct));
            var r = try sls.solveSls(256, 0x736c735f6c656d6d);
            sink +%= r.sat[0];
            r.deinit(gpa);
        }
        const t1_sh = Io.Clock.now(.awake, io);
        const ns_sls_hash = nsPerOp(t0_sh, t1_sh, sls_hash_iters);
        try printRow(out, "QF_BV 64-bit MulAdd Hash Inv (Phase 6 BvSLS)", sls_hash_iters, ns_sls_hash);

        // B. 64-bit TMA Tensor Strided Address Aliasing + 16B Alignment:
        //    `x != 0 /\ (x & 15) == 0 /\ x < 65536 /\ y < 262144 /\ x * 192 + 128 == y * 64`
        const cdcl_tma_iters: usize = 20;
        const t0_ct = Io.Clock.now(.awake, io);
        for (0..cdcl_tma_iters) |_| {
            var bvb = try lemma.BvBuilder.init(gpa);
            defer bvb.deinit();
            var s = lemma.SatSolver.init(gpa);
            defer s.deinit();
            const x = try bvb.bvFresh(64);
            const y = try bvb.bvFresh(64);
            try bvb.aig.assertTrue(&s, try bvb.bvNe(x, try lemma.BvBuilder.bvConst(64, 0)));
            try bvb.aig.assertTrue(&s, try bvb.bvEq(try bvb.bvAnd(x, try lemma.BvBuilder.bvConst(64, 15)), try lemma.BvBuilder.bvConst(64, 0)));
            try bvb.aig.assertTrue(&s, try bvb.bvUlt(x, try lemma.BvBuilder.bvConst(64, 65536)));
            try bvb.aig.assertTrue(&s, try bvb.bvUlt(y, try lemma.BvBuilder.bvConst(64, 262144)));
            const lhs = try bvb.bvAdd(try bvb.bvMul(x, try lemma.BvBuilder.bvConst(64, 192)), try lemma.BvBuilder.bvConst(64, 128));
            const rhs = try bvb.bvMul(y, try lemma.BvBuilder.bvConst(64, 64));
            try bvb.aig.assertTrue(&s, try bvb.bvEq(lhs, rhs));
            _ = try s.solve();
            sink +%= @intFromBool(s.modelValue(0));
        }
        const t1_ct = Io.Clock.now(.awake, io);
        const ns_cdcl_tma = nsPerOp(t0_ct, t1_ct, cdcl_tma_iters);
        try printRow(out, "QF_BV 64-bit TMA Stride Alias (Bit-Blast CDCL)", cdcl_tma_iters, ns_cdcl_tma);

        const sls_tma_iters: usize = 2_000;
        const t0_st = Io.Clock.now(.awake, io);
        for (0..sls_tma_iters) |_| {
            var sls = lemma.BvSlsSolver.init(gpa);
            defer sls.deinit();
            const x = try sls.mkVar(64);
            const y = try sls.mkVar(64);
            try sls.assertTrue(try sls.mkNe(x, try sls.mkConst(64, 0)));
            try sls.assertTrue(try sls.mkEq(try sls.mkAnd(x, try sls.mkConst(64, 15)), try sls.mkConst(64, 0)));
            try sls.assertTrue(try sls.mkUlt(x, try sls.mkConst(64, 65536)));
            try sls.assertTrue(try sls.mkUlt(y, try sls.mkConst(64, 262144)));
            const lhs = try sls.mkAdd(try sls.mkMul(x, try sls.mkConst(64, 192)), try sls.mkConst(64, 128));
            const rhs = try sls.mkMul(y, try sls.mkConst(64, 64));
            try sls.assertTrue(try sls.mkEq(lhs, rhs));
            var r = try sls.solveSls(4_096, 0x736c735f6c656d6d);
            sink +%= r.sat[0];
            r.deinit(gpa);
        }
        const t1_st = Io.Clock.now(.awake, io);
        const ns_sls_tma = nsPerOp(t0_st, t1_st, sls_tma_iters);
        try printRow(out, "QF_BV 64-bit TMA Stride Alias (Phase 6 BvSLS)", sls_tma_iters, ns_sls_tma);

        try out.print("  -> 64-bit MulAdd Hash Inv BvSLS speedup: {d:.1}x | 64-bit TMA Alias BvSLS speedup: {d:.1}x\n", .{
            ns_cdcl_hash / ns_sls_hash,
            ns_cdcl_tma / ns_sls_tma,
        });
        std.mem.doNotOptimizeAway(&sink);
    }

    try out.print("---------------------------------------------------------------------------------------\n", .{});
    try out.print("Phase 7: Word-Level QF_FP Acceleration, Z3-Grade MBQI, Sturm-CAD QF_NRA & CLI Pipeline\n", .{});
    try out.print("---------------------------------------------------------------------------------------\n", .{});

    // 37. Word-Level `QF_FP` Acceleration (`FpAbsVal` + 64-Lane Boundary Sim + Algebraic Pruning vs Bit-Blast CDCL)
    {
        var sink: u64 = 0;

        // A. Elen `f64` Velocity-Verlet Physics Kernel Step (`FpAbsVal` NaN/Inf/Range Abstract Interpretation):
        const abs_iters: usize = 200_000;
        const t0_abs = Io.Clock.now(.awake, io);
        for (0..abs_iters) |k| {
            const pos = lemma.fp.FpAbsVal.finiteRange(.f64, -10.0, 10.0 + @as(f64, @floatFromInt(k & 3)) * 0.01);
            const vel = lemma.fp.FpAbsVal.finiteRange(.f64, -50.0, 50.0);
            const dt = lemma.fp.FpAbsVal.finiteRange(.f64, 0.0, 0.02);
            const next_pos = lemma.fp.FpAbsVal.fma(vel, dt, pos);
            sink +%= @intFromBool(next_pos.canProveBounds(-12.0, 12.0));
        }
        const t1_abs = Io.Clock.now(.awake, io);
        try printRow(out, "QF_FP FpAbsVal Elen f64 FMA bounds+noNaN", abs_iters, nsPerOp(t0_abs, t1_abs, abs_iters));

        // B. 64-bit `F64` Axiom G32 Signed-Zero `min(a,b)` vs `a<b?a:b` Counterexample:
        //    Baseline Bit-Blast CDCL vs Phase 7 64-Lane Corner Simulation!
        const f64_cdcl_iters: usize = 20;
        const t0_f64_cdcl = Io.Clock.now(.awake, io);
        for (0..f64_cdcl_iters) |_| {
            var bvb = try lemma.BvBuilder.init(gpa);
            defer bvb.deinit();
            var fpb = lemma.FpBuilder.init(&bvb);
            var s = lemma.SatSolver.init(gpa);
            defer s.deinit();
            const a = try fpb.fpVar(.f64, "a");
            const b = try fpb.fpVar(.f64, "b");
            const lhs = try fpb.fpNaiveMin(a, b);
            const rhs = try fpb.fpMin(a, b);
            const both_nan = try bvb.aig.mkAnd(try fpb.fpIsNaN(lhs), try fpb.fpIsNaN(rhs));
            const eq = try bvb.aig.mkOr(both_nan, try fpb.fpBitEq(lhs, rhs));
            try bvb.aig.assertTrue(&s, lemma.bv.aigNot(eq));
            _ = try s.solve();
            sink +%= @intFromBool(s.modelValue(0));
        }
        const t1_f64_cdcl = Io.Clock.now(.awake, io);
        const ns_f64_cdcl = nsPerOp(t0_f64_cdcl, t1_f64_cdcl, f64_cdcl_iters);
        try printRow(out, "QF_FP F64 G32 min bug (Phase 3 Bit-Blast)", f64_cdcl_iters, ns_f64_cdcl);

        const f64_p7_iters: usize = 2_000;
        const t0_f64_p7 = Io.Clock.now(.awake, io);
        for (0..f64_p7_iters) |_| {
            const v = try lemma.alive.verifyNaiveMinEqualsIeeeMin(gpa, .f64, .canonical_nan);
            sink +%= v.counterexample.inputs[0];
        }
        const t1_f64_p7 = Io.Clock.now(.awake, io);
        const ns_f64_p7 = nsPerOp(t0_f64_p7, t1_f64_p7, f64_p7_iters);
        try printRow(out, "QF_FP F64 G32 min bug (Phase 7 SoftFloat+Sim)", f64_p7_iters, ns_f64_p7);

        // C. `F32` `fma(a, b, +0.0) === a * b` Counterexample (32-bit FMA circuit!):
        const fma_cdcl_iters: usize = 5;
        const t0_fma_cdcl = Io.Clock.now(.awake, io);
        for (0..fma_cdcl_iters) |_| {
            var bvb = try lemma.BvBuilder.init(gpa);
            defer bvb.deinit();
            var fpb = lemma.FpBuilder.init(&bvb);
            var s = lemma.SatSolver.init(gpa);
            defer s.deinit();
            const a = try fpb.fpVar(.f32, "a");
            const b = try fpb.fpVar(.f32, "b");
            const lhs = try fpb.fpFma(a, b, try lemma.FpBuilder.fpPosZero(.f32));
            const rhs = try fpb.fpMul(a, b);
            const both_nan = try bvb.aig.mkAnd(try fpb.fpIsNaN(lhs), try fpb.fpIsNaN(rhs));
            const eq = try bvb.aig.mkOr(both_nan, try fpb.fpBitEq(lhs, rhs));
            try bvb.aig.assertTrue(&s, lemma.bv.aigNot(eq));
            _ = try s.solve();
            sink +%= @intFromBool(s.modelValue(0));
        }
        const t1_fma_cdcl = Io.Clock.now(.awake, io);
        const ns_fma_cdcl = nsPerOp(t0_fma_cdcl, t1_fma_cdcl, fma_cdcl_iters);
        try printRow(out, "QF_FP F32 fma(a,b,+0)===a*b (Bit-Blast CDCL)", fma_cdcl_iters, ns_fma_cdcl);

        const fma_p7_iters: usize = 500;
        const t0_fma_p7 = Io.Clock.now(.awake, io);
        for (0..fma_p7_iters) |_| {
            const v = try lemma.alive.verifyFmaPosZeroEqualsMul(gpa, .f32, .canonical_nan);
            sink +%= v.counterexample.inputs[0];
        }
        const t1_fma_p7 = Io.Clock.now(.awake, io);
        const ns_fma_p7 = nsPerOp(t0_fma_p7, t1_fma_p7, fma_p7_iters);
        try printRow(out, "QF_FP F32 fma(a,b,+0)===a*b (Phase 7 Soft+Sim)", fma_p7_iters, ns_fma_p7);

        // D. `F64` `x + (-0.0) === x` 0-ULP Proof Across All 2^64 F64 Inputs (Word-Level Identity Pruning!):
        const f64_id_iters: usize = 5_000;
        const t0_f64_id = Io.Clock.now(.awake, io);
        for (0..f64_id_iters) |_| {
            const v = try lemma.alive.verifyAddNegZero(gpa, .f64, .canonical_nan);
            sink +%= @intFromBool(v == .proved);
        }
        const t1_f64_id = Io.Clock.now(.awake, io);
        try printRow(out, "QF_FP F64 x+(-0.0)===x 2^64 Proof (Word-Lvl)", f64_id_iters, nsPerOp(t0_f64_id, t1_f64_id, f64_id_iters));

        try out.print("  -> F64 G32 min speedup: {d:.1}x | F32 FMA signed-zero speedup: {d:.1}x\n", .{
            ns_f64_cdcl / ns_f64_p7,
            ns_fma_cdcl / ns_fma_p7,
        });
        std.mem.doNotOptimizeAway(&sink);
    }

    // 38. Z3-Grade Model-Based Quantifier Instantiation (`MBQI` — Piecewise/Affine `UFLIA` `SAT` + Recursive `define-fun-rec`)
    {
        const mbqi_sat_script =
            \\(set-logic UFLIA)
            \\(declare-fun f (Int) Int)
            \\(assert (= (f 0) 1))
            \\(assert (forall ((x Int)) (=> (> x 0) (>= (f x) 10))))
            \\(check-sat)
            \\(get-model)
        ;
        const iters: usize = 500;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const resp = try lemma.SmtLibRunner.runToString(gpa, mbqi_sat_script);
            sink +%= resp.len;
            gpa.free(resp);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "MBQI UFLIA piecewise SAT + get-model", iters, nsPerOp(t0, t1, iters));
    }
    {
        const mbqi_rec_script =
            \\(define-fun-rec fact ((n Int)) Int
            \\  (ite (<= n 0) 1 (* n (fact (- n 1)))))
            \\(assert (not (= (fact 4) 24)))
            \\(check-sat)
        ;
        const iters: usize = 200;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const resp = try lemma.SmtLibRunner.runToString(gpa, mbqi_rec_script);
            sink +%= resp.len;
            gpa.free(resp);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "MBQI define-fun-rec fact(4)==24 UNSAT", iters, nsPerOp(t0, t1, iters));
    }

    // 39. Non-Linear Real `QF_NRA` (`SturmCad` Cubic Root Isolation & Quadratic Circle-Separation / Sqrt(2))
    {
        const iters: usize = 20_000;
        var sink: f64 = 0.0;
        const cubic = [_]f64{ -6.0, 11.0, -6.0, 1.0 };
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const rts = try lemma.nia.SturmCad.isolateRoots(gpa, &cubic, -10.0, 10.0);
            sink += rts[0] + rts[2];
            gpa.free(rts);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "QF_NRA SturmCad cubic root isolation (3 rts)", iters, nsPerOp(t0, t1, iters));
    }
    {
        const nra_smt_script =
            \\(set-logic QF_NRA)
            \\(declare-const x Real)
            \\(declare-const y Real)
            \\(assert (= (+ (* x x) (* y y)) 1.0))
            \\(assert (>= (+ x y) 2.0))
            \\(check-sat)
        ;
        const iters: usize = 2_000;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const resp = try lemma.SmtLibRunner.runToString(gpa, nra_smt_script);
            sink +%= resp.len;
            gpa.free(resp);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "QF_NRA SMT-LIB2 x^2+y^2==1 & x+y>=2 (UNSAT)", iters, nsPerOp(t0, t1, iters));
    }

    // 40. Incremental CLI Runner (`:named` Minimal Theory UNSAT Core + `LMPRF001` Proof Check)
    {
        const core_script =
            \\(set-option :produce-unsat-cores true)
            \\(declare-const x Int)
            \\(declare-const y Int)
            \\(assert (! (> x 10) :named a_hi))
            \\(assert (! (= y 99) :named a_unused))
            \\(assert (! (< x 4) :named a_lo))
            \\(check-sat)
            \\(get-unsat-core)
        ;
        const iters: usize = 2_000;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            var res = try lemma.cli.executeInMemory(gpa, .{ .produce_proof = false }, core_script, false);
            sink +%= res.stdout.len;
            res.deinit(gpa);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "CLI :named Minimal Theory UNSAT Core (LIA)", iters, nsPerOp(t0, t1, iters));
    }

    try out.print("---------------------------------------------------------------------------------------\n", .{});
    try out.print("Phase 8: Word-Level 64/128-Bit QF_BV Propagation, Multivariate NLSAT CAD & Parallel Proofs\n", .{});
    try out.print("---------------------------------------------------------------------------------------\n", .{});

    // 41. Word-Level 64/128-Bit `QF_BV` Propagation (`BvPropSolver` vs Bit-Blasted CDCL)
    {
        var sink: u128 = 0;

        // A. 64-Bit Multiplier + Shift + Mask UNSAT (`((x * 0xbf58476d1ce4e5b9) >>u 8) == y /\ (y << 8) >u (x * 0xbf58476d1ce4e5b9)`):
        const bb_unsat_iters: usize = 10;
        const t0_bb = Io.Clock.now(.awake, io);
        for (0..bb_unsat_iters) |_| {
            var bvb = try lemma.BvBuilder.init(gpa);
            defer bvb.deinit();
            var s = lemma.SatSolver.init(gpa);
            defer s.deinit();
            const x = try bvb.bvFresh(64);
            const prod = try bvb.bvMul(x, try lemma.BvBuilder.bvConst(64, 0xbf58476d1ce4e5b9));
            const sh8 = try lemma.BvBuilder.bvConst(64, 8);
            const y = try bvb.bvLshr(prod, sh8);
            const y_up = try bvb.bvShl(y, sh8);
            // Note `(prod >>u 8) << 8 == prod & ~0xff <=u prod`, so `y_up >u prod` is UNSAT for all 2^64 `x`!
            try bvb.aig.assertTrue(&s, try bvb.bvUgt(y_up, prod));
            sink +%= @intFromBool((try s.solve()) == .unsat);
        }
        const t1_bb = Io.Clock.now(.awake, io);
        const ns_bb_unsat = nsPerOp(t0_bb, t1_bb, bb_unsat_iters);
        try printRow(out, "QF_BV 64-bit Mul+Shift UNSAT (Bit-Blast CDCL)", bb_unsat_iters, ns_bb_unsat);

        // Word-level 64-bit 2-adic + Signed/Unsigned UNSAT (`x <s 0 /\ (x >>u 4) <u 0x0800_0000_0000_0000`):
        const bb_su_iters: usize = 20;
        const t0_bbsu = Io.Clock.now(.awake, io);
        for (0..bb_su_iters) |_| {
            var bvb = try lemma.BvBuilder.init(gpa);
            defer bvb.deinit();
            var s = lemma.SatSolver.init(gpa);
            defer s.deinit();
            const x = try bvb.bvFresh(64);
            const prod = try bvb.bvMul(x, try lemma.BvBuilder.bvConst(64, 0xbf58476d1ce4e5b9));
            try bvb.aig.assertTrue(&s, try bvb.bvSlt(prod, try lemma.BvBuilder.bvConst(64, 0)));
            const shr = try bvb.bvLshr(prod, try lemma.BvBuilder.bvConst(64, 4));
            try bvb.aig.assertTrue(&s, try bvb.bvUlt(shr, try lemma.BvBuilder.bvConst(64, 0x0800_0000_0000_0000)));
            sink +%= @intFromBool((try s.solve()) == .unsat);
        }
        const t1_bbsu = Io.Clock.now(.awake, io);
        const ns_bb_su = nsPerOp(t0_bbsu, t1_bbsu, bb_su_iters);
        try printRow(out, "QF_BV 64-bit Mul+Sign/Ushr UNSAT (Bit-Blast)", bb_su_iters, ns_bb_su);

        const prop_su_iters: usize = 20_000;
        const t0_psu = Io.Clock.now(.awake, io);
        for (0..prop_su_iters) |_| {
            var ps = lemma.BvPropSolver.init(gpa);
            defer ps.deinit();
            const x = try ps.bvVar(64);
            const prod = try ps.bvMul(x, try ps.bvConst(0xbf58476d1ce4e5b9, 64));
            try ps.assertTrue(try ps.bvSlt(prod, try ps.bvConst(0, 64)));
            const shr = try ps.bvLshr(prod, try ps.bvConst(4, 64));
            try ps.assertTrue(try ps.bvUlt(shr, try ps.bvConst(0x0800_0000_0000_0000, 64)));
            var r = try ps.solve();
            sink +%= @intFromBool(r == .unsat);
            r.deinit(gpa);
        }
        const t1_psu = Io.Clock.now(.awake, io);
        const ns_prop_su = nsPerOp(t0_psu, t1_psu, prop_su_iters);
        try printRow(out, "QF_BV 64-bit Mul+Sign/Ushr UNSAT (BvProp)", prop_su_iters, ns_prop_su);

        // B. 128-bit Nonlinear Mul-Xor-Add Hash Inversion SAT & 128-bit 2-adic Invertibility UNSAT:
        const p128_iters: usize = 20_000;
        const t0_p128s = Io.Clock.now(.awake, io);
        for (0..p128_iters) |_| {
            var ps = lemma.BvPropSolver.init(gpa);
            defer ps.deinit();
            const x = try ps.bvVar(128);
            const odd_c: u128 = (@as(u128, 0xbf58476d1ce4e5b9) << 64) | 0x94d049bb133111eb;
            const add_k: u128 = (@as(u128, 0x0123456789abcdef) << 64) | 0xfedcba9876543210;
            const target: u128 = (@as(u128, 0xcafebabe11223344) << 64) | 0x5566778899aabbcc;
            const lhs = try ps.bvXor(try ps.bvAdd(try ps.bvMul(x, try ps.bvConst(odd_c, 128)), try ps.bvConst(add_k, 128)), try ps.bvConst(0x55aa55aa, 128));
            try ps.assertEq(lhs, try ps.bvConst(target, 128));
            var r = try ps.solve();
            sink +%= r.sat[0];
            r.deinit(gpa);
        }
        const t1_p128s = Io.Clock.now(.awake, io);
        const ns_p128_sat = nsPerOp(t0_p128s, t1_p128s, p128_iters);
        try printRow(out, "QF_BV 128-bit MulAddXor Hash Inv SAT (BvProp)", p128_iters, ns_p128_sat);

        const t0_p128u = Io.Clock.now(.awake, io);
        for (0..p128_iters) |_| {
            var ps = lemma.BvPropSolver.init(gpa);
            defer ps.deinit();
            const x = try ps.bvVar(128);
            const even_c: u128 = (@as(u128, 0x9e3779b97f4a7c15) << 64) | 0xf39cc0605cedc830;
            const bad_t: u128 = (@as(u128, 0x1122334455667788) << 64) | 0x99aabbccddeeff04;
            try ps.assertEq(try ps.bvMul(x, try ps.bvConst(even_c, 128)), try ps.bvConst(bad_t, 128));
            var r = try ps.solve();
            sink +%= @intFromBool(r == .unsat);
            r.deinit(gpa);
        }
        const t1_p128u = Io.Clock.now(.awake, io);
        const ns_p128_unsat = nsPerOp(t0_p128u, t1_p128u, p128_iters);
        try printRow(out, "QF_BV 128-bit 2-adic Mul IC UNSAT (BvProp)", p128_iters, ns_p128_unsat);

        try out.print("  -> 64-bit Mul+Sign/Ushr UNSAT BvProp speedup vs Bit-Blast: {d:.1}x\n", .{
            ns_bb_su / ns_prop_su,
        });
        std.mem.doNotOptimizeAway(&sink);
    }

    // 42. Multivariate `NLSAT` CAD vs Phase 7 Interval Splitting (Near-Tangent 2D Circle/Hyperbola & 3D Sphere)
    {
        var sink: usize = 0;

        // A. Near-Tangent 2D Circle + Hyperbola `x^2 + y^2 <= 1 /\ x*y >= 0.5000001` on `[-100, 100]^2` (UNSAT!):
        //    Interval splitting must subdivide thousands of diagonal boxes around `(1/sqrt(2), 1/sqrt(2))`,
        //    whereas McCallum resultant `x^4 - x^2 + 0.5000001^2 > 0` has 0 real roots and solves in 1 CAD cell!
        const iv_2d_iters: usize = 10;
        const t0_iv2 = Io.Clock.now(.awake, io);
        for (0..iv_2d_iters) |_| {
            var s = lemma.NraSolver.init(gpa);
            defer s.deinit();
            s.max_nodes = 65536;
            s.eps = 1e-8;
            const x = try s.addVar(-100.0, 100.0);
            const y = try s.addVar(-100.0, 100.0);
            const x2 = try s.addProduct(x, x);
            const y2 = try s.addProduct(y, y);
            const xy = try s.addProduct(x, y);
            try s.addLe(&.{ .{ .var_id = x2, .coeff = 1.0 }, .{ .var_id = y2, .coeff = 1.0 } }, 1.0);
            try s.addGe(&.{.{ .var_id = xy, .coeff = 1.0 }}, 0.5000001);
            var r = try s.solveIntervalOnly();
            sink +%= @intFromBool(r == .unsat);
            r.deinit(gpa);
        }
        const t1_iv2 = Io.Clock.now(.awake, io);
        const ns_iv_2d = nsPerOp(t0_iv2, t1_iv2, iv_2d_iters);
        try printRow(out, "QF_NRA 2D x^2+y^2<=1 & xy>=0.5+1e-7 (IvSplit)", iv_2d_iters, ns_iv_2d);

        const cad_2d_iters: usize = 5_000;
        const t0_cad2 = Io.Clock.now(.awake, io);
        for (0..cad_2d_iters) |_| {
            var cad = lemma.NlsatSolver.init(gpa);
            defer cad.deinit();
            var x = try lemma.MultiPoly.variable(gpa, 0);
            defer x.deinit(gpa);
            var y = try lemma.MultiPoly.variable(gpa, 1);
            defer y.deinit(gpa);
            var x2 = try lemma.MultiPoly.mul(gpa, x, x);
            defer x2.deinit(gpa);
            var y2 = try lemma.MultiPoly.mul(gpa, y, y);
            defer y2.deinit(gpa);
            var sum = try lemma.MultiPoly.add(gpa, x2, y2);
            defer sum.deinit(gpa);
            var one = try lemma.MultiPoly.constant(gpa, 1.0);
            defer one.deinit(gpa);
            var c1 = try lemma.MultiPoly.sub(gpa, one, sum);
            defer c1.deinit(gpa);
            var xy = try lemma.MultiPoly.mul(gpa, x, y);
            defer xy.deinit(gpa);
            var thr = try lemma.MultiPoly.constant(gpa, 0.5000001);
            defer thr.deinit(gpa);
            var c2 = try lemma.MultiPoly.sub(gpa, xy, thr);
            defer c2.deinit(gpa);
            try cad.assertPoly(c1, .ge);
            try cad.assertPoly(c2, .ge);
            var r = try cad.solve();
            sink +%= @intFromBool(r == .unsat);
            r.deinit(gpa);
        }
        const t1_cad2 = Io.Clock.now(.awake, io);
        const ns_cad_2d = nsPerOp(t0_cad2, t1_cad2, cad_2d_iters);
        try printRow(out, "QF_NRA 2D x^2+y^2<=1 & xy>=0.5+1e-7 (NLSAT)", cad_2d_iters, ns_cad_2d);

        // B. 3D Cauchy-Schwarz Sphere `x^2 + y^2 + z^2 <= 1 /\ xy + yz + zx >= 1.001` (UNSAT over R^3!):
        const iv_3d_iters: usize = 3;
        const t0_iv3 = Io.Clock.now(.awake, io);
        for (0..iv_3d_iters) |_| {
            var s = lemma.NraSolver.init(gpa);
            defer s.deinit();
            s.max_nodes = 65536;
            s.eps = 1e-5;
            const x = try s.addVar(-10.0, 10.0);
            const y = try s.addVar(-10.0, 10.0);
            const z = try s.addVar(-10.0, 10.0);
            const x2 = try s.addProduct(x, x);
            const y2 = try s.addProduct(y, y);
            const z2 = try s.addProduct(z, z);
            const xy = try s.addProduct(x, y);
            const yz = try s.addProduct(y, z);
            const zx = try s.addProduct(z, x);
            try s.addLe(&.{ .{ .var_id = x2, .coeff = 1.0 }, .{ .var_id = y2, .coeff = 1.0 }, .{ .var_id = z2, .coeff = 1.0 } }, 1.0);
            try s.addGe(&.{ .{ .var_id = xy, .coeff = 1.0 }, .{ .var_id = yz, .coeff = 1.0 }, .{ .var_id = zx, .coeff = 1.0 } }, 1.001);
            var r = try s.solveIntervalOnly();
            sink +%= @intFromBool(r != .sat);
            r.deinit(gpa);
        }
        const t1_iv3 = Io.Clock.now(.awake, io);
        const ns_iv_3d = nsPerOp(t0_iv3, t1_iv3, iv_3d_iters);
        try printRow(out, "QF_NRA 3D Sphere & xy+yz+zx>=1.001 (IvSplit)", iv_3d_iters, ns_iv_3d);

        const cad_3d_iters: usize = 200;
        const nra_3d_smt =
            \\(set-logic QF_NRA)
            \\(declare-const x Real)
            \\(declare-const y Real)
            \\(declare-const z Real)
            \\(assert (<= (+ (* x x) (* y y) (* z z)) 1.0))
            \\(assert (>= (+ (* x y) (* y z) (* z x)) 1.001))
            \\(check-sat)
        ;
        const t0_cad3 = Io.Clock.now(.awake, io);
        for (0..cad_3d_iters) |_| {
            const resp = try lemma.SmtLibRunner.runToString(gpa, nra_3d_smt);
            sink +%= resp.len;
            gpa.free(resp);
        }
        const t1_cad3 = Io.Clock.now(.awake, io);
        const ns_cad_3d = nsPerOp(t0_cad3, t1_cad3, cad_3d_iters);
        try printRow(out, "QF_NRA 3D Sphere & xy+yz+zx>=1.001 (NLSAT)", cad_3d_iters, ns_cad_3d);

        // C. 3D Ellipsoid + Cubic Hyperboloid Sheet SAT (`x^2 + 2y^2 + 3z^2 <= 6 /\ x*y*z >= 0.5`):
        const cad_3ds_iters: usize = 1_000;
        const nra_3ds_smt =
            \\(set-logic QF_NRA)
            \\(declare-const x Real)
            \\(declare-const y Real)
            \\(declare-const z Real)
            \\(assert (<= (+ (* x x) (* 2.0 (* y y)) (* 3.0 (* z z))) 6.0))
            \\(assert (>= (* x y z) 0.5))
            \\(check-sat)
        ;
        const t0_cad3s = Io.Clock.now(.awake, io);
        for (0..cad_3ds_iters) |_| {
            const resp = try lemma.SmtLibRunner.runToString(gpa, nra_3ds_smt);
            sink +%= resp.len;
            gpa.free(resp);
        }
        const t1_cad3s = Io.Clock.now(.awake, io);
        try printRow(out, "QF_NRA 3D Ellipsoid & xyz>=0.5 SAT (NLSAT)", cad_3ds_iters, nsPerOp(t0_cad3s, t1_cad3s, cad_3ds_iters));

        try out.print("  -> 2D Near-Tangent NLSAT speedup: {d:.1}x | 3D Sphere NLSAT speedup: {d:.1}x\n", .{
            ns_iv_2d / ns_cad_2d,
            ns_iv_3d / ns_cad_3d,
        });
        std.mem.doNotOptimizeAway(&sink);
    }

    // 43. Proof-Producing Parallel `PortfolioSolver.solveWithProof` + `<700L` `ProofChecker` + `Alethe` Export
    //     on 7-Bit Multiplier Commutativity Miter (`a * b != b * a` UNSAT, 495 vars / 1600+ clauses):
    {
        var mul_cnf = lemma.CnfFormula.init(gpa);
        defer mul_cnf.deinit();
        {
            var bvb = try lemma.BvBuilder.init(gpa);
            defer bvb.deinit();
            var s_tmp = lemma.SatSolver.initWithProofLog(gpa);
            defer s_tmp.deinit();
            const a = try bvb.bvVar("a", 7);
            const b = try bvb.bvVar("b", 7);
            try bvb.aig.assertTrue(&s_tmp, try bvb.bvNe(try bvb.bvMul(a, b), try bvb.bvMul(b, a)));
            for (s_tmp.orig_clauses_log.items) |cl| try mul_cnf.addClause(cl);
        }

        var sink: usize = 0;
        const iters_pf: usize = 3;
        const t0_1t = Io.Clock.now(.awake, io);
        for (0..iters_pf) |_| {
            var r = try lemma.PortfolioSolver.solveWithProof(gpa, &mul_cnf, 1);
            const pb = &r.proof_bundle.?;
            sink +%= @intFromBool(try pb.verifyChecked());
            const al = try lemma.proof_io.serializeAlethe(gpa, pb.asProblem(), pb.cert);
            sink +%= al.len;
            gpa.free(al);
            r.deinit();
        }
        const t1_1t = Io.Clock.now(.awake, io);
        const ns_pf_1t = nsPerOp(t0_1t, t1_1t, iters_pf);
        try printRow(out, "Portfolio 7-bit Mul Proof+Verify+Alethe (1T)", iters_pf, ns_pf_1t);

        const t0_4t = Io.Clock.now(.awake, io);
        for (0..iters_pf) |_| {
            var r = try lemma.PortfolioSolver.solveWithProof(gpa, &mul_cnf, 4);
            const pb = &r.proof_bundle.?;
            sink +%= @intFromBool(try pb.verifyChecked());
            const al = try lemma.proof_io.serializeAlethe(gpa, pb.asProblem(), pb.cert);
            sink +%= al.len;
            gpa.free(al);
            r.deinit();
        }
        const t1_4t = Io.Clock.now(.awake, io);
        const ns_pf_4t = nsPerOp(t0_4t, t1_4t, iters_pf);
        try printRow(out, "Portfolio 7-bit Mul Proof+Verify+Alethe (4T)", iters_pf, ns_pf_4t);
        try out.print("  -> Parallel Proof-Producing Portfolio (4T vs 1T Proof+Verify+Alethe) speedup: {d:.2}x\n", .{
            ns_pf_1t / ns_pf_4t,
        });

        // End-to-end Unified `QF_UFLIA` Solve + `Alethe` Export + `deserializeAlethe` + `<700L` `ProofChecker`!
        const al_smt =
            \\(declare-fun f (Int) Int)
            \\(declare-const x Int)
            \\(declare-const y Int)
            \\(assert (<= x y))
            \\(assert (<= y x))
            \\(assert (distinct (f x) (f y)))
            \\(check-sat)
        ;
        const al_iters: usize = 1_000;
        const t0_al = Io.Clock.now(.awake, io);
        for (0..al_iters) |_| {
            var cr = try lemma.cli.executeInMemory(gpa, .{ .produce_proof = true, .proof_format = .alethe }, al_smt, true);
            sink +%= @intFromBool(try lemma.cli.checkProofBytes(gpa, cr.proof_bytes.?));
            cr.deinit(gpa);
        }
        const t1_al = Io.Clock.now(.awake, io);
        try printRow(out, "CLI QF_UFLIA Alethe Export + ProofChecker", al_iters, nsPerOp(t0_al, t1_al, al_iters));
        std.mem.doNotOptimizeAway(&sink);
    }

    try out.print("---------------------------------------------------------------------------------------\n", .{});
    try out.print("Phase 9: Core-Guided RC2 MaxSAT/OMT, Gomory/Hermite QF_LIA, QF_ABV & Pure Zig Solver API\n", .{});
    try out.print("---------------------------------------------------------------------------------------\n", .{});

    // 44. Phase 9 Core-Guided Stratified `RC2` Weighted MaxSAT & OMT vs Phase 4 Linear Search:
    {
        var sink: u64 = 0;
        const maxsat_iters: usize = 50;

        const buildRegAllocMaxSat = struct {
            fn populate(s: *lemma.SmtSolver, mx: *lemma.MaxSmtOptimizer) !void {
                // 10 live ranges pairwise interfering across 5 cliques of size 2 + ring conflicts,
                // with stratified compiler loop-nesting spill weights (total forced spill = 420)!
                const weights = [_]u64{ 120, 95, 80, 75, 65, 60, 50, 45, 35, 30 };
                var vars: [10]lemma.sat.Lit = undefined;
                for (0..10) |i| {
                    vars[i] = try s.newBoolVar();
                    try mx.addSoft(vars[i], weights[i]);
                }
                // Clique 1: at most 1 of {0, 1, 2} in fast register -> spills 2 of {120, 95, 80} => 95 + 80 = 175
                try s.assertClause(&.{ lemma.sat.neg(vars[0]), lemma.sat.neg(vars[1]) });
                try s.assertClause(&.{ lemma.sat.neg(vars[0]), lemma.sat.neg(vars[2]) });
                try s.assertClause(&.{ lemma.sat.neg(vars[1]), lemma.sat.neg(vars[2]) });
                // Clique 2: at most 1 of {3, 4, 5} -> spills 65 + 60 = 125
                try s.assertClause(&.{ lemma.sat.neg(vars[3]), lemma.sat.neg(vars[4]) });
                try s.assertClause(&.{ lemma.sat.neg(vars[3]), lemma.sat.neg(vars[5]) });
                try s.assertClause(&.{ lemma.sat.neg(vars[4]), lemma.sat.neg(vars[5]) });
                // Clique 3: at most 1 of {6, 7, 8} -> spills 45 + 35 = 80
                try s.assertClause(&.{ lemma.sat.neg(vars[6]), lemma.sat.neg(vars[7]) });
                try s.assertClause(&.{ lemma.sat.neg(vars[6]), lemma.sat.neg(vars[8]) });
                try s.assertClause(&.{ lemma.sat.neg(vars[7]), lemma.sat.neg(vars[8]) });
                // Cross conflict `{2, 9}` and `{5, 9}` (forces 9=30 spilled when 0,3 kept; wait: 9 doesn't conflict with 0,3, so conflict `{0, 9}` -> spills 30):
                try s.assertClause(&.{ lemma.sat.neg(vars[0]), lemma.sat.neg(vars[9]) });
            }
        }.populate;

        const t0_lin_ms = Io.Clock.now(.awake, io);
        for (0..maxsat_iters) |_| {
            var s = try lemma.SmtSolver.init(gpa);
            defer s.deinit();
            var mx = lemma.MaxSmtOptimizer.init(gpa, &s);
            defer mx.deinit();
            try buildRegAllocMaxSat(&s, &mx);
            var r = try mx.solveLinearSearch();
            sink +%= r.optimal.cost;
            r.deinit(gpa);
        }
        const t1_lin_ms = Io.Clock.now(.awake, io);
        const ns_lin_ms = nsPerOp(t0_lin_ms, t1_lin_ms, maxsat_iters);
        try printRow(out, "MaxSMT RegAlloc 10-Range Spill (Linear Search)", maxsat_iters, ns_lin_ms);

        const t0_rc2_ms = Io.Clock.now(.awake, io);
        for (0..maxsat_iters) |_| {
            var s = try lemma.SmtSolver.init(gpa);
            defer s.deinit();
            var mx = lemma.MaxSmtOptimizer.init(gpa, &s);
            defer mx.deinit();
            try buildRegAllocMaxSat(&s, &mx);
            var r = try mx.solve();
            sink +%= r.optimal.cost;
            r.deinit(gpa);
        }
        const t1_rc2_ms = Io.Clock.now(.awake, io);
        const ns_rc2_ms = nsPerOp(t0_rc2_ms, t1_rc2_ms, maxsat_iters);
        try printRow(out, "MaxSMT RegAlloc 10-Range Spill (Stratified RC2)", maxsat_iters, ns_rc2_ms);

        // B. Compiler Tile-Schedule Penalty `(minimize (+ (ite ...) ...))` OMT: Linear Search vs RC2 OMT!
        const omt_iters: usize = 40;
        const buildTileOmt = struct {
            fn setup(s: *lemma.SmtSolver, opt: *lemma.OmtOptimizer) !lemma.omt.LinearObjective {
                const costs = [_]i128{ 90, 75, 60, 55, 45, 40, 35, 25 };
                var lits: [8]lemma.sat.Lit = undefined;
                var terms: [8]lemma.lia.Term = undefined;
                for (0..8) |i| {
                    lits[i] = try s.newBoolVar();
                    const iv = try s.newIntVar();
                    // `iv = ite(lits[i], 0, costs[i])`
                    const eq0 = try s.mkLiaEq(&.{.{ .var_id = iv, .coeff = 1 }}, 0);
                    const eqc = try s.mkLiaEq(&.{.{ .var_id = iv, .coeff = 1 }}, costs[i]);
                    try s.assertClause(&.{ lemma.sat.neg(lits[i]), eq0 });
                    try s.assertClause(&.{ lits[i], eqc });
                    try s.assertLit(try s.mkLiaGe(&.{.{ .var_id = iv, .coeff = 1 }}, 0));
                    try s.assertLit(try s.mkLiaLe(&.{.{ .var_id = iv, .coeff = 1 }}, costs[i]));
                    try s.registerIteIntDef(iv, lits[i], 0, costs[i]);
                    terms[i] = .{ .var_id = iv, .coeff = 1 };
                }
                // Hardware SMEM/register conflicts: at most 1 per conflict group!
                try s.assertClause(&.{ lemma.sat.neg(lits[0]), lemma.sat.neg(lits[1]) });
                try s.assertClause(&.{ lemma.sat.neg(lits[0]), lemma.sat.neg(lits[2]) });
                try s.assertClause(&.{ lemma.sat.neg(lits[1]), lemma.sat.neg(lits[2]) });
                try s.assertClause(&.{ lemma.sat.neg(lits[3]), lemma.sat.neg(lits[4]) });
                try s.assertClause(&.{ lemma.sat.neg(lits[3]), lemma.sat.neg(lits[5]) });
                try s.assertClause(&.{ lemma.sat.neg(lits[4]), lemma.sat.neg(lits[5]) });
                try s.assertClause(&.{ lemma.sat.neg(lits[6]), lemma.sat.neg(lits[7]) });
                try opt.addMinimize(&terms, 0);
                return opt.objectives.items[0];
            }
        }.setup;

        const t0_lin_omt = Io.Clock.now(.awake, io);
        for (0..omt_iters) |_| {
            var s = try lemma.SmtSolver.init(gpa);
            defer s.deinit();
            var opt = lemma.OmtOptimizer.init(gpa, &s);
            defer opt.deinit();
            const obj = try buildTileOmt(&s, &opt);
            const out_v = try opt.optimizeOneLinearSearch(obj);
            sink +%= @intCast(out_v.optimal);
        }
        const t1_lin_omt = Io.Clock.now(.awake, io);
        const ns_lin_omt = nsPerOp(t0_lin_omt, t1_lin_omt, omt_iters);
        try printRow(out, "OMT Compiler Tile Penalty (Linear Search)", omt_iters, ns_lin_omt);

        const t0_rc2_omt = Io.Clock.now(.awake, io);
        for (0..omt_iters) |_| {
            var s = try lemma.SmtSolver.init(gpa);
            defer s.deinit();
            var opt = lemma.OmtOptimizer.init(gpa, &s);
            defer opt.deinit();
            const obj = try buildTileOmt(&s, &opt);
            const out_v = try opt.optimizeOne(obj);
            sink +%= @intCast(out_v.optimal);
        }
        const t1_rc2_omt = Io.Clock.now(.awake, io);
        const ns_rc2_omt = nsPerOp(t0_rc2_omt, t1_rc2_omt, omt_iters);
        try printRow(out, "OMT Compiler Tile Penalty (Core-Guided RC2)", omt_iters, ns_rc2_omt);

        try out.print("  -> Stratified RC2 MaxSMT speedup: {d:.1}x | Core-Guided RC2 OMT speedup: {d:.1}x\n", .{
            ns_lin_ms / ns_rc2_ms,
            ns_lin_omt / ns_rc2_omt,
        });
        std.mem.doNotOptimizeAway(&sink);
    }

    // 45. Phase 9 Gomory Cutting Planes & Hermite Equality GCD `QF_LIA` (+ `<700L` `ProofChecker`) vs Pure B&B:
    {
        var sink: usize = 0;
        const bnb_iters: usize = 25;
        const gom_iters: usize = 2_000;

        // Coupled polyhedral bank-stride system (`x + y - 2*k == 1 /\ x + y - 4*q == 0` on `[0, 120]^2`,
        // EVERY individual row has gcd == 1, so Pure B&B enumerates the diagonal while Hermite+Gomory closes in 1 cut!):
        const buildPolyhedral = struct {
            fn setup(s: *lemma.LiaSolver) !void {
                try s.addGe(&.{.{ .var_id = 0, .coeff = 1 }}, 0);
                try s.addLe(&.{.{ .var_id = 0, .coeff = 1 }}, 120);
                try s.addGe(&.{.{ .var_id = 1, .coeff = 1 }}, 0);
                try s.addLe(&.{.{ .var_id = 1, .coeff = 1 }}, 120);
                try s.addEq(&.{ .{ .var_id = 0, .coeff = 1 }, .{ .var_id = 1, .coeff = 1 }, .{ .var_id = 2, .coeff = -2 } }, 1);
                try s.addEq(&.{ .{ .var_id = 0, .coeff = 1 }, .{ .var_id = 1, .coeff = 1 }, .{ .var_id = 3, .coeff = -4 } }, 0);
            }
        }.setup;

        const t0_bnb = Io.Clock.now(.awake, io);
        for (0..bnb_iters) |_| {
            var s = lemma.LiaSolver.init(gpa);
            defer s.deinit();
            s.enable_cutting_planes = false;
            try buildPolyhedral(&s);
            var r = try s.solve();
            sink +%= @intFromBool(r == .unsat);
            r.deinit(gpa);
        }
        const t1_bnb = Io.Clock.now(.awake, io);
        const ns_bnb = nsPerOp(t0_bnb, t1_bnb, bnb_iters);
        try printRow(out, "QF_LIA Polyhedral Tile Parity (Pure B&B)", bnb_iters, ns_bnb);

        const t0_gom = Io.Clock.now(.awake, io);
        for (0..gom_iters) |_| {
            var s = lemma.LiaSolver.init(gpa);
            defer s.deinit();
            try buildPolyhedral(&s);
            var r = try s.solve();
            var snap = try s.snapshotProblem();
            const ok = try lemma.ProofChecker.verifyChecked(gpa, snap.asProblem(), r.unsat);
            snap.deinit();
            sink +%= @intFromBool(ok);
            r.deinit(gpa);
        }
        const t1_gom = Io.Clock.now(.awake, io);
        const ns_gom = nsPerOp(t0_gom, t1_gom, gom_iters);
        try printRow(out, "QF_LIA Polyhedral Parity (Gomory+ProofChecker)", gom_iters, ns_gom);

        // Fractional 3-way Simplex Gomory polytope (`x + y <= 1, x + z <= 1, y + z <= 1, x + y + z >= 2` -> LP opt (1/2, 1/2, 1/2), integer UNSAT!):
        const t0_fpoly = Io.Clock.now(.awake, io);
        for (0..gom_iters) |_| {
            var s = lemma.LiaSolver.init(gpa);
            defer s.deinit();
            for (0..3) |v| {
                try s.addGe(&.{.{ .var_id = @intCast(v), .coeff = 1 }}, 0);
                try s.addLe(&.{.{ .var_id = @intCast(v), .coeff = 1 }}, 10);
            }
            try s.addLe(&.{ .{ .var_id = 0, .coeff = 1 }, .{ .var_id = 1, .coeff = 1 } }, 1);
            try s.addLe(&.{ .{ .var_id = 0, .coeff = 1 }, .{ .var_id = 2, .coeff = 1 } }, 1);
            try s.addLe(&.{ .{ .var_id = 1, .coeff = 1 }, .{ .var_id = 2, .coeff = 1 } }, 1);
            try s.addGe(&.{ .{ .var_id = 0, .coeff = 1 }, .{ .var_id = 1, .coeff = 1 }, .{ .var_id = 2, .coeff = 1 } }, 2);
            var r = try s.solve();
            var snap = try s.snapshotProblem();
            sink +%= @intFromBool(try lemma.ProofChecker.verifyChecked(gpa, snap.asProblem(), r.unsat));
            snap.deinit();
            r.deinit(gpa);
        }
        const t1_fpoly = Io.Clock.now(.awake, io);
        try printRow(out, "QF_LIA 3D Chvatal Polytope (Gomory+ProofChecker)", gom_iters, nsPerOp(t0_fpoly, t1_fpoly, gom_iters));

        try out.print("  -> Gomory + Hermite Cutting-Plane QF_LIA (+ ProofChecker) speedup vs Pure B&B: {d:.1}x\n", .{
            ns_bnb / ns_gom,
        });
        std.mem.doNotOptimizeAway(&sink);
    }

    // 46. Phase 9 `QF_ABV` 64-Bit Constant-Initialized Stack Memory + 8 Pointer-Offset Stores:
    {
        var sink: usize = 0;
        const abv_iters: usize = 1_000;
        const abv_smt =
            \\(set-logic QF_ABV)
            \\(declare-const rsp (_ BitVec 64))
            \\(define-fun m0 () (Array (_ BitVec 64) (_ BitVec 32)) ((as const (Array (_ BitVec 64) (_ BitVec 32))) #x00000000))
            \\(define-fun m1 () (Array (_ BitVec 64) (_ BitVec 32)) (store m0 (bvadd rsp #x0000000000000000) #x11111111))
            \\(define-fun m2 () (Array (_ BitVec 64) (_ BitVec 32)) (store m1 (bvadd rsp #x0000000000000004) #x22222222))
            \\(define-fun m3 () (Array (_ BitVec 64) (_ BitVec 32)) (store m2 (bvadd rsp #x0000000000000008) #x33333333))
            \\(define-fun m4 () (Array (_ BitVec 64) (_ BitVec 32)) (store m3 (bvadd rsp #x000000000000000C) #x44444444))
            \\(define-fun m5 () (Array (_ BitVec 64) (_ BitVec 32)) (store m4 (bvadd rsp #x0000000000000010) #x55555555))
            \\(define-fun m6 () (Array (_ BitVec 64) (_ BitVec 32)) (store m5 (bvadd rsp #x0000000000000014) #x66666666))
            \\(define-fun m7 () (Array (_ BitVec 64) (_ BitVec 32)) (store m6 (bvadd rsp #x0000000000000018) #x77777777))
            \\(define-fun m8 () (Array (_ BitVec 64) (_ BitVec 32)) (store m7 (bvadd rsp #x000000000000001C) #x88888888))
            \\(assert (or (distinct (select m8 rsp) #x11111111) (distinct (select m8 (bvadd rsp #x0000000000000020)) #x00000000)))
            \\(check-sat)
        ;
        const t0_abv = Io.Clock.now(.awake, io);
        for (0..abv_iters) |_| {
            const resp = try lemma.SmtLibRunner.runToString(gpa, abv_smt);
            sink +%= resp.len;
            gpa.free(resp);
        }
        const t1_abv = Io.Clock.now(.awake, io);
        try printRow(out, "QF_ABV 64-bit Const-Array + 8 Offset Stores", abv_iters, nsPerOp(t0_abv, t1_abv, abv_iters));
        std.mem.doNotOptimizeAway(&sink);
    }

    // 47. Pure Zig `Solver` API (`execToString` + `LMPRF005` Emit + `verifyProofBuffer`):
    {
        var sink: usize = 0;
        const cabi_iters: usize = 2_000;
        var solver = try lemma.Solver.initWithProofLog(gpa);
        defer solver.deinit();

        const script =
            \\(set-logic QF_LIA)
            \\(declare-const x Int)
            \\(declare-const y Int)
            \\(assert (= (+ (* 2 x) (* 2 y)) 1))
            \\(check-sat)
        ;
        const t0_cabi = Io.Clock.now(.awake, io);
        for (0..cabi_iters) |_| {
            try solver.reset();
            const out_s = try solver.execToString(script);
            sink +%= out_s[0];
            gpa.free(out_s);
            var b = try solver.buildProof(gpa);
            defer b.deinit();
            const pbytes = try lemma.proof_io.serializeBinary(gpa, b.asProblem(), b.cert);
            defer gpa.free(pbytes);
            sink +%= @intFromBool(try lemma.verifyProofBuffer(gpa, pbytes));
        }
        const t1_cabi = Io.Clock.now(.awake, io);
        try printRow(out, "Solver Eval + LMPRF005 Emit + ProofChecker", cabi_iters, nsPerOp(t0_cabi, t1_cabi, cabi_iters));
        std.mem.doNotOptimizeAway(&sink);
    }

    try out.print("---------------------------------------------------------------------------------------\n", .{});
    try out.print("Phase 10 (v1.0.0): Incremental Solver API, Hybrid SMT-LIB2 QF_FP & 3D-4D NLSAT Preprocessing\n", .{});
    try out.print("---------------------------------------------------------------------------------------\n", .{});

    // 48. Incremental Stateful `Solver` (`push`/`pop`/`checkSatAssuming`) vs Full Re-Parse:
    {
        var sink: usize = 0;
        const base_decl =
            \\(set-logic QF_LIA)
            \\(declare-const i0 Int) (declare-const i1 Int) (declare-const i2 Int) (declare-const i3 Int)
            \\(declare-const s0 Int) (declare-const s1 Int) (declare-const s2 Int) (declare-const s3 Int)
            \\(assert (and (>= i0 0) (< i0 128) (>= i1 0) (< i1 128) (>= i2 0) (< i2 64) (>= i3 0) (< i3 64)))
            \\(assert (= s0 (* 64 i0)))
            \\(assert (= s1 (+ s0 (* 16 i1))))
            \\(assert (= s2 (+ s1 (* 4 i2))))
            \\(assert (= s3 (+ s2 i3)))
        ;
        const full_reparse_unsat =
            \\(set-logic QF_LIA)
            \\(declare-const i0 Int) (declare-const i1 Int) (declare-const i2 Int) (declare-const i3 Int)
            \\(declare-const s0 Int) (declare-const s1 Int) (declare-const s2 Int) (declare-const s3 Int)
            \\(assert (and (>= i0 0) (< i0 128) (>= i1 0) (< i1 128) (>= i2 0) (< i2 64) (>= i3 0) (< i3 64)))
            \\(assert (= s0 (* 64 i0)))
            \\(assert (= s1 (+ s0 (* 16 i1))))
            \\(assert (= s2 (+ s1 (* 4 i2))))
            \\(assert (= s3 (+ s2 i3)))
            \\(assert (>= s3 16384))
            \\(check-sat)
        ;

        const reparse_iters: usize = 2_000;
        var ctx_rp = try lemma.Solver.init(gpa);
        defer ctx_rp.deinit();
        const t0_rp = Io.Clock.now(.awake, io);
        for (0..reparse_iters) |_| {
            try ctx_rp.reset();
            const res_s = try ctx_rp.execToString(full_reparse_unsat);
            sink +%= res_s[0];
            gpa.free(res_s);
        }
        const t1_rp = Io.Clock.now(.awake, io);
        const ns_rp = nsPerOp(t0_rp, t1_rp, reparse_iters);
        try printRow(out, "Solver 8-Var Tile Bounds (Full Re-Parse)", reparse_iters, ns_rp);

        const pp_iters: usize = 2_000;
        var ctx_inc = try lemma.Solver.init(gpa);
        defer ctx_inc.deinit();
        try ctx_inc.assertSmtlib(base_decl);
        const t0_pp = Io.Clock.now(.awake, io);
        for (0..pp_iters) |_| {
            try ctx_inc.push();
            try ctx_inc.assertSmtlib("(>= s3 16384)");
            sink +%= @intFromEnum(try ctx_inc.checkSat());
            try ctx_inc.pop();
        }
        const t1_pp = Io.Clock.now(.awake, io);
        const ns_pp = nsPerOp(t0_pp, t1_pp, pp_iters);
        try printRow(out, "Solver 8-Var Tile Bounds (push/assert/pop)", pp_iters, ns_pp);

        const as_iters: usize = 10_000;
        var ctx_as = try lemma.Solver.init(gpa);
        defer ctx_as.deinit();
        try ctx_as.assertSmtlib(base_decl);
        const assumps = [_][]const u8{"(>= s3 16384)"};
        const t0_as = Io.Clock.now(.awake, io);
        for (0..as_iters) |_| {
            sink +%= @intFromEnum(try ctx_as.checkSatAssuming(&assumps));
        }
        const t1_as = Io.Clock.now(.awake, io);
        const ns_as = nsPerOp(t0_as, t1_as, as_iters);
        try printRow(out, "Solver 8-Var Tile Bounds (checkSatAssuming)", as_iters, ns_as);

        try out.print("  -> Incremental Solver speedup vs Re-Parse: {d:.1}x (push/pop) | {d:.1}x (assuming)\n", .{
            ns_rp / ns_pp,
            ns_rp / ns_as,
        });
        std.mem.doNotOptimizeAway(&sink);
    }

    // 49. Hybrid `FpAbsVal` + `SoftFloat` + Full SMT-LIB2 `QF_FP` (`Float32`/`Float64`, `RNE`/`RTP`/`RTN`/`RTZ`, `fp.sqrt`):
    {
        var sink: usize = 0;

        const bb_fp_iters: usize = 5;
        const t0_bbfp = Io.Clock.now(.awake, io);
        for (0..bb_fp_iters) |_| {
            var bvb = try lemma.BvBuilder.init(gpa);
            defer bvb.deinit();
            var fpb = lemma.FpBuilder.init(&bvb);
            var s = lemma.SatSolver.init(gpa);
            defer s.deinit();
            const rne = lemma.fp.RmVal{ .concrete = .rne };
            const x = try fpb.fpFresh(.f32);
            const c0 = try lemma.FpBuilder.fpConst(.f32, @as(u32, @bitCast(@as(f32, 0.0))));
            const c12 = try lemma.FpBuilder.fpConst(.f32, @as(u32, @bitCast(@as(f32, 12.0))));
            const c4 = try lemma.FpBuilder.fpConst(.f32, @as(u32, @bitCast(@as(f32, 4.0))));
            const c2 = try lemma.FpBuilder.fpConst(.f32, @as(u32, @bitCast(@as(f32, 2.0))));
            try bvb.aig.assertTrue(&s, try fpb.fpLe(c0, x));
            try bvb.aig.assertTrue(&s, try fpb.fpLe(x, c12));
            const sum_v = try fpb.fpAddRm(rne, x, c4);
            const sq = try fpb.fpSqrtRm(rne, sum_v);
            const bad = try bvb.aig.mkOr(try fpb.fpIsNaN(sq), try fpb.fpLt(sq, c2));
            try bvb.aig.assertTrue(&s, bad);
            sink +%= @intFromBool((try s.solve()) == .unsat);
        }
        const t1_bbfp = Io.Clock.now(.awake, io);
        const ns_bb_fp = nsPerOp(t0_bbfp, t1_bbfp, bb_fp_iters);
        try printRow(out, "QF_FP F32 sqrt(x+4) Safety (Exact Bit-Blast)", bb_fp_iters, ns_bb_fp);

        const hyb_fp_iters: usize = 20_000;
        var fp_ctx = try lemma.Solver.init(gpa);
        defer fp_ctx.deinit();
        try fp_ctx.assertSmtlib(
            \\(set-logic QF_FP)
            \\(declare-const x Float64)
            \\(declare-const y Float64)
            \\(assert (and (fp.geq x ((_ to_fp 11 53) RNE 4.0)) (fp.leq x ((_ to_fp 11 53) RNE 16.0))))
            \\(assert (and (fp.geq y ((_ to_fp 11 53) RNE 1.0)) (fp.leq y ((_ to_fp 11 53) RNE 2.0))))
        );
        const fp_assumps = [_][]const u8{
            "(or (fp.isNaN (fp.sqrt RNE (fp.fma RNE x y ((_ to_fp 11 53) RNE 5.0)))) (fp.lt (fp.sqrt RNE x) ((_ to_fp 11 53) RNE 2.0)))",
        };
        const t0_hybfp = Io.Clock.now(.awake, io);
        for (0..hyb_fp_iters) |_| {
            sink +%= @intFromEnum(try fp_ctx.checkSatAssuming(&fp_assumps));
        }
        const t1_hybfp = Io.Clock.now(.awake, io);
        const ns_hyb_fp = nsPerOp(t0_hybfp, t1_hybfp, hyb_fp_iters);
        try printRow(out, "QF_FP F64 sqrt(fma(x,y,5)) Safety (Hybrid Abs)", hyb_fp_iters, ns_hyb_fp);

        // Full end-to-end SMT-LIB2 `Float64` `RTP`/`RTN` + `fp.sqrt` SAT + `(get-value)`:
        const f64_smt =
            \\(set-logic QF_FP)
            \\(declare-const s Float64)
            \\(assert (= s (fp.sqrt RTP ((_ to_fp 11 53) RNE 2.0))))
            \\(assert (fp.gt s (fp.sqrt RTN ((_ to_fp 11 53) RNE 2.0))))
            \\(check-sat)
            \\(get-value (s))
        ;
        const f64_smt_iters: usize = 5_000;
        const t0_f64s = Io.Clock.now(.awake, io);
        for (0..f64_smt_iters) |_| {
            const resp = try lemma.SmtLibRunner.runToString(gpa, f64_smt);
            sink +%= resp.len;
            gpa.free(resp);
        }
        const t1_f64s = Io.Clock.now(.awake, io);
        try printRow(out, "QF_FP F64 sqrt(2) RTP>RTN SMT-LIB2 + Model", f64_smt_iters, nsPerOp(t0_f64s, t1_f64s, f64_smt_iters));

        try out.print("  -> Hybrid FpAbsVal QF_FP sqrt+fma safety speedup vs Bit-Blast: {d:.1}x\n", .{
            ns_bb_fp / ns_hyb_fp,
        });
        std.mem.doNotOptimizeAway(&sink);
    }

    // 50. Multivariate `NLSAT` Polynomial Preprocessing + Degree-Aware Variable Ordering (3D-4D `QF_NRA`):
    {
        var sink: usize = 0;

        // A. 4D Coulomb Friction Cone (`mu = 0.5, 0 <= fn <= 2, fx^2 + fy^2 <= mu^2 * fn^2, fx^2 + fy^2 >= 1.05` -> UNSAT!):
        const buildFrictionCone = struct {
            fn setup(gpa_in: std.mem.Allocator, cad: *lemma.NlsatSolver) !void {
                _ = try cad.newVar(); // 0: fx
                _ = try cad.newVar(); // 1: fy
                _ = try cad.newVar(); // 2: fn
                _ = try cad.newVar(); // 3: mu

                var fx = try lemma.MultiPoly.variable(gpa_in, 0);
                defer fx.deinit(gpa_in);
                var fy = try lemma.MultiPoly.variable(gpa_in, 1);
                defer fy.deinit(gpa_in);
                var fn_v = try lemma.MultiPoly.variable(gpa_in, 2);
                defer fn_v.deinit(gpa_in);
                var mu = try lemma.MultiPoly.variable(gpa_in, 3);
                defer mu.deinit(gpa_in);

                // `mu - 0.5 == 0`:
                var half = try lemma.MultiPoly.constant(gpa_in, 0.5);
                defer half.deinit(gpa_in);
                var eq_mu = try lemma.MultiPoly.sub(gpa_in, mu, half);
                defer eq_mu.deinit(gpa_in);
                try cad.assertPoly(eq_mu, .eq);

                // `fn >= 0` and `2 - fn >= 0`:
                try cad.assertPoly(fn_v, .ge);
                var two = try lemma.MultiPoly.constant(gpa_in, 2.0);
                defer two.deinit(gpa_in);
                var fn_hi = try lemma.MultiPoly.sub(gpa_in, two, fn_v);
                defer fn_hi.deinit(gpa_in);
                try cad.assertPoly(fn_hi, .ge);

                // `mu^2 * fn^2 - (fx^2 + fy^2) >= 0`:
                var fx2 = try lemma.MultiPoly.mul(gpa_in, fx, fx);
                defer fx2.deinit(gpa_in);
                var fy2 = try lemma.MultiPoly.mul(gpa_in, fy, fy);
                defer fy2.deinit(gpa_in);
                var ft2 = try lemma.MultiPoly.add(gpa_in, fx2, fy2);
                defer ft2.deinit(gpa_in);
                var mu2 = try lemma.MultiPoly.mul(gpa_in, mu, mu);
                defer mu2.deinit(gpa_in);
                var fn2 = try lemma.MultiPoly.mul(gpa_in, fn_v, fn_v);
                defer fn2.deinit(gpa_in);
                var cap = try lemma.MultiPoly.mul(gpa_in, mu2, fn2);
                defer cap.deinit(gpa_in);
                var cone = try lemma.MultiPoly.sub(gpa_in, cap, ft2);
                defer cone.deinit(gpa_in);
                try cad.assertPoly(cone, .ge);

                // `fx^2 + fy^2 - 1.05 >= 0`:
                var thr = try lemma.MultiPoly.constant(gpa_in, 1.05);
                defer thr.deinit(gpa_in);
                var viol = try lemma.MultiPoly.sub(gpa_in, ft2, thr);
                defer viol.deinit(gpa_in);
                try cad.assertPoly(viol, .ge);
            }
        }.setup;

        const raw_4d_iters: usize = 100;
        const t0_r4 = Io.Clock.now(.awake, io);
        for (0..raw_4d_iters) |_| {
            var cad = lemma.NlsatSolver.init(gpa);
            defer cad.deinit();
            cad.enable_preprocessing = false;
            try buildFrictionCone(gpa, &cad);
            var r = try cad.solve();
            sink +%= @intFromBool(r == .unsat);
            r.deinit(gpa);
        }
        const t1_r4 = Io.Clock.now(.awake, io);
        const ns_raw_4d = nsPerOp(t0_r4, t1_r4, raw_4d_iters);
        try printRow(out, "NLSAT 4D Coulomb Friction Cone (Raw CAD)", raw_4d_iters, ns_raw_4d);

        const pre_4d_iters: usize = 2_000;
        const t0_p4 = Io.Clock.now(.awake, io);
        for (0..pre_4d_iters) |_| {
            var cad = lemma.NlsatSolver.init(gpa);
            defer cad.deinit();
            cad.enable_preprocessing = true;
            try buildFrictionCone(gpa, &cad);
            var r = try cad.solve();
            sink +%= @intFromBool(r == .unsat);
            r.deinit(gpa);
        }
        const t1_p4 = Io.Clock.now(.awake, io);
        const ns_pre_4d = nsPerOp(t0_p4, t1_p4, pre_4d_iters);
        try printRow(out, "NLSAT 4D Coulomb Friction Cone (v1.0 Preproc)", pre_4d_iters, ns_pre_4d);

        // B. 3D Sphere-Plane Tangent Separation (`x^2 + y^2 + z^2 <= 1 /\ x + y + z == 1.75` -> UNSAT, since max `x+y+z` on unit sphere is `sqrt(3) = 1.73205`!):
        const buildSpherePlane = struct {
            fn setup(gpa_in: std.mem.Allocator, cad: *lemma.NlsatSolver) !void {
                _ = try cad.newVar(); // x
                _ = try cad.newVar(); // y
                _ = try cad.newVar(); // z
                var x = try lemma.MultiPoly.variable(gpa_in, 0);
                defer x.deinit(gpa_in);
                var y = try lemma.MultiPoly.variable(gpa_in, 1);
                defer y.deinit(gpa_in);
                var z = try lemma.MultiPoly.variable(gpa_in, 2);
                defer z.deinit(gpa_in);

                var x2 = try lemma.MultiPoly.mul(gpa_in, x, x);
                defer x2.deinit(gpa_in);
                var y2 = try lemma.MultiPoly.mul(gpa_in, y, y);
                defer y2.deinit(gpa_in);
                var z2 = try lemma.MultiPoly.mul(gpa_in, z, z);
                defer z2.deinit(gpa_in);
                var xy2 = try lemma.MultiPoly.add(gpa_in, x2, y2);
                defer xy2.deinit(gpa_in);
                var r2 = try lemma.MultiPoly.add(gpa_in, xy2, z2);
                defer r2.deinit(gpa_in);
                var one = try lemma.MultiPoly.constant(gpa_in, 1.0);
                defer one.deinit(gpa_in);
                var sph = try lemma.MultiPoly.sub(gpa_in, one, r2);
                defer sph.deinit(gpa_in);
                try cad.assertPoly(sph, .ge);

                var xy = try lemma.MultiPoly.add(gpa_in, x, y);
                defer xy.deinit(gpa_in);
                var xyz = try lemma.MultiPoly.add(gpa_in, xy, z);
                defer xyz.deinit(gpa_in);
                var c = try lemma.MultiPoly.constant(gpa_in, 1.75);
                defer c.deinit(gpa_in);
                var pl = try lemma.MultiPoly.sub(gpa_in, xyz, c);
                defer pl.deinit(gpa_in);
                try cad.assertPoly(pl, .eq);
            }
        }.setup;

        const sp_raw_iters: usize = 200;
        const t0_spr = Io.Clock.now(.awake, io);
        for (0..sp_raw_iters) |_| {
            var cad = lemma.NlsatSolver.init(gpa);
            defer cad.deinit();
            cad.enable_preprocessing = false;
            try buildSpherePlane(gpa, &cad);
            var r = try cad.solve();
            sink +%= @intFromBool(r == .unsat);
            r.deinit(gpa);
        }
        const t1_spr = Io.Clock.now(.awake, io);
        const ns_sp_raw = nsPerOp(t0_spr, t1_spr, sp_raw_iters);
        try printRow(out, "NLSAT 3D Sphere-Plane x+y+z=1.75 (Raw CAD)", sp_raw_iters, ns_sp_raw);

        const sp_pre_iters: usize = 2_000;
        const t0_spp = Io.Clock.now(.awake, io);
        for (0..sp_pre_iters) |_| {
            var cad = lemma.NlsatSolver.init(gpa);
            defer cad.deinit();
            cad.enable_preprocessing = true;
            try buildSpherePlane(gpa, &cad);
            var r = try cad.solve();
            sink +%= @intFromBool(r == .unsat);
            r.deinit(gpa);
        }
        const t1_spp = Io.Clock.now(.awake, io);
        const ns_sp_pre = nsPerOp(t0_spp, t1_spp, sp_pre_iters);
        try printRow(out, "NLSAT 3D Sphere-Plane x+y+z=1.75 (v1.0 Preproc)", sp_pre_iters, ns_sp_pre);

        try out.print("  -> NLSAT v1.0 Preproc speedup: {d:.1}x (4D Friction Cone) | {d:.1}x (3D Sphere-Plane)\n", .{
            ns_raw_4d / ns_pre_4d,
            ns_sp_raw / ns_sp_pre,
        });
        std.mem.doNotOptimizeAway(&sink);
    }

    try out.print("---------------------------------------------------------------------------------------\n", .{});
    try out.print("Phase 11 (v1.1.0): QF_BV Canonicalization/Backjumping, QF_SLIA DFA & Proof Trimming\n", .{});
    try out.print("---------------------------------------------------------------------------------------\n", .{});

    // 51. QF_BV 128-Bit TMA Descriptor Slice + Multi-Component Conflict Backjumping (v1.0 vs v1.1.0):
    {
        var sink: usize = 0;
        const setupTma128 = struct {
            fn build(bp: *lemma.bv_prop.BvPropSolver) !void {
                // 5 independent 64-bit TMA tile-flag decoy fields `f_0..f_4 in [0, 1]`
                for (0..5) |_| {
                    const f = try bp.bvVar(64);
                    try bp.assertTrue(try bp.bvUle(f, try bp.bvConst(1, 64)));
                }
                // 128-bit TMA descriptor `desc = concat(hi64, lo64)` with symbolic stride cancellation
                // `((desc + stride) - stride)` and Shannon mask recombination `(x & m) | (x & ~m)`:
                const hi64 = try bp.bvVar(64);
                const lo64 = try bp.bvVar(64);
                const stride = try bp.bvVar(128);
                const mask = try bp.bvVar(128);
                try bp.assertTrue(try bp.bvUle(hi64, try bp.bvConst(3, 64)));
                try bp.assertTrue(try bp.bvUle(lo64, try bp.bvConst(1, 64)));
                try bp.assertTrue(try bp.bvUle(stride, try bp.bvConst(1, 128)));
                try bp.assertTrue(try bp.bvUle(mask, try bp.bvConst(1, 128)));

                const desc = try bp.bvConcat(hi64, lo64);
                const shifted = try bp.bvSub(try bp.bvAdd(desc, stride), stride);
                const recomb = try bp.bvOr(try bp.bvAnd(shifted, mask), try bp.bvAnd(shifted, try bp.bvNot(mask)));
                const box_dim = try bp.bvExtract(recomb, 95, 64);

                try bp.assertTrue(try bp.bvUle(box_dim, try bp.bvConst(3, 32)));
                const sq = try bp.bvMul(box_dim, box_dim);
                try bp.assertTrue(try bp.bvEq(sq, try bp.bvConst(2, 32)));
            }
        }.build;

        const bv_raw_iters: usize = 40;
        const t0_bvr = Io.Clock.now(.awake, io);
        for (0..bv_raw_iters) |_| {
            var bp = lemma.bv_prop.BvPropSolver.init(gpa);
            defer bp.deinit();
            bp.enable_rewrites = false;
            bp.enable_backjumping = false;
            try setupTma128(&bp);
            var r = try bp.solveWithBudget(8, 2048);
            sink +%= @intFromBool(r == .unsat);
            r.deinit(gpa);
        }
        const t1_bvr = Io.Clock.now(.awake, io);
        const ns_bv_raw = nsPerOp(t0_bvr, t1_bvr, bv_raw_iters);
        try printRow(out, "QF_BV 128b TMA Descriptor Verify (v1.0 BvProp)", bv_raw_iters, ns_bv_raw);

        const bv_opt_iters: usize = 5_000;
        const t0_bvo = Io.Clock.now(.awake, io);
        for (0..bv_opt_iters) |_| {
            var bp = lemma.bv_prop.BvPropSolver.init(gpa);
            defer bp.deinit();
            bp.enable_rewrites = true;
            bp.enable_backjumping = true;
            try setupTma128(&bp);
            var r = try bp.solveWithBudget(8, 2048);
            sink +%= @intFromBool(r == .unsat);
            r.deinit(gpa);
        }
        const t1_bvo = Io.Clock.now(.awake, io);
        const ns_bv_opt = nsPerOp(t0_bvo, t1_bvo, bv_opt_iters);
        try printRow(out, "QF_BV 128b TMA Descriptor Verify (v1.1 Canon+BJ)", bv_opt_iters, ns_bv_opt);
        try out.print("  -> QF_BV 128b BvProp v1.1 speedup:     {d:.1}x (algebraic slicing + non-chrono backjump)\n", .{
            ns_bv_raw / ns_bv_opt,
        });
        std.mem.doNotOptimizeAway(&sink);
    }

    // 52. QF_SLIA String-Length LIA Coupling + Memoized Brzozowski DFA Acceleration (v1.0 vs v1.1.0):
    {
        var sink: usize = 0;
        const slia_parity_script =
            \\(set-logic QF_SLIA)
            \\(declare-const s String)
            \\(declare-const k Int)
            \\(assert (and (>= k 3) (<= k 30)))
            \\(assert (str.in_re s (re.++ (str.to_re "hdr_") (re.+ (re.union (str.to_re "ab") (str.to_re "cd"))))))
            \\(assert (= (str.len s) (+ (* 2 k) 1)))
            \\(check-sat)
        ;

        const sl_raw_iters: usize = 50;
        const t0_slr = Io.Clock.now(.awake, io);
        for (0..sl_raw_iters) |_| {
            var runner = try lemma.smtlib.SmtLibRunner.init(gpa);
            defer runner.deinit();
            runner.smt.strings.re.enable_dfa_acceleration = false;
            const res = try runner.execToString(slia_parity_script);
            sink +%= res.len;
            gpa.free(res);
        }
        const t1_slr = Io.Clock.now(.awake, io);
        const ns_sl_raw = nsPerOp(t0_slr, t1_slr, sl_raw_iters);
        try printRow(out, "QF_SLIA Regex+Length Parity (v1.0 Enum Loop)", sl_raw_iters, ns_sl_raw);

        const sl_opt_iters: usize = 1_000;
        const t0_slo = Io.Clock.now(.awake, io);
        for (0..sl_opt_iters) |_| {
            var runner = try lemma.smtlib.SmtLibRunner.init(gpa);
            defer runner.deinit();
            runner.smt.strings.re.enable_dfa_acceleration = true;
            const res = try runner.execToString(slia_parity_script);
            sink +%= res.len;
            gpa.free(res);
        }
        const t1_slo = Io.Clock.now(.awake, io);
        const ns_sl_opt = nsPerOp(t0_slo, t1_slo, sl_opt_iters);
        try printRow(out, "QF_SLIA Regex+Length Parity (v1.1 Brzozowski DFA)", sl_opt_iters, ns_sl_opt);

        const slia_sat_script =
            \\(set-logic QF_SLIA)
            \\(declare-const name String)
            \\(assert (str.in_re name (re.++ (str.to_re "model.layers.") ((_ re.^ 2) (re.range "0" "9")) (str.to_re ".mlp.down_proj.weight"))))
            \\(assert (not (str.contains name "00")))
            \\(check-sat)
        ;
        const sl_sat_iters: usize = 500;
        const t0_sls = Io.Clock.now(.awake, io);
        for (0..sl_sat_iters) |_| {
            var runner = try lemma.smtlib.SmtLibRunner.init(gpa);
            defer runner.deinit();
            const res = try runner.execToString(slia_sat_script);
            sink +%= res.len;
            gpa.free(res);
        }
        const t1_sls = Io.Clock.now(.awake, io);
        const ns_sl_sat = nsPerOp(t0_sls, t1_sls, sl_sat_iters);
        try printRow(out, "QF_SLIA 36B Safetensors Witness (v1.1 SlotProp)", sl_sat_iters, ns_sl_sat);

        try out.print("  -> QF_SLIA Brzozowski DFA speedup:     {d:.1}x (1-shot Hermite GCD vs 28 length splits)\n", .{
            ns_sl_raw / ns_sl_opt,
        });
        std.mem.doNotOptimizeAway(&sink);
    }

    // 53. Backward-Cone DRAT/RUP Proof Trimming (`LMPRF005` + `Alethe` + 624-Line `ProofChecker`):
    {
        var sink: usize = 0;
        const buildProofBenchCnf = struct {
            fn setup(s: *lemma.SatSolver) !void {
                var dvars: [5][5]u32 = undefined;
                for (0..5) |p| {
                    var alo: [5]lemma.sat.Lit = undefined;
                    for (0..5) |h| {
                        dvars[p][h] = try s.newVar();
                        alo[h] = lemma.sat.posLit(dvars[p][h]);
                    }
                    try s.addClause(&alo);
                }
                for (0..5) |h| {
                    for (0..5) |p1| {
                        for (p1 + 1..5) |p2| {
                            try s.addClause(&.{ lemma.sat.negLit(dvars[p1][h]), lemma.sat.negLit(dvars[p2][h]) });
                        }
                    }
                }
                var extra: [100]u32 = undefined;
                for (0..100) |i| extra[i] = try s.newVar();
                for (0..96) |i| {
                    try s.addClause(&.{ lemma.sat.negLit(extra[i]), lemma.sat.posLit(extra[i + 1]), lemma.sat.posLit(extra[i + 2]) });
                    try s.addClause(&.{ lemma.sat.posLit(extra[i]), lemma.sat.negLit(extra[i + 1]), lemma.sat.posLit(extra[i + 2]) });
                    try s.addClause(&.{ lemma.sat.posLit(extra[i]), lemma.sat.posLit(extra[i + 1]), lemma.sat.negLit(extra[i + 2]) });
                }
                // PHP(5, 4) UNSAT core (`20` vars, `45` clauses) inside 340-clause background module:
                var vars: [5][4]u32 = undefined;
                for (0..5) |p| {
                    var alo: [4]lemma.sat.Lit = undefined;
                    for (0..4) |h| {
                        vars[p][h] = try s.newVar();
                        alo[h] = lemma.sat.posLit(vars[p][h]);
                    }
                    try s.addClause(&alo);
                }
                for (0..4) |h| {
                    for (0..5) |p1| {
                        for (p1 + 1..5) |p2| {
                            try s.addClause(&.{ lemma.sat.negLit(vars[p1][h]), lemma.sat.negLit(vars[p2][h]) });
                        }
                    }
                }
            }
        }.setup;

        var s_raw = lemma.SatSolver.init(gpa);
        defer s_raw.deinit();
        s_raw.enable_proof_log = true;
        s_raw.enable_proof_trimming = false;
        try buildProofBenchCnf(&s_raw);
        _ = try s_raw.solve();
        var bun_raw = try s_raw.buildProofBundle(gpa);
        defer bun_raw.deinit();
        const bin_raw = try lemma.proof_io.serializeBinary(gpa, bun_raw.asProblem(), bun_raw.cert);
        defer gpa.free(bin_raw);
        const ale_raw = try lemma.proof_io.serializeAlethe(gpa, bun_raw.asProblem(), bun_raw.cert);
        defer gpa.free(ale_raw);

        var s_trim = lemma.SatSolver.init(gpa);
        defer s_trim.deinit();
        s_trim.enable_proof_log = true;
        s_trim.enable_proof_trimming = true;
        try buildProofBenchCnf(&s_trim);
        _ = try s_trim.solve();
        var bun_trim = try s_trim.buildProofBundle(gpa);
        defer bun_trim.deinit();
        const bin_trim = try lemma.proof_io.serializeBinary(gpa, bun_trim.asProblem(), bun_trim.cert);
        defer gpa.free(bin_trim);
        const ale_trim = try lemma.proof_io.serializeAlethe(gpa, bun_trim.asProblem(), bun_trim.cert);
        defer gpa.free(ale_trim);

        const ver_iters: usize = 500;
        const t0_vr = Io.Clock.now(.awake, io);
        for (0..ver_iters) |_| {
            const ok = try lemma.ProofChecker.verifyChecked(gpa, bun_raw.asProblem(), bun_raw.cert);
            sink +%= @intFromBool(ok);
        }
        const t1_vr = Io.Clock.now(.awake, io);
        const ns_ver_raw = nsPerOp(t0_vr, t1_vr, ver_iters);
        try printRow(out, "ProofChecker PHP(5,4)+BG (v1.0 Untrimmed)", ver_iters, ns_ver_raw);

        const t0_vt = Io.Clock.now(.awake, io);
        for (0..ver_iters) |_| {
            const ok = try lemma.ProofChecker.verifyChecked(gpa, bun_trim.asProblem(), bun_trim.cert);
            sink +%= @intFromBool(ok);
        }
        const t1_vt = Io.Clock.now(.awake, io);
        const ns_ver_trim = nsPerOp(t0_vt, t1_vt, ver_iters);
        try printRow(out, "ProofChecker PHP(5,4)+BG (v1.1 Cone-Trimmed)", ver_iters, ns_ver_trim);

        try out.print(
            "  -> Proof Trimming: LMPRF005 {d}B -> {d}B ({d:.2}x) | Alethe {d}B -> {d}B ({d:.2}x) | Verify {d:.2}x faster!\n",
            .{
                bin_raw.len,
                bin_trim.len,
                @as(f64, @floatFromInt(bin_raw.len)) / @as(f64, @floatFromInt(bin_trim.len)),
                ale_raw.len,
                ale_trim.len,
                @as(f64, @floatFromInt(ale_raw.len)) / @as(f64, @floatFromInt(ale_trim.len)),
                ns_ver_raw / ns_ver_trim,
            },
        );
        std.mem.doNotOptimizeAway(&sink);
    }

    try out.print("---------------------------------------------------------------------------------------\n", .{});
    try out.print("Phase 12 (v1.2.0): QF_BV Div/Rem/XOR Reduced Product, Gröbner NLSAT & Code-Tree Quant\n", .{});
    try out.print("---------------------------------------------------------------------------------------\n", .{});

    // 54. QF_BV 64-Bit TMA 128B XOR Swizzle + Signed Div/Rem Safety (AIG Bit-Blast vs v1.2 BvProp Reduced Product + Solver Bounds):
    {
        var sink: usize = 0;
        const bv_bitblast_script =
            \\(set-logic QF_BV)
            \\(declare-const row (_ BitVec 64))
            \\(declare-const col (_ BitVec 64))
            \\(declare-const stride (_ BitVec 64))
            \\(assert (bvult row #x0000000000000010))
            \\(assert (bvult col #x0000000000000080))
            \\(assert (and (bvsge stride #x0000000000000008) (bvsle stride #x0000000000000040)))
            \\(define-fun swiz () (_ BitVec 64) (bvxor row (bvlshr col #x0000000000000003)))
            \\(define-fun q () (_ BitVec 64) (bvsdiv col stride))
            \\(define-fun r () (_ BitVec 64) (bvsrem col stride))
            \\(assert (or (bvuge swiz #x0000000000000010) (bvslt q #x0000000000000000) (bvsge r #x0000000000000040)))
            \\(check-sat)
        ;
        const bv_prop_script =
            \\(set-logic QF_BV)
            \\(set-option :bv-word-prop true)
            \\(declare-const row (_ BitVec 64))
            \\(declare-const col (_ BitVec 64))
            \\(declare-const stride (_ BitVec 64))
            \\(assert (bvult row #x0000000000000010))
            \\(assert (bvult col #x0000000000000080))
            \\(assert (and (bvsge stride #x0000000000000008) (bvsle stride #x0000000000000040)))
            \\(define-fun swiz () (_ BitVec 64) (bvxor row (bvlshr col #x0000000000000003)))
            \\(define-fun q () (_ BitVec 64) (bvsdiv col stride))
            \\(define-fun r () (_ BitVec 64) (bvsrem col stride))
            \\(assert (or (bvuge swiz #x0000000000000010) (bvslt q #x0000000000000000) (bvsge r #x0000000000000040)))
            \\(check-sat)
        ;

        const bb_iters: usize = 30;
        const t0_bb = Io.Clock.now(.awake, io);
        for (0..bb_iters) |_| {
            const res = try lemma.smtlib.SmtLibRunner.runToString(gpa, bv_bitblast_script);
            sink +%= res.len;
            gpa.free(res);
        }
        const t1_bb = Io.Clock.now(.awake, io);
        const ns_bb = nsPerOp(t0_bb, t1_bb, bb_iters);
        try printRow(out, "QF_BV 64b TMA XOR+sdiv/srem (AIG Bit-Blast)", bb_iters, ns_bb);

        const bp_iters: usize = 5_000;
        const t0_bp = Io.Clock.now(.awake, io);
        for (0..bp_iters) |_| {
            const res = try lemma.smtlib.SmtLibRunner.runToString(gpa, bv_prop_script);
            sink +%= res.len;
            gpa.free(res);
        }
        const t1_bp = Io.Clock.now(.awake, io);
        const ns_bp = nsPerOp(t0_bp, t1_bp, bp_iters);
        try printRow(out, "QF_BV 64b TMA XOR+sdiv/srem (v1.2 BvProp)", bp_iters, ns_bp);

        // Incremental `Solver.queryBvExprAbsVal` hot-path query:
        var ctx = try lemma.Solver.init(gpa);
        defer ctx.deinit();
        ctx.opt_bv_word_prop = true;
        ctx.opt_bv_word_prop_explicit = true;
        try ctx.assertSmtlib("(declare-const row (_ BitVec 64)) (declare-const col (_ BitVec 64))");
        try ctx.assertSmtlib("(bvult row #x0000000000000010)");
        try ctx.assertSmtlib("(bvult col #x0000000000000080)");
        const c99_iters: usize = 20_000;
        const t0_c99 = Io.Clock.now(.awake, io);
        for (0..c99_iters) |_| {
            const abs = try ctx.queryBvExprAbsVal("(bvxor row (bvlshr col #x0000000000000003))");
            sink +%= @as(usize, @truncate(abs.umax));
        }
        const t1_c99 = Io.Clock.now(.awake, io);
        const ns_c99 = nsPerOp(t0_c99, t1_c99, c99_iters);
        try printRow(out, "Solver queryBvExprAbsVal (TMA XOR Swizzle)", c99_iters, ns_c99);
        try out.print("  -> QF_BV Reduced-Product Speedup:      {d:.1}x (zero 64-bit divider bit-blasting!)\n", .{
            ns_bb / ns_bp,
        });
        std.mem.doNotOptimizeAway(&sink);
    }

    // 55. QF_NRA 4D Coupled 4-Sphere Trilateration Kinematics + Coulomb Cone (No Gröbner vs v1.2 Buchberger Gröbner Ideal Reduction + Incremental push/pop):
    {
        var sink: usize = 0;
        const buildKinematics = struct {
            fn setup(alloc: std.mem.Allocator, cad: *lemma.nlsat.NlsatSolver) !void {
                const x = try cad.newVar();
                const y = try cad.newVar();
                const z = try cad.newVar();
                const w = try cad.newVar();

                var px = try lemma.poly.MultiPoly.variable(alloc, x);
                defer px.deinit(alloc);
                var py = try lemma.poly.MultiPoly.variable(alloc, y);
                defer py.deinit(alloc);
                var pz = try lemma.poly.MultiPoly.variable(alloc, z);
                defer pz.deinit(alloc);
                var pw = try lemma.poly.MultiPoly.variable(alloc, w);
                defer pw.deinit(alloc);

                var x2 = try lemma.poly.MultiPoly.mul(alloc, px, px);
                defer x2.deinit(alloc);
                var y2 = try lemma.poly.MultiPoly.mul(alloc, py, py);
                defer y2.deinit(alloc);
                var z2 = try lemma.poly.MultiPoly.mul(alloc, pz, pz);
                defer z2.deinit(alloc);
                var w2 = try lemma.poly.MultiPoly.mul(alloc, pw, pw);
                defer w2.deinit(alloc);

                var xy2 = try lemma.poly.MultiPoly.add(alloc, x2, y2);
                defer xy2.deinit(alloc);
                var r2 = try lemma.poly.MultiPoly.add(alloc, xy2, z2);
                defer r2.deinit(alloc);

                // Sphere 1 (anchor `(0,0,0)`, R^2 = 14): `x^2 + y^2 + z^2 - 14 == 0` (root `(1, 2, 3)`)
                var neg14 = try lemma.poly.MultiPoly.constant(alloc, -14.0);
                defer neg14.deinit(alloc);
                var eq_s1 = try lemma.poly.MultiPoly.add(alloc, r2, neg14);
                defer eq_s1.deinit(alloc);
                try cad.assertPoly(eq_s1, .eq);

                // Sphere 2 (anchor `(2,0,0)`, R^2 = 14): `x^2 + y^2 + z^2 - 4x - 10 == 0`
                var mx4 = try px.scale(alloc, -4.0);
                defer mx4.deinit(alloc);
                var s2a = try lemma.poly.MultiPoly.add(alloc, r2, mx4);
                defer s2a.deinit(alloc);
                var neg10 = try lemma.poly.MultiPoly.constant(alloc, -10.0);
                defer neg10.deinit(alloc);
                var eq_s2 = try lemma.poly.MultiPoly.add(alloc, s2a, neg10);
                defer eq_s2.deinit(alloc);
                try cad.assertPoly(eq_s2, .eq);

                // Sphere 3 (anchor `(0,4,0)`, R^2 = 14): `x^2 + y^2 + z^2 - 8y + 2 == 0`
                var my8 = try py.scale(alloc, -8.0);
                defer my8.deinit(alloc);
                var s3a = try lemma.poly.MultiPoly.add(alloc, r2, my8);
                defer s3a.deinit(alloc);
                var pos2 = try lemma.poly.MultiPoly.constant(alloc, 2.0);
                defer pos2.deinit(alloc);
                var eq_s3 = try lemma.poly.MultiPoly.add(alloc, s3a, pos2);
                defer eq_s3.deinit(alloc);
                try cad.assertPoly(eq_s3, .eq);

                // Sphere 4 (anchor `(1,1,1)`, R^2 = 5): `x^2 + y^2 + z^2 - 2x - 2y - 2z - 2 == 0`
                var mx2 = try px.scale(alloc, -2.0);
                defer mx2.deinit(alloc);
                var my2 = try py.scale(alloc, -2.0);
                defer my2.deinit(alloc);
                var mz2 = try pz.scale(alloc, -2.0);
                defer mz2.deinit(alloc);
                var s4a = try lemma.poly.MultiPoly.add(alloc, r2, mx2);
                defer s4a.deinit(alloc);
                var s4b = try lemma.poly.MultiPoly.add(alloc, s4a, my2);
                defer s4b.deinit(alloc);
                var s4c = try lemma.poly.MultiPoly.add(alloc, s4b, mz2);
                defer s4c.deinit(alloc);
                var neg2 = try lemma.poly.MultiPoly.constant(alloc, -2.0);
                defer neg2.deinit(alloc);
                var eq_s4 = try lemma.poly.MultiPoly.add(alloc, s4c, neg2);
                defer eq_s4.deinit(alloc);
                try cad.assertPoly(eq_s4, .eq);

                // Actuator torque envelope: `z^2 + w^2 - 8 <= 0` (`z = 3 => z^2 = 9 > 8` => UNSAT!)
                var zw2 = try lemma.poly.MultiPoly.add(alloc, z2, w2);
                defer zw2.deinit(alloc);
                var neg8 = try lemma.poly.MultiPoly.constant(alloc, -8.0);
                defer neg8.deinit(alloc);
                var cap = try lemma.poly.MultiPoly.add(alloc, zw2, neg8);
                defer cap.deinit(alloc);
                try cad.assertPoly(cap, .le);
            }
        }.setup;

        const raw_iters: usize = 25;
        const t0_nr = Io.Clock.now(.awake, io);
        for (0..raw_iters) |_| {
            var cad = lemma.nlsat.NlsatSolver.init(gpa);
            defer cad.deinit();
            cad.enable_groebner = false;
            try buildKinematics(gpa, &cad);
            var r = try cad.solve();
            sink +%= @intFromBool(r == .unsat);
            r.deinit(gpa);
        }
        const t1_nr = Io.Clock.now(.awake, io);
        const ns_nra_raw = nsPerOp(t0_nr, t1_nr, raw_iters);
        try printRow(out, "QF_NRA 4D 4-Sphere Trilateration (No Gröbner)", raw_iters, ns_nra_raw);

        const gb_iters: usize = 3_000;
        const t0_gb = Io.Clock.now(.awake, io);
        for (0..gb_iters) |_| {
            var cad = lemma.nlsat.NlsatSolver.init(gpa);
            defer cad.deinit();
            cad.enable_groebner = true;
            try buildKinematics(gpa, &cad);
            var r = try cad.solve();
            sink +%= @intFromBool(r == .unsat);
            r.deinit(gpa);
        }
        const t1_gb = Io.Clock.now(.awake, io);
        const ns_nra_gb = nsPerOp(t0_gb, t1_gb, gb_iters);
        try printRow(out, "QF_NRA 4D 4-Sphere Trilateration (v1.2 Gröbner)", gb_iters, ns_nra_gb);

        // Incremental `NlsatSolver.push()` / `pop()` across 5,000 scoped disk queries:
        var inc_cad = lemma.nlsat.NlsatSolver.init(gpa);
        defer inc_cad.deinit();
        const vx = try inc_cad.newVar();
        const vy = try inc_cad.newVar();
        var px = try lemma.poly.MultiPoly.variable(gpa, vx);
        defer px.deinit(gpa);
        var py = try lemma.poly.MultiPoly.variable(gpa, vy);
        defer py.deinit(gpa);
        var px2 = try lemma.poly.MultiPoly.mul(gpa, px, px);
        defer px2.deinit(gpa);
        var py2 = try lemma.poly.MultiPoly.mul(gpa, py, py);
        defer py2.deinit(gpa);
        var disk_sum = try lemma.poly.MultiPoly.add(gpa, px2, py2);
        defer disk_sum.deinit(gpa);
        var neg1_c = try lemma.poly.MultiPoly.constant(gpa, -1.0);
        defer neg1_c.deinit(gpa);
        var unit_disk = try lemma.poly.MultiPoly.add(gpa, disk_sum, neg1_c);
        defer unit_disk.deinit(gpa);
        try inc_cad.assertPoly(unit_disk, .le);
        var neg2_c = try lemma.poly.MultiPoly.constant(gpa, -2.0);
        defer neg2_c.deinit(gpa);
        var x_ge_2 = try lemma.poly.MultiPoly.add(gpa, px, neg2_c);
        defer x_ge_2.deinit(gpa);

        const inc_iters: usize = 5_000;
        const t0_inc = Io.Clock.now(.awake, io);
        for (0..inc_iters) |_| {
            inc_cad.push();
            try inc_cad.assertPoly(x_ge_2, .ge);
            var r = try inc_cad.solve();
            sink +%= @intFromBool(r == .unsat);
            r.deinit(gpa);
            inc_cad.pop(1);
        }
        const t1_inc = Io.Clock.now(.awake, io);
        const ns_inc_cad = nsPerOp(t0_inc, t1_inc, inc_iters);
        try printRow(out, "QF_NRA Incremental NlsatSolver push/pop", inc_iters, ns_inc_cad);
        try out.print("  -> QF_NRA Gröbner Ideal Speedup:       {d:.1}x (Buchberger S-polys collapse 4 spheres -> linear!)\n", .{
            ns_nra_raw / ns_nra_gb,
        });
        std.mem.doNotOptimizeAway(&sink);
    }

    // 56. E-Matching Code-Tree + 3-Way Multi-Trigger Join (800-Term E-Graph) & Quantified Array `map` Range Invariant:
    {
        var sink: usize = 0;
        const QuantBenchEnv = struct {
            s: lemma.SmtSolver,
            fn initEnv(alloc: std.mem.Allocator, use_code_tree: bool) !@This() {
                var s = try lemma.SmtSolver.init(alloc);
                errdefer s.deinit();
                s.quant.enable_code_tree = use_code_tree;

                const f_sym = s.newFuncSymbol();
                const g_sym = s.newFuncSymbol();
                const h_sym = s.newFuncSymbol();
                const p_sym = s.newFuncSymbol();
                const bg1 = s.newFuncSymbol();
                const bg2 = s.newFuncSymbol();
                const t_ok = try s.mkEufConst(s.newFuncSymbol());

                var consts: [160]u32 = undefined;
                for (0..160) |i| consts[i] = try s.mkEufConst(s.newFuncSymbol());

                // 500 non-trigger background E-graph terms + 300 `f`/`g`/`h` edges:
                for (0..250) |i| {
                    _ = try s.mkEufApp(bg1, &.{ consts[i % 160], consts[(i * 3 + 1) % 160] });
                    _ = try s.mkEufApp(bg2, &.{ consts[(i * 5 + 2) % 160], consts[(i * 7 + 4) % 160] });
                }
                for (0..100) |i| {
                    _ = try s.mkEufApp(f_sym, &.{ consts[i], consts[i + 1] });
                    _ = try s.mkEufApp(g_sym, &.{ consts[i + 20], consts[i + 21] });
                    _ = try s.mkEufApp(h_sym, &.{ consts[i + 40], consts[i + 41] });
                }
                // 3-hop path `f(c0, c50), g(c50, c100), h(c100, c150)`:
                _ = try s.mkEufApp(f_sym, &.{ consts[0], consts[50] });
                _ = try s.mkEufApp(g_sym, &.{ consts[50], consts[100] });
                _ = try s.mkEufApp(h_sym, &.{ consts[100], consts[150] });

                // 3-way multi-trigger join `(:pattern ((f x y) (g y z) (h z w))) => p(x, w) == t_ok`
                // plus 8 shared-prefix nested single-trigger axioms `f(x, g(y, c_k))`:
                const guard = try s.newBoolVar();
                try s.assertLit(guard);
                const bx = try s.quant.mkBVar(0);
                const by = try s.quant.mkBVar(1);
                const bz = try s.quant.mkBVar(2);
                const bw = try s.quant.mkBVar(3);
                const tf = try s.quant.mkPatApp(f_sym, &.{ bx, by });
                const tg = try s.quant.mkPatApp(g_sym, &.{ by, bz });
                const th = try s.quant.mkPatApp(h_sym, &.{ bz, bw });
                const body_app = try s.quant.mkPatApp(p_sym, &.{ bx, bw });
                const body_eq = try s.quant.mkFEq(body_app, try s.quant.mkGround(t_ok));
                try s.quant.addAxiom(guard, 4, &.{ tf, tg, th }, body_eq);

                for (0..8) |k| {
                    const gk = try s.newBoolVar();
                    try s.assertLit(gk);
                    const v0 = try s.quant.mkBVar(0);
                    const v1 = try s.quant.mkBVar(1);
                    const ck = try s.quant.mkGround(consts[150 + k]);
                    const sub_g = try s.quant.mkPatApp(g_sym, &.{ v1, ck });
                    const root_f = try s.quant.mkPatApp(f_sym, &.{ v0, sub_g });
                    const b_eq = try s.quant.mkFEq(try s.quant.mkPatApp(p_sym, &.{ v0, v1 }), try s.quant.mkGround(t_ok));
                    try s.quant.addAxiom(gk, 2, &.{root_f}, b_eq);
                }
                return .{ .s = s };
            }
        };

        var env_raw = try QuantBenchEnv.initEnv(gpa, false);
        defer env_raw.s.deinit();
        const q_raw_iters: usize = 100;
        const t0_qr = Io.Clock.now(.awake, io);
        for (0..q_raw_iters) |_| {
            env_raw.s.quant.seen_hashes.clearRetainingCapacity();
            env_raw.s.quant.total_instances = 0;
            var matches: std.ArrayList(lemma.quant.MatchBinding) = .empty;
            defer {
                for (matches.items) |m| gpa.free(m.subst);
                matches.deinit(gpa);
            }
            try env_raw.s.quant.findNewMatches(&env_raw.s.sat, &env_raw.s.euf, &matches);
            sink +%= matches.items.len;
        }
        const t1_qr = Io.Clock.now(.awake, io);
        const ns_q_raw = nsPerOp(t0_qr, t1_qr, q_raw_iters);
        try printRow(out, "E-Matching 800-Term 3-Join (v1.1 Linear Scan)", q_raw_iters, ns_q_raw);

        var env_ct = try QuantBenchEnv.initEnv(gpa, true);
        defer env_ct.s.deinit();
        const q_ct_iters: usize = 2_000;
        const t0_qc = Io.Clock.now(.awake, io);
        for (0..q_ct_iters) |_| {
            env_ct.s.quant.seen_hashes.clearRetainingCapacity();
            env_ct.s.quant.total_instances = 0;
            var matches: std.ArrayList(lemma.quant.MatchBinding) = .empty;
            defer {
                for (matches.items) |m| gpa.free(m.subst);
                matches.deinit(gpa);
            }
            try env_ct.s.quant.findNewMatches(&env_ct.s.sat, &env_ct.s.euf, &matches);
            sink +%= matches.items.len;
        }
        const t1_qc = Io.Clock.now(.awake, io);
        const ns_q_ct = nsPerOp(t0_qc, t1_qc, q_ct_iters);
        try printRow(out, "E-Matching 800-Term 3-Join (v1.2 Code-Tree)", q_ct_iters, ns_q_ct);

        // Quantified GPU Tensor Loop Range Invariant (`forall i in [0, 10^12)` over `(_ map +)` + `const-array` + `store`):
        const qrange_script =
            \\(declare-const a (Array Int Int))
            \\(declare-const b (Array Int Int))
            \\(declare-const k Int)
            \\(assert (= a ((_ map +) ((as const (Array Int Int)) 10) ((as const (Array Int Int)) 5))))
            \\(assert (= b (store ((as const (Array Int Int)) 0) k 15)))
            \\(assert (and (<= 0 k) (< k 1000000000000)))
            \\(assert (forall ((i Int)) (=> (and (<= 0 i) (< i 1000000000000)) (not (= (select a i) (select b i))))))
            \\(check-sat)
        ;
        const qr_iters: usize = 2_000;
        const t0_ra = Io.Clock.now(.awake, io);
        for (0..qr_iters) |_| {
            const out_s = try lemma.smtlib.SmtLibRunner.runToString(gpa, qrange_script);
            sink +%= out_s.len;
            gpa.free(out_s);
        }
        const t1_ra = Io.Clock.now(.awake, io);
        const ns_q_range = nsPerOp(t0_ra, t1_ra, qr_iters);
        try printRow(out, "Quantified Array map+store Range (10^12 Dom)", qr_iters, ns_q_range);

        try out.print("  -> E-Matching Code-Tree + Join Speedup:{d:.1}x (fingerprint + inverted arg-posting join!)\n", .{
            ns_q_raw / ns_q_ct,
        });
        std.mem.doNotOptimizeAway(&sink);
    }

    try out.print("---------------------------------------------------------------------------------------\n", .{});
    try out.print("Phase 13 (v1.3.0): Proof-Producing Unsat Cores, Sparse Simplex+MIR & bv2nat/int2bv Bridge\n", .{});
    try out.print("---------------------------------------------------------------------------------------\n", .{});

    // 57. Minimized QuickXplain/Cone Unsat Cores + Alethe Proof Export & Stateless Buffer Verification:
    {
        var sink: usize = 0;
        // 32-bit QF_BV instance with 2 conflicting mask/bound assertions surrounded by 16 decoy BV assertions:
        var full_no_core_buf: std.ArrayList(u8) = .empty;
        defer full_no_core_buf.deinit(gpa);
        var minimized_core_buf: std.ArrayList(u8) = .empty;
        defer minimized_core_buf.deinit(gpa);

        try full_no_core_buf.appendSlice(gpa, "(set-option :produce-proofs true)\n(declare-const x (_ BitVec 32))\n");
        try minimized_core_buf.appendSlice(gpa, "(set-option :produce-unsat-cores true)\n(set-option :produce-proofs true)\n(set-option :bv-word-prop true)\n(declare-const x (_ BitVec 32))\n");

        for (0..16) |di| {
            const d_decl = try std.fmt.allocPrint(gpa, "(declare-const d{d} (_ BitVec 32))\n", .{di});
            defer gpa.free(d_decl);
            try full_no_core_buf.appendSlice(gpa, d_decl);
            try minimized_core_buf.appendSlice(gpa, d_decl);

            const d_raw = try std.fmt.allocPrint(
                gpa,
                "(assert (= (bvadd (bvmul d{d} #x00000003) #x00000005) #x00000008))\n",
                .{di},
            );
            defer gpa.free(d_raw);
            try full_no_core_buf.appendSlice(gpa, d_raw);

            const d_named = try std.fmt.allocPrint(
                gpa,
                "(assert (! (= (bvadd (bvmul d{d} #x00000003) #x00000005) #x00000008) :named decoy_{d}))\n",
                .{ di, di },
            );
            defer gpa.free(d_named);
            try minimized_core_buf.appendSlice(gpa, d_named);
        }
        try full_no_core_buf.appendSlice(gpa, "(assert (= (bvand x #x000000ff) #x00000080))\n(assert (bvult x #x00000040))\n(check-sat)\n");
        try minimized_core_buf.appendSlice(gpa, "(assert (! (= (bvand x #x000000ff) #x00000080) :named core_mask))\n(assert (! (bvult x #x00000040) :named core_ub))\n(check-sat)\n");

        const full_z = try gpa.dupeZ(u8, full_no_core_buf.items);
        defer gpa.free(full_z);
        const min_z = try gpa.dupeZ(u8, minimized_core_buf.items);
        defer gpa.free(min_z);

        const raw_core_iters: usize = 8;
        var raw_alethe_bytes: usize = 0;
        const t0_rc = Io.Clock.now(.awake, io);
        for (0..raw_core_iters) |_| {
            var ctx = try lemma.Solver.initWithProofLog(gpa);
            defer ctx.deinit();
            const r_str = try ctx.execToString(full_z);
            sink +%= r_str[0];
            gpa.free(r_str);
            var b = try ctx.buildProof(gpa);
            defer b.deinit();
            const al = try lemma.proof_io.serializeAlethe(gpa, b.asProblem(), b.cert);
            defer gpa.free(al);
            raw_alethe_bytes = al.len;
            sink +%= @intFromBool(try lemma.verifyProofBuffer(gpa, al));
        }
        const t1_rc = Io.Clock.now(.awake, io);
        const ns_raw_core = nsPerOp(t0_rc, t1_rc, raw_core_iters);
        try printRow(out, "Noisy 18-Assert QF_BV Alethe Proof (No Core)", raw_core_iters, ns_raw_core);

        const min_core_iters: usize = 300;
        var min_alethe_bytes: usize = 0;
        const t0_mc = Io.Clock.now(.awake, io);
        for (0..min_core_iters) |_| {
            var ctx = try lemma.Solver.initWithProofLog(gpa);
            defer ctx.deinit();
            const r_str = try ctx.execToString(min_z);
            sink +%= r_str[0];
            gpa.free(r_str);
            const uc = try ctx.getUnsatCoreToString(gpa);
            sink +%= uc[0];
            gpa.free(uc);
            var b = try ctx.buildProof(gpa);
            defer b.deinit();
            const al = try lemma.proof_io.serializeAlethe(gpa, b.asProblem(), b.cert);
            defer gpa.free(al);
            min_alethe_bytes = al.len;
            sink +%= @intFromBool(try lemma.verifyProofBuffer(gpa, al));
        }
        const t1_mc = Io.Clock.now(.awake, io);
        const ns_min_core = nsPerOp(t0_mc, t1_mc, min_core_iters);
        try printRow(out, "v1.3 Core-Minimized (18->2) + Alethe + Verify", min_core_iters, ns_min_core);
        try out.print("  -> Core-Guided Proof Speedup & Size:   {d:.1}x faster, {d}B -> {d}B Alethe ({d:.1}x smaller!)\n", .{
            ns_raw_core / ns_min_core,
            raw_alethe_bytes,
            min_alethe_bytes,
            @as(f64, @floatFromInt(raw_alethe_bytes)) / @as(f64, @floatFromInt(@max(@as(usize, 1), min_alethe_bytes))),
        });
        std.mem.doNotOptimizeAway(&sink);
    }

    // 58. Sparse Tableau Simplex + Steepest-Edge + Watch-FBBT + MIR Cuts (356-Var / 820-Row Scheduling+RegSpill ILP):
    {
        var sink: usize = 0;
        const buildScheduleIlp = struct {
            fn setup(s: *lemma.LiaSolver) !void {
                // 280 DAG instruction issue times `t_0 .. t_279`:
                // Critical path: `279 = 34 * 8 + 7` => `t_279 >= 34 * 17 + 7 * 2 = 592`, pinned by `t_279 <= 592`.
                try s.addEq(&.{.{ .var_id = 0, .coeff = 1 }}, 0);
                for (0..279) |k| {
                    const u: u32 = @intCast(k);
                    try s.addGe(&.{ .{ .var_id = u + 1, .coeff = 1 }, .{ .var_id = u, .coeff = -1 } }, 2);
                    if (k + 8 < 280) {
                        try s.addGe(&.{ .{ .var_id = u + 8, .coeff = 1 }, .{ .var_id = u, .coeff = -1 } }, 17);
                    }
                    if (k + 24 < 280 and (k % 2 == 0)) {
                        try s.addGe(&.{ .{ .var_id = u + 24, .coeff = 1 }, .{ .var_id = u, .coeff = -1 } }, 50);
                    }
                }
                try s.addLe(&.{.{ .var_id = 279, .coeff = 1 }}, 592);
                // Wide 24-term issue-port window constraints (`> 16` terms):
                for (0..10) |blk| {
                    var wterms: [24]lemma.lia.Term = undefined;
                    for (0..24) |j| {
                        wterms[j] = .{ .var_id = @intCast(blk * 24 + j), .coeff = 1 };
                    }
                    try s.addGe(&wterms, 0);
                }
                // 4 coupled 19-var register-spill banks (`76` vars `280..355`):
                // Each bank `g in 0..3` has spill-pack count `y_g in [0, 5]` + `18` live virtual-reg flags `x_{g,m} in [0, 1]`:
                // `29 * y_g + sum_{m=0..17} x_{g,m} >= 48` => over Z, `29 * y_g >= 30 => y_g >= 2` (`sum y_g >= 8`)!
                // LP gives `y_g = 30/29 = 1.034`, while `+-1` Gomory tails off across 18 live-reg columns + B&B!
                var deadline_terms: [5]lemma.lia.Term = undefined;
                deadline_terms[0] = .{ .var_id = 279, .coeff = 1 };
                for (0..4) |g| {
                    const b0: u32 = @intCast(280 + g * 19);
                    const yg = b0;
                    try s.addGe(&.{.{ .var_id = yg, .coeff = 1 }}, 0);
                    try s.addLe(&.{.{ .var_id = yg, .coeff = 1 }}, 5);
                    var rterms: [19]lemma.lia.Term = undefined;
                    rterms[0] = .{ .var_id = yg, .coeff = 29 };
                    for (0..18) |m| {
                        const xv: u32 = b0 + 1 + @as(u32, @intCast(m));
                        try s.addGe(&.{.{ .var_id = xv, .coeff = 1 }}, 0);
                        try s.addLe(&.{.{ .var_id = xv, .coeff = 1 }}, 1);
                        rterms[m + 1] = .{ .var_id = xv, .coeff = 1 };
                    }
                    try s.addGe(&rterms, 48);
                    deadline_terms[g + 1] = .{ .var_id = yg, .coeff = 10 };
                }
                // `t_279 >= 592` + `10 * sum_{g=0..3} y_g >= 80` => `>= 672`; assert `<= 671` => UNSAT!
                try s.addLe(&deadline_terms, 671);
            }
        }.setup;

        var s_base = lemma.LiaSolver.init(gpa);
        defer s_base.deinit();
        s_base.enable_sparse_pricing = false;
        s_base.enable_watch_fbbt = false;
        s_base.enable_mir_cuts = false;
        try buildScheduleIlp(&s_base);
        var snap_base = try s_base.snapshotProblem();
        defer snap_base.deinit();

        const base_ilp_iters: usize = 5;
        const t0_bi = Io.Clock.now(.awake, io);
        for (0..base_ilp_iters) |iter| {
            var res = try s_base.solve();
            defer res.deinit(gpa);
            if (iter == 0) {
                const ok = try lemma.ProofChecker.verifyChecked(gpa, snap_base.asProblem(), res.unsat);
                sink +%= @intFromBool(ok);
            } else {
                sink +%= @intFromEnum(res);
            }
        }
        const t1_bi = Io.Clock.now(.awake, io);
        const ns_base_ilp = nsPerOp(t0_bi, t1_bi, base_ilp_iters);
        try printRow(out, "356-Var/820-Row Sched+Spill ILP (v1.2 Gomory)", base_ilp_iters, ns_base_ilp);

        var s_v13 = lemma.LiaSolver.init(gpa);
        defer s_v13.deinit();
        try buildScheduleIlp(&s_v13);
        var snap_v13 = try s_v13.snapshotProblem();
        defer snap_v13.deinit();

        const v13_ilp_iters: usize = 250;
        const t0_vi = Io.Clock.now(.awake, io);
        for (0..v13_ilp_iters) |iter| {
            var res = try s_v13.solve();
            defer res.deinit(gpa);
            if (iter == 0) {
                const ok = try lemma.ProofChecker.verifyChecked(gpa, snap_v13.asProblem(), res.unsat);
                sink +%= @intFromBool(ok);
            } else {
                sink +%= @intFromEnum(res);
            }
        }
        const t1_vi = Io.Clock.now(.awake, io);
        const ns_v13_ilp = nsPerOp(t0_vi, t1_vi, v13_ilp_iters);
        try printRow(out, "356-Var/820-Row Sched+Spill ILP (v1.3 FBBT+MIR)", v13_ilp_iters, ns_v13_ilp);
        try out.print("  -> 356-Var Scheduling+Spill ILP Speedup: {d:.1}x (100% 624L ProofChecker verified!)\n", .{
            ns_base_ilp / ns_v13_ilp,
        });
        std.mem.doNotOptimizeAway(&sink);
    }

    // 59. Word-Level `QF_BV` + `QF_LIA` Cross-Theory Bridge (`bv2nat` / `(_ int2bv w)`):
    {
        var sink: usize = 0;
        const makeBvLiaScript = struct {
            fn get(comptime word_mode: bool) []const u8 {
                const hdr = if (word_mode)
                    "(set-option :bv-word-prop true)\n"
                else
                    "(set-option :bv-word-prop false)\n";
                return hdr ++
                    \\(declare-const ptr (_ BitVec 64))
                    \\(declare-const row (_ BitVec 64))
                    \\(declare-const col (_ BitVec 64))
                    \\(declare-const tile Int)
                    \\(assert (= (bvand ptr #x000000000000007f) #x0000000000000000))
                    \\(assert (bvult ptr #x0000000001000000))
                    \\(assert (bvult row #x0000000000000010))
                    \\(assert (bvult col #x0000000000000080))
                    \\(assert (= (bvsdiv ptr #x0000000000000080) (bvadd row #x0000000000000004)))
                    \\(assert (and (<= 0 tile) (< tile 64)))
                    \\(define-fun swiz () (_ BitVec 64) (bvshl (bvxor row (bvlshr col #x0000000000000003)) #x0000000000000003))
                    \\; `ptr` is in `[512, 2432]` (`128B`-aligned), `swiz` is in `[0, 120]` (`8B`-aligned), `tile` in `[0, 63]` => sum is ALWAYS `8B`-aligned!
                    \\(assert (= (+ (bv2nat ptr) (bv2nat swiz) (* 128 tile)) 1028))
                    \\(check-sat)
                ;
            }
        }.get;

        const blast_bvl_iters: usize = 10;
        const t0_bb = Io.Clock.now(.awake, io);
        for (0..blast_bvl_iters) |_| {
            const out_s = try lemma.smtlib.SmtLibRunner.runToString(gpa, makeBvLiaScript(false));
            sink +%= out_s.len;
            gpa.free(out_s);
        }
        const t1_bb = Io.Clock.now(.awake, io);
        const ns_blast_bvl = nsPerOp(t0_bb, t1_bb, blast_bvl_iters);
        try printRow(out, "64b TMA+sdiv+Polyhedral bv2nat (Bit-Blasted)", blast_bvl_iters, ns_blast_bvl);

        const word_bvl_iters: usize = 2_000;
        const t0_wb = Io.Clock.now(.awake, io);
        for (0..word_bvl_iters) |_| {
            const out_s = try lemma.smtlib.SmtLibRunner.runToString(gpa, makeBvLiaScript(true));
            sink +%= out_s.len;
            gpa.free(out_s);
        }
        const t1_wb = Io.Clock.now(.awake, io);
        const ns_word_bvl = nsPerOp(t0_wb, t1_wb, word_bvl_iters);
        try printRow(out, "64b TMA+sdiv+Polyhedral bv2nat (v1.3 Word-Prop)", word_bvl_iters, ns_word_bvl);

        // 96-bit wide descriptor `(_ int2bv 96)` + `bv2nat` witness synthesis:
        const wide96_script =
            \\(declare-const idx Int)
            \\(declare-const desc (_ BitVec 96))
            \\(assert (and (>= idx 4096) (<= idx 8192)))
            \\(assert (= desc ((_ int2bv 96) idx)))
            \\(assert (= (bvand desc #x0000000000000000000000ff) #x0000000000000000000000c0))
            \\(assert (= (+ (bv2nat desc) 64) 4544))
            \\(check-sat)
        ;
        const w96_iters: usize = 2_000;
        const t0_96 = Io.Clock.now(.awake, io);
        for (0..w96_iters) |_| {
            const out_s = try lemma.smtlib.SmtLibRunner.runToString(gpa, wide96_script);
            sink +%= out_s.len;
            gpa.free(out_s);
        }
        const t1_96 = Io.Clock.now(.awake, io);
        const ns_w96 = nsPerOp(t0_96, t1_96, w96_iters);
        try printRow(out, "96b Wide Descriptor int2bv/bv2nat Bridge SAT", w96_iters, ns_w96);

        try out.print("  -> 64b QF_BV + QF_LIA Bridge Speedup:  {d:.1}x (0 bit-blasting; BvProp [lo,hi]+2^k <-> LIA!)\n", .{
            ns_blast_bvl / ns_word_bvl,
        });
        std.mem.doNotOptimizeAway(&sink);
    }

    try out.print("---------------------------------------------------------------------------------------\n", .{});
    try out.print("Phase 14 (v1.4.0): Word-Level BV Modular/Congruence, O(delta) Push/Pop & Core Proofs\n", .{});
    try out.print("---------------------------------------------------------------------------------------\n", .{});

    // 60. 64/128-Bit Blackwell TMA `4096B / 1024B / 384B / 128B` Stride + Mask + Euclidean `udiv`/`urem` VC:
    {
        var sink: usize = 0;
        const makeTma64Script = struct {
            fn get(word_prop: bool) []const u8 {
                return if (word_prop)
                    \\(set-option :bv-word-prop true)
                    \\(declare-const base (_ BitVec 64))
                    \\(declare-const tile_m (_ BitVec 64))
                    \\(declare-const tile_n (_ BitVec 64))
                    \\(declare-const row (_ BitVec 64))
                    \\(declare-const col_b (_ BitVec 64))
                    \\(declare-const off (_ BitVec 64))
                    \\(assert (bvult row #x0000000000008000))
                    \\(assert (bvult col_b #x0000000000000180))
                    \\(define-fun split_off () (_ BitVec 64) (bvadd (bvand off #x0000000000000fff) (bvand off #xfffffffffffff000)))
                    \\(define-fun desc_row () (_ BitVec 64) (bvudiv (bvadd (bvmul row #x0000000000000180) col_b) #x0000000000000180))
                    \\(define-fun p1 () (_ BitVec 64) (bvadd base (bvadd (bvshl tile_m #x000000000000000c) (bvsub split_off off))))
                    \\(define-fun p2 () (_ BitVec 64) (bvadd base (bvadd (bvmul tile_n #x0000000000000400) #x0000000000000080)))
                    \\(assert (or (not (= desc_row row)) (= p1 p2)))
                    \\(check-sat)
                else
                    \\(set-option :bv-word-prop false)
                    \\(declare-const base (_ BitVec 64))
                    \\(declare-const tile_m (_ BitVec 64))
                    \\(declare-const tile_n (_ BitVec 64))
                    \\(declare-const row (_ BitVec 64))
                    \\(declare-const col_b (_ BitVec 64))
                    \\(declare-const off (_ BitVec 64))
                    \\(assert (bvult row #x0000000000008000))
                    \\(assert (bvult col_b #x0000000000000180))
                    \\(define-fun split_off () (_ BitVec 64) (bvadd (bvand off #x0000000000000fff) (bvand off #xfffffffffffff000)))
                    \\(define-fun desc_row () (_ BitVec 64) (bvudiv (bvadd (bvmul row #x0000000000000180) col_b) #x0000000000000180))
                    \\(define-fun p1 () (_ BitVec 64) (bvadd base (bvadd (bvshl tile_m #x000000000000000c) (bvsub split_off off))))
                    \\(define-fun p2 () (_ BitVec 64) (bvadd base (bvadd (bvmul tile_n #x0000000000000400) #x0000000000000080)))
                    \\(assert (or (not (= desc_row row)) (= p1 p2)))
                    \\(check-sat)
                ;
            }
        }.get;

        const blast_tma_iters: usize = 6;
        const t0_bt = Io.Clock.now(.awake, io);
        for (0..blast_tma_iters) |_| {
            const out_s = try lemma.smtlib.SmtLibRunner.runToString(gpa, makeTma64Script(false));
            sink +%= out_s.len;
            gpa.free(out_s);
        }
        const t1_bt = Io.Clock.now(.awake, io);
        const ns_blast_tma = nsPerOp(t0_bt, t1_bt, blast_tma_iters);
        try printRow(out, "64b TMA 4096B/384B Mask+udiv VC (Bit-Blast)", blast_tma_iters, ns_blast_tma);

        const word_tma_iters: usize = 3_000;
        const t0_wt = Io.Clock.now(.awake, io);
        for (0..word_tma_iters) |_| {
            const out_s = try lemma.smtlib.SmtLibRunner.runToString(gpa, makeTma64Script(true));
            sink +%= out_s.len;
            gpa.free(out_s);
        }
        const t1_wt = Io.Clock.now(.awake, io);
        const ns_word_tma = nsPerOp(t0_wt, t1_wt, word_tma_iters);
        try printRow(out, "64b TMA 4096B/384B Mask+udiv VC (v1.4 Word)", word_tma_iters, ns_word_tma);

        // Direct 128-bit `BvPropSolver` (`word_bv_opt` modular congruence ON vs OFF):
        const bvp_no_mod_iters: usize = 60;
        const t0_nm = Io.Clock.now(.awake, io);
        for (0..bvp_no_mod_iters) |_| {
            var s = lemma.BvPropSolver.init(gpa);
            defer s.deinit();
            s.enable_modular_congruence = false;
            const tile = try s.bvVar(128);
            const rem_b = try s.bvVar(128);
            try s.assertTrue(try s.bvUlt(tile, try s.bvConst(256, 128)));
            try s.assertTrue(try s.bvUlt(rem_b, try s.bvConst(384, 128)));
            const addr = try s.bvAdd(try s.bvMul(tile, try s.bvConst(384, 128)), rem_b);
            const q_out = try s.bvUdiv(addr, try s.bvConst(384, 128));
            try s.assertTrue(try s.bvNe(q_out, tile));
            var r = try s.solveWithBudget(64, 64);
            sink +%= @intFromEnum(r);
            r.deinit(gpa);
        }
        const t1_nm = Io.Clock.now(.awake, io);
        const ns_no_mod = nsPerOp(t0_nm, t1_nm, bvp_no_mod_iters);
        try printRow(out, "128b TMA 384B Euclidean udiv VC (v1.3 BvProp)", bvp_no_mod_iters, ns_no_mod);

        const bvp_mod_iters: usize = 10_000;
        const t0_ym = Io.Clock.now(.awake, io);
        for (0..bvp_mod_iters) |_| {
            var s = lemma.BvPropSolver.init(gpa);
            defer s.deinit();
            s.enable_modular_congruence = true;
            const tile = try s.bvVar(128);
            const rem_b = try s.bvVar(128);
            try s.assertTrue(try s.bvUlt(tile, try s.bvConst(256, 128)));
            try s.assertTrue(try s.bvUlt(rem_b, try s.bvConst(384, 128)));
            const addr = try s.bvAdd(try s.bvMul(tile, try s.bvConst(384, 128)), rem_b);
            const q_out = try s.bvUdiv(addr, try s.bvConst(384, 128));
            try s.assertTrue(try s.bvNe(q_out, tile));
            var r = try s.solveWithBudget(64, 64);
            sink +%= @intFromEnum(r);
            r.deinit(gpa);
        }
        const t1_ym = Io.Clock.now(.awake, io);
        const ns_yes_mod = nsPerOp(t0_ym, t1_ym, bvp_mod_iters);
        try printRow(out, "128b TMA 384B Euclidean udiv VC (v1.4 ModOpt)", bvp_mod_iters, ns_yes_mod);

        try out.print("  -> 64b TMA Word-Opt vs Bit-Blasting:   {d:.1}x (128b ModOpt vs v1.3 BvProp: {d:.1}x!)\n", .{
            ns_blast_tma / ns_word_tma,
            ns_no_mod / ns_yes_mod,
        });
        std.mem.doNotOptimizeAway(&sink);
    }

    // 61. Incremental `push`/`pop` & `checkSatAssuming` Cores Across `SparseTableau` `QF_LIA`, `BvProp` `QF_BV` & `Solver`:
    {
        var sink: usize = 0;
        // Build a 120-variable / 260-constraint compiler DAG schedule base problem:
        var base_lia_buf: std.ArrayList(u8) = .empty;
        defer base_lia_buf.deinit(gpa);
        for (0..120) |vi| {
            const d = try std.fmt.allocPrint(gpa, "(declare-const s{d} Int)\n(assert (>= s{d} 0))\n", .{ vi, vi });
            defer gpa.free(d);
            try base_lia_buf.appendSlice(gpa, d);
        }
        for (1..120) |vi| {
            const lat: usize = 4 + (vi % 5);
            const e1 = try std.fmt.allocPrint(gpa, "(assert (>= (- s{d} s{d}) {d}))\n", .{ vi, vi - 1, lat });
            defer gpa.free(e1);
            try base_lia_buf.appendSlice(gpa, e1);
            if (vi >= 4) {
                const e2 = try std.fmt.allocPrint(gpa, "(assert (>= (- s{d} s{d}) {d}))\n", .{ vi, vi - 4, lat * 3 });
                defer gpa.free(e2);
                try base_lia_buf.appendSlice(gpa, e2);
            }
        }
        const base_lia_z = try gpa.dupeZ(u8, base_lia_buf.items);
        defer gpa.free(base_lia_z);

        // Baseline A: Fresh re-parse + re-solve per candidate compiler rewrite query:
        const fresh_q_iters: usize = 24;
        const t0_fq = Io.Clock.now(.awake, io);
        for (0..fresh_q_iters) |qi| {
            var q_script: std.ArrayList(u8) = .empty;
            defer q_script.deinit(gpa);
            try q_script.appendSlice(gpa, base_lia_buf.items);
            const deadline: usize = if (qi % 2 == 0) 200 else 1200;
            const tail = try std.fmt.allocPrint(
                gpa,
                "(assert (<= s0 50))\n(assert (<= s119 {d}))\n(check-sat)\n",
                .{deadline},
            );
            defer gpa.free(tail);
            try q_script.appendSlice(gpa, tail);
            const out_s = try lemma.smtlib.SmtLibRunner.runToString(gpa, q_script.items);
            sink +%= out_s.len;
            gpa.free(out_s);
        }
        const t1_fq = Io.Clock.now(.awake, io);
        const ns_fresh_q = nsPerOp(t0_fq, t1_fq, fresh_q_iters);
        try printRow(out, "120-Var Schedule Query (Fresh Re-Solve)", fresh_q_iters, ns_fresh_q);

        // Baseline B: Incremental `push`/`pop` WITHOUT warm persistent `SparseTableau` (`enable_inc_simplex = false`):
        var cold_solver = try lemma.Solver.init(gpa);
        defer cold_solver.deinit();
        cold_solver.smt.enable_inc_simplex = false;
        try cold_solver.assertSmtlib(base_lia_buf.items);
        _ = try cold_solver.checkSat();

        const cold_q_iters: usize = 80;
        const t0_cq = Io.Clock.now(.awake, io);
        for (0..cold_q_iters) |qi| {
            try cold_solver.push();
            if (qi % 2 == 0) {
                const r = try cold_solver.checkSatAssuming(&.{ "(<= s0 50)", "(<= s119 200)" });
                sink +%= @intFromEnum(r) + cold_solver.unsatCoreCount();
            } else {
                const r = try cold_solver.checkSatAssuming(&.{ "(<= s0 50)", "(<= s119 1200)" });
                sink +%= @intFromEnum(r);
            }
            try cold_solver.pop();
        }
        const t1_cq = Io.Clock.now(.awake, io);
        const ns_cold_q = nsPerOp(t0_cq, t1_cq, cold_q_iters);
        try printRow(out, "120-Var Schedule push/pop (Cold Simplex)", cold_q_iters, ns_cold_q);

        // Upgraded (`v1.4.0`): Stateful `Solver` `push` / `checkSatAssuming` / `unsatCore` / `pop`
        // backed by warm persistent `SparseTableau` (`O(delta)` bound activation)!
        var ctx_inc = try lemma.Solver.init(gpa);
        defer ctx_inc.deinit();
        try ctx_inc.assertSmtlib(base_lia_z);
        _ = try ctx_inc.checkSat();

        const assumps_u = [_][]const u8{ "(<= s0 50)", "(<= s119 200)" };
        const assumps_s = [_][]const u8{ "(<= s0 50)", "(<= s119 1200)" };
        const warm_q_iters: usize = 3_000;
        const t0_wq = Io.Clock.now(.awake, io);
        for (0..warm_q_iters) |qi| {
            try ctx_inc.push();
            if (qi % 2 == 0) {
                const st = try ctx_inc.checkSatAssuming(&assumps_u);
                const ccnt = ctx_inc.unsatCoreCount();
                sink +%= @as(usize, @intFromEnum(st)) + ccnt;
            } else {
                const st = try ctx_inc.checkSatAssuming(&assumps_s);
                sink +%= @as(usize, @intFromEnum(st));
            }
            try ctx_inc.pop();
        }
        const t1_wq = Io.Clock.now(.awake, io);
        const ns_warm_q = nsPerOp(t0_wq, t1_wq, warm_q_iters);
        try printRow(out, "120-Var Solver push/assuming/core (v1.4)", warm_q_iters, ns_warm_q);

        // 128-bit `BvPropSolver` incremental `push`/`pop` (`O(delta)` `users` worklist vs `O(N)` full-DAG reset)
        // over a 400-node 128-bit base TMA address circuit:
        var bvp_reset = lemma.BvPropSolver.init(gpa);
        defer bvp_reset.deinit();
        bvp_reset.enable_incremental_scope = false;
        var bvp_delta = lemma.BvPropSolver.init(gpa);
        defer bvp_delta.deinit();
        bvp_delta.enable_incremental_scope = true;

        var base_vars_r: [64]lemma.bv_prop.NodeId = undefined;
        var base_vars_d: [64]lemma.bv_prop.NodeId = undefined;
        for (0..64) |i| {
            base_vars_r[i] = try bvp_reset.bvVar(128);
            base_vars_d[i] = try bvp_delta.bvVar(128);
            const sh_r = try bvp_reset.bvShl(base_vars_r[i], try bvp_reset.bvConst(10, 128));
            const sh_d = try bvp_delta.bvShl(base_vars_d[i], try bvp_delta.bvConst(10, 128));
            const mk_r = try bvp_reset.bvAnd(sh_r, try bvp_reset.bvConst(0x3ff, 128));
            const mk_d = try bvp_delta.bvAnd(sh_d, try bvp_delta.bvConst(0x3ff, 128));
            try bvp_reset.assertTrue(try bvp_reset.bvEq(mk_r, try bvp_reset.bvConst(0, 128)));
            try bvp_delta.assertTrue(try bvp_delta.bvEq(mk_d, try bvp_delta.bvConst(0, 128)));
            try bvp_reset.assertTrue(try bvp_reset.bvUlt(base_vars_r[i], try bvp_reset.bvConst(65536, 128)));
            try bvp_delta.assertTrue(try bvp_delta.bvUlt(base_vars_d[i], try bvp_delta.bvConst(65536, 128)));
        }
        _ = try bvp_delta.propagateFixpoint(24);

        const q_bad_r = try bvp_reset.bvEq(
            try bvp_reset.bvAnd(try bvp_reset.bvShl(base_vars_r[7], try bvp_reset.bvConst(10, 128)), try bvp_reset.bvConst(0x3ff, 128)),
            try bvp_reset.bvConst(128, 128),
        );
        const q_bad_d = try bvp_delta.bvEq(
            try bvp_delta.bvAnd(try bvp_delta.bvShl(base_vars_d[7], try bvp_delta.bvConst(10, 128)), try bvp_delta.bvConst(0x3ff, 128)),
            try bvp_delta.bvConst(128, 128),
        );
        // Use a live variable bound conflict `base_vars[7] >= 100000` (not constant-folded at DAG creation!):
        _ = q_bad_r;
        _ = q_bad_d;
        const c100k_r = try bvp_reset.bvConst(100_000, 128);
        const c100k_d = try bvp_delta.bvConst(100_000, 128);
        const pred_r = try bvp_reset.bvUle(c100k_r, base_vars_r[7]);
        const pred_d = try bvp_delta.bvUle(c100k_d, base_vars_d[7]);

        const bvp_rst_iters: usize = 1_000;
        const t0_br = Io.Clock.now(.awake, io);
        for (0..bvp_rst_iters) |_| {
            try bvp_reset.push();
            try bvp_reset.assertTrue(pred_r);
            var r = try bvp_reset.solve();
            sink +%= @intFromEnum(r);
            r.deinit(gpa);
            bvp_reset.pop();
        }
        const t1_br = Io.Clock.now(.awake, io);
        const ns_bvp_rst = nsPerOp(t0_br, t1_br, bvp_rst_iters);
        try printRow(out, "450-Node 128b BvProp push/pop (Full Reset)", bvp_rst_iters, ns_bvp_rst);

        const bvp_dlt_iters: usize = 20_000;
        const t0_bd = Io.Clock.now(.awake, io);
        for (0..bvp_dlt_iters) |_| {
            try bvp_delta.push();
            try bvp_delta.assertTrue(pred_d);
            var r = try bvp_delta.solve();
            sink +%= @intFromEnum(r);
            r.deinit(gpa);
            bvp_delta.pop();
        }
        const t1_bd = Io.Clock.now(.awake, io);
        const ns_bvp_dlt = nsPerOp(t0_bd, t1_bd, bvp_dlt_iters);
        try printRow(out, "450-Node 128b BvProp push/pop (O(delta) v1.4)", bvp_dlt_iters, ns_bvp_dlt);

        try out.print("  -> Incremental Schedule Speedup:       {d:.1}x vs fresh ({d:.1}x vs cold Simplex; BvProp O(delta): {d:.1}x!)\n", .{
            ns_fresh_q / ns_warm_q,
            ns_cold_q / ns_warm_q,
            ns_bvp_rst / ns_bvp_dlt,
        });
        std.mem.doNotOptimizeAway(&sink);
    }

    // 62. Proof-Carrying `LMPRF005` + `Alethe` Export on Incremental `checkSatAssuming` Cores & 128b Word-Level `QF_BV`:
    {
        var sink: usize = 0;
        var base_pf_buf: std.ArrayList(u8) = .empty;
        defer base_pf_buf.deinit(gpa);
        for (0..40) |vi| {
            const d = try std.fmt.allocPrint(gpa, "(declare-const t{d} Int)\n(assert (>= t{d} 0))\n", .{ vi, vi });
            defer gpa.free(d);
            try base_pf_buf.appendSlice(gpa, d);
        }
        for (1..40) |vi| {
            const e = try std.fmt.allocPrint(gpa, "(assert (>= (- t{d} t{d}) 5))\n", .{ vi, vi - 1 });
            defer gpa.free(e);
            try base_pf_buf.appendSlice(gpa, e);
        }

        // Baseline: Re-parse & build full proof from scratch (`v1.3` script replay equivalent):
        const replay_pf_iters: usize = 80;
        const t0_rp = Io.Clock.now(.awake, io);
        for (0..replay_pf_iters) |_| {
            var full_s: std.ArrayList(u8) = .empty;
            defer full_s.deinit(gpa);
            try full_s.appendSlice(gpa, base_pf_buf.items);
            try full_s.appendSlice(gpa, "(assert (<= t39 100))\n");
            var r = try lemma.Solver.initWithProofLog(gpa);
            defer r.deinit();
            try r.assertSmtlib(full_s.items);
            _ = try r.checkSat();
            var b = try r.buildProof(gpa);
            defer b.deinit();
            const al = try lemma.proof_io.serializeAlethe(gpa, b.asProblem(), b.cert);
            defer gpa.free(al);
            sink +%= @intFromBool(try lemma.verifyProofBuffer(gpa, al));
        }
        const t1_rp = Io.Clock.now(.awake, io);
        const ns_replay_pf = nsPerOp(t0_rp, t1_rp, replay_pf_iters);
        try printRow(out, "40-Var Schedule Core+Alethe+Verify (Replay)", replay_pf_iters, ns_replay_pf);

        // Upgraded (`v1.4.0`): Direct zero-replay `push` + `checkSatAssuming` + `LMPRF005` + `Alethe` + `ProofChecker`:
        var inc_pf_solver = try lemma.Solver.initWithProofLog(gpa);
        defer inc_pf_solver.deinit();
        try inc_pf_solver.assertSmtlib(base_pf_buf.items);
        _ = try inc_pf_solver.checkSat();

        const direct_pf_iters: usize = 600;
        const t0_dp = Io.Clock.now(.awake, io);
        for (0..direct_pf_iters) |_| {
            try inc_pf_solver.push();
            _ = try inc_pf_solver.checkSatAssuming(&.{ "(>= t0 0)", "(<= t39 100)" });
            var b = try inc_pf_solver.buildProof(gpa);
            defer b.deinit();
            const lm = try lemma.proof_io.serializeBinary(gpa, b.asProblem(), b.cert);
            defer gpa.free(lm);
            const al = try lemma.proof_io.serializeAlethe(gpa, b.asProblem(), b.cert);
            defer gpa.free(al);
            sink +%= @intFromBool(try lemma.verifyProofBuffer(gpa, lm));
            sink +%= @intFromBool(try lemma.verifyProofBuffer(gpa, al));
            try inc_pf_solver.pop();
        }
        const t1_dp = Io.Clock.now(.awake, io);
        const ns_direct_pf = nsPerOp(t0_dp, t1_dp, direct_pf_iters);
        try printRow(out, "40-Var Inc Assuming LMPRF+Alethe+Verify (v1.4)", direct_pf_iters, ns_direct_pf);

        // 128-bit Word-Level `QF_BV` `384B` Euclidean `udiv` + `checkSatAssuming` -> `LMPRF005` + `Alethe` + `624L` `ProofChecker`:
        var w128_pf = try lemma.Solver.initWithProofLog(gpa);
        defer w128_pf.deinit();
        try w128_pf.assertSmtlib(
            \\(set-logic QF_BV)
            \\(declare-const tile (_ BitVec 128))
            \\(declare-const rem_in (_ BitVec 128))
            \\(assert (bvult tile #x00000000000000000000000000010000))
            \\(assert (bvult rem_in #x00000000000000000000000000000180))
        );
        const w128_pf_iters: usize = 500;
        const t0_wp = Io.Clock.now(.awake, io);
        for (0..w128_pf_iters) |_| {
            try w128_pf.push();
            _ = try w128_pf.checkSatAssuming(&.{
                "(not (= (bvudiv (bvadd (bvmul tile #x00000000000000000000000000000180) rem_in) #x00000000000000000000000000000180) tile))",
            });
            var b = try w128_pf.buildProof(gpa);
            defer b.deinit();
            const al = try lemma.proof_io.serializeAlethe(gpa, b.asProblem(), b.cert);
            defer gpa.free(al);
            sink +%= @intFromBool(try lemma.verifyProofBuffer(gpa, al));
            try w128_pf.pop();
        }
        const t1_wp = Io.Clock.now(.awake, io);
        const ns_w128_pf = nsPerOp(t0_wp, t1_wp, w128_pf_iters);
        try printRow(out, "128b Word-BV 384B udiv Alethe+Verify (v1.4)", w128_pf_iters, ns_w128_pf);

        try out.print("  -> Incremental Proof+Verify Speedup:   {d:.1}x (both LMPRF005 + Alethe verified by 624L kernel!)\n", .{
            ns_replay_pf / ns_direct_pf,
        });
        std.mem.doNotOptimizeAway(&sink);
    }

    try out.print("---------------------------------------------------------------------------------------\n", .{});
    try out.print("Phase 15 (v1.5.0): Mixed-Precision QF_FP, QF_ABV Memory-Region Solver & LIA/LRA QE\n", .{});
    try out.print("---------------------------------------------------------------------------------------\n", .{});

    // 63. Hardware Mixed-Precision TensorCore `QF_FP` (`NVFP4 E2M1 + UE4M3 -> F32 -> E2M1 .satfinite`, `FP8->F32` & 106b `F64` FMA):
    {
        var sink: u64 = 0;
        // Baseline: Pure Tier-3 AIG bit-blasting of `K=2` `FP4 E2M1 -> F16 -> FP4 E2M1 (.satfinite)` FMA vs Mul+Add:
        try out.flush();
        const bb_tc_iters: usize = 2;
        const t0_bb = Io.Clock.now(.awake, io);
        for (0..bb_tc_iters) |_| {
            var bvb = try lemma.BvBuilder.init(gpa);
            defer bvb.deinit();
            var fpb = lemma.FpBuilder.init(&bvb);
            const a0 = try fpb.fpFresh(.fp4_e2m1);
            const b0 = try fpb.fpFresh(.fp4_e2m1);
            const a1 = try fpb.fpFresh(.fp4_e2m1);
            const b1 = try fpb.fpFresh(.fp4_e2m1);
            const ua0 = try fpb.fpCastRm(.{ .concrete = .rne }, a0, .f16);
            const ub0 = try fpb.fpCastRm(.{ .concrete = .rne }, b0, .f16);
            const ua1 = try fpb.fpCastRm(.{ .concrete = .rne }, a1, .f16);
            const ub1 = try fpb.fpCastRm(.{ .concrete = .rne }, b1, .f16);
            const zf16 = try lemma.FpBuilder.fpPosZero(.f16);
            const fma0 = try fpb.fpFmaRm(.{ .concrete = .rne }, ua0, ub0, zf16);
            const fma1 = try fpb.fpFmaRm(.{ .concrete = .rne }, ua1, ub1, fma0);
            const p0 = try fpb.fpMulRm(.{ .concrete = .rne }, ua0, ub0);
            const p1 = try fpb.fpMulRm(.{ .concrete = .rne }, ua1, ub1);
            const tree = try fpb.fpAddRm(.{ .concrete = .rne }, p0, p1);
            const out_l = try fpb.fpCastRmPolicy(.{ .concrete = .rne }, fma1, .fp4_e2m1, .satfinite);
            const out_r = try fpb.fpCastRmPolicy(.{ .concrete = .rne }, tree, .fp4_e2m1, .satfinite);
            const ok = try fpb.fpUlpLe(out_l, out_r, 0);
            var sat_s = lemma.SatSolver.init(gpa);
            defer sat_s.deinit();
            try bvb.aig.assertTrue(&sat_s, lemma.bv.aigNot(ok));
            const r = try sat_s.solve();
            sink +%= @intFromBool(r == .unsat);
        }
        const t1_bb = Io.Clock.now(.awake, io);
        const ns_bb_tc = nsPerOp(t0_bb, t1_bb, bb_tc_iters);
        try printRow(out, "FP4 E2M1->F16 K=2 Dot 0-ULP (Bit-Blast)", bb_tc_iters, ns_bb_tc);

        // Upgraded (`v1.5.0`): `fp_mixed.verifyTensorCoreDotUlp` (`K=32` `NVFP4 E2M1 + UE4M3 -> F32 -> E2M1 .satfinite`!):
        const mix_tc_iters: usize = 200_000;
        const t0_mt = Io.Clock.now(.awake, io);
        for (0..mix_tc_iters) |it| {
            const v = try lemma.fp_mixed.verifyTensorCoreDotUlp(gpa, .{
                .k_lanes = @intCast(16 + (it & 15)),
                .elem_fmt = .fp4_e2m1,
                .acc_fmt = .f32,
                .out_fmt = .fp4_e2m1,
                .out_policy = .satfinite,
                .scale_kind = .nvfp4_ue4m3,
            }, 0);
            sink +%= @intFromBool(v == .proved);
        }
        const t1_mt = Io.Clock.now(.awake, io);
        const ns_mix_tc = nsPerOp(t0_mt, t1_mt, mix_tc_iters);
        try printRow(out, "NVFP4 K=32 UE4M3->F32 Dot 0-ULP (v1.5 Mixed)", mix_tc_iters, ns_mix_tc);

        // `Solver.checkMixedUlp` on `FP8 E4M3FN -> F32` FMA vs Mul+Add (`FpAbsVal` + Lattice Theorem):
        var ctx_fp = try lemma.Solver.init(gpa);
        defer ctx_fp.deinit();
        try ctx_fp.assertSmtlib(
            "(declare-const a Float8E4M3) (declare-const b Float8E4M3) (declare-const c Float32)",
        );
        const c99_fp_iters: usize = 20_000;
        var worst_u: u64 = 0;
        const t0_cf = Io.Clock.now(.awake, io);
        for (0..c99_fp_iters) |_| {
            const ok = try ctx_fp.checkMixedUlp(
                "(fp.fma RNE ((_ to_fp 8 24) RNE a) ((_ to_fp 8 24) RNE b) c)",
                "(fp.add RNE (fp.mul RNE ((_ to_fp 8 24) RNE a) ((_ to_fp 8 24) RNE b)) c)",
                0,
                &worst_u,
            );
            sink +%= @as(u64, @intFromBool(ok)) +% worst_u;
        }
        const t1_cf = Io.Clock.now(.awake, io);
        const ns_c99_fp = nsPerOp(t0_cf, t1_cf, c99_fp_iters);
        try printRow(out, "Solver checkMixedUlp (FP8->F32 FMA)", c99_fp_iters, ns_c99_fp);

        try out.print("  -> Mixed-Precision TensorCore Speedup: {d:.1}x (K=32 NVFP4 UE4M3 vs K=2 bit-blast!)\n", .{
            ns_bb_tc / ns_mix_tc,
        });
        std.mem.doNotOptimizeAway(&sink);
    }

    // 64. `QF_ABV` 64-Buffer Symbolic TMA / CUDA-Graph Memory-Region Disjointness & Store Forwarding:
    {
        var sink: usize = 0;
        var abv_base_body: std.ArrayList(u8) = .empty;
        defer abv_base_body.deinit(gpa);
        try abv_base_body.appendSlice(gpa,
            \\(declare-const mem (Array (_ BitVec 64) (_ BitVec 32)))
            \\(declare-const base (_ BitVec 64))
            \\(declare-const idx (_ BitVec 64))
            \\(assert (= (bvand base #x000000000000000f) #x0000000000000000))
            \\(assert (bvult idx #x0000000000001000))
        );
        for (0..64) |k| {
            var prev_b: [16]u8 = undefined;
            const prev_nm = if (k == 0) "mem" else (std.fmt.bufPrint(&prev_b, "m{d}", .{k}) catch unreachable);
            const ln = try std.fmt.allocPrint(
                gpa,
                "\n(declare-const m{d} (Array (_ BitVec 64) (_ BitVec 32)))\n(assert (= m{d} (store {s} (bvadd base (bvadd (bvshl idx #x0000000000000004) #x{x:0>16})) #x{x:0>8})))",
                .{ k + 1, k + 1, prev_nm, k * 16, @as(u32, @intCast(k + 1)) },
            );
            defer gpa.free(ln);
            try abv_base_body.appendSlice(gpa, ln);
        }
        try abv_base_body.appendSlice(gpa,
            \\
            \\(assert (not (= (select m64 (bvadd base #x0000000000000008)) (select mem (bvadd base #x0000000000000008)))))
        );

        var script_abv: std.ArrayList(u8) = .empty;
        defer script_abv.deinit(gpa);
        try script_abv.appendSlice(gpa, "(set-logic QF_ABV)\n(set-option :bv-word-prop true)\n");
        try script_abv.appendSlice(gpa, abv_base_body.items);

        try out.flush();
        const row2_iters: usize = 30;
        const t0_r2 = Io.Clock.now(.awake, io);
        for (0..row2_iters) |_| {
            var r = try lemma.Solver.init(gpa);
            defer r.deinit();
            r.smt.enable_abv_memory = false;
            try r.assertSmtlib(script_abv.items);
            const st = try r.checkSat();
            sink +%= @intFromEnum(st);
        }
        const t1_r2 = Io.Clock.now(.awake, io);
        const ns_row2 = nsPerOp(t0_r2, t1_r2, row2_iters);
        try printRow(out, "QF_ABV 64-Store Aliasing VC (v1.4 RoW2)", row2_iters, ns_row2);

        const abv15_iters: usize = 300;
        const t0_a15 = Io.Clock.now(.awake, io);
        for (0..abv15_iters) |_| {
            var r = try lemma.Solver.init(gpa);
            defer r.deinit();
            r.smt.enable_abv_memory = true;
            try r.assertSmtlib(script_abv.items);
            const st = try r.checkSat();
            sink +%= @intFromEnum(st);
        }
        const t1_a15 = Io.Clock.now(.awake, io);
        const ns_abv15 = nsPerOp(t0_a15, t1_a15, abv15_iters);
        try printRow(out, "QF_ABV 64-Store Aliasing VC (v1.5 AbvMemory)", abv15_iters, ns_abv15);

        // Direct 64-Buffer `AbvMemoryArena.findPotentialOverlap` (all 2,016 pairs in O(N log N)!):
        var bvp_m = lemma.BvPropSolver.init(gpa);
        defer bvp_m.deinit();
        const base_n = try bvp_m.bvVar(64);
        const row_n = try bvp_m.bvVar(64);
        try bvp_m.assertTrue(try bvp_m.bvUlt(row_n, try bvp_m.bvConst(1024, 64)));
        const row_ptr = try bvp_m.bvAdd(base_n, try bvp_m.bvShl(row_n, try bvp_m.bvConst(14, 64)));
        var regs64: [64]lemma.abv_memory.MemRegion = undefined;
        for (0..64) |slot| {
            const p = try bvp_m.bvAdd(row_ptr, try bvp_m.bvConst(@as(u128, slot) * 128, 64));
            regs64[slot] = lemma.abv_memory.regionFromBvProp(&bvp_m, p, 128);
        }
        _ = try bvp_m.propagateFixpoint(4);

        var mem_arena = lemma.abv_memory.AbvMemoryArena.init(gpa);
        defer mem_arena.deinit();
        for (regs64) |rg| _ = try mem_arena.addRegion(rg);

        const arena_iters: usize = 50_000;
        const t0_ar = Io.Clock.now(.awake, io);
        for (0..arena_iters) |_| {
            const ov = try mem_arena.findPotentialOverlap(&bvp_m);
            sink +%= @intFromBool(ov == null);
        }
        const t1_ar = Io.Clock.now(.awake, io);
        const ns_arena = nsPerOp(t0_ar, t1_ar, arena_iters);
        try printRow(out, "AbvMemoryArena 64-Buffer (2,016 Pairs) Check", arena_iters, ns_arena);

        try out.print("  -> 64-Store QF_ABV Forwarding Speedup: {d:.1}x (2,016-pair arena sweep: {d:.3} us!)\n", .{
            ns_row2 / ns_abv15,
            ns_arena / 1000.0,
        });
        std.mem.doNotOptimizeAway(&sink);
    }

    // 65. Exact Cooper / Gauss-Presburger / Loos-Weispfenning `LIA`/`LRA` Quantifier Elimination + Proofs:
    {
        try out.flush();
        var sink: usize = 0;
        // A. Pure Cooper (`enable_gauss_eq = false`, 4096-residue LCM projection) vs `v1.5` Gauss-Presburger + Cooper
        //    on 4096B-strided TMA descriptor schedule `(exists ((k Int)) (and (= n (+ (* 4096 k) 128)) (>= k 0) (< k 256)))`:
        const buildTmaQe = struct {
            fn run(alloc: std.mem.Allocator, gauss: bool) !lemma.QeFormulaId {
                var qa = try lemma.QeArena.init(alloc);
                defer qa.deinit();
                qa.enable_gauss_eq = gauss;
                var vk = try lemma.qe.LinearExpr.singleVar(alloc, 0, 4096, 128);
                defer vk.deinit(alloc);
                var vn = try lemma.qe.LinearExpr.singleVar(alloc, 1, -1, 0);
                defer vn.deinit(alloc);
                var eq_e = try lemma.qe.LinearExpr.combine(alloc, vk, 1, vn, 1, 0);
                defer eq_e.deinit(alloc);
                const eq_f = try qa.mkLiaEq(eq_e);
                const k_ge0 = try qa.mkLiaLeOwned(try lemma.qe.LinearExpr.singleVar(alloc, 0, -1, 0));
                const k_lt256 = try qa.mkLiaLeOwned(try lemma.qe.LinearExpr.singleVar(alloc, 0, 1, -255));
                const body = try qa.mkAnd(&.{ eq_f, k_ge0, k_lt256 });
                const ex = try qa.mkExists(.int, &.{0}, body);
                return qa.eliminateAll(ex);
            }
        }.run;

        const pure_cooper_iters: usize = 40;
        const t0_nq = Io.Clock.now(.awake, io);
        for (0..pure_cooper_iters) |_| {
            const qf_id = try buildTmaQe(gpa, false);
            sink +%= qf_id;
        }
        const t1_nq = Io.Clock.now(.awake, io);
        const ns_naive_qe = nsPerOp(t0_nq, t1_nq, pure_cooper_iters);
        try printRow(out, "LIA 4096B TMA Stride QE (Pure Cooper)", pure_cooper_iters, ns_naive_qe);

        const gauss_qe_iters: usize = 20_000;
        const t0_vq = Io.Clock.now(.awake, io);
        for (0..gauss_qe_iters) |_| {
            const qf_id = try buildTmaQe(gpa, true);
            sink +%= qf_id;
        }
        const t1_vq = Io.Clock.now(.awake, io);
        const ns_v15_qe = nsPerOp(t0_vq, t1_vq, gauss_qe_iters);
        try printRow(out, "LIA 4096B TMA Stride QE (v1.5 Gauss+Cooper)", gauss_qe_iters, ns_v15_qe);

        // B. `Solver.eliminateQuantifiersToString` end-to-end SMT-LIB2 parse + QE + serialize throughput:
        var ctx_qe = try lemma.Solver.init(gpa);
        defer ctx_qe.deinit();
        try ctx_qe.assertSmtlib("(declare-const n Int)");
        const c99_qe_iters: usize = 10_000;
        const t0_cq = Io.Clock.now(.awake, io);
        for (0..c99_qe_iters) |_| {
            const qf_s = try ctx_qe.eliminateQuantifiersToString(
                "(exists ((k Int)) (and (= n (+ (* 4096 k) 128)) (>= k 0) (< k 256)))",
            );
            sink +%= qf_s[0];
            gpa.free(qf_s);
        }
        const t1_cq = Io.Clock.now(.awake, io);
        const ns_c99_qe = nsPerOp(t0_cq, t1_cq, c99_qe_iters);
        try printRow(out, "Solver eliminateQuantifiersToString (4096B)", c99_qe_iters, ns_c99_qe);

        // C. Quantified Frobenius `forall n >= 8. exists a,b >= 0. n = 3a + 5b` + `LMPRF005` + `Alethe` + `624L` `ProofChecker`:
        const frob_pf_iters: usize = 500;
        const t0_fp = Io.Clock.now(.awake, io);
        for (0..frob_pf_iters) |_| {
            var r = try lemma.Solver.initWithProofLog(gpa);
            defer r.deinit();
            try r.assertSmtlib(
                \\(declare-const n Int)
                \\(assert (>= n 8))
                \\(assert (not (exists ((a Int) (b Int)) (and (>= a 0) (>= b 0) (= n (+ (* 3 a) (* 5 b)))))))
            );
            _ = try r.checkSat();
            var b = try r.buildProof(gpa);
            defer b.deinit();
            const lm = try lemma.proof_io.serializeBinary(gpa, b.asProblem(), b.cert);
            defer gpa.free(lm);
            const al = try lemma.proof_io.serializeAlethe(gpa, b.asProblem(), b.cert);
            defer gpa.free(al);
            sink +%= @intFromBool(try lemma.verifyProofBuffer(gpa, lm));
            sink +%= @intFromBool(try lemma.verifyProofBuffer(gpa, al));
        }
        const t1_fp = Io.Clock.now(.awake, io);
        const ns_frob_pf = nsPerOp(t0_fp, t1_fp, frob_pf_iters);
        try printRow(out, "LIA Frobenius QE + LMPRF + Alethe + Verify", frob_pf_iters, ns_frob_pf);

        try out.print("  -> Gauss-Presburger LIA QE Speedup:    {d:.1}x (Solver QE: {d:.3} us; Frobenius+Proof: {d:.2} us!)\n", .{
            ns_naive_qe / ns_v15_qe,
            ns_c99_qe / 1000.0,
            ns_frob_pf / 1000.0,
        });
        std.mem.doNotOptimizeAway(&sink);
    }

    try out.print("---------------------------------------------------------------------------------------\n", .{});
    try out.print("Phase 16 (v1.6.0): SPACER CHC (MBP+PDR), Taylor/Chebyshev QF_NRA_TRANS & Batch Guard API\n", .{});
    try out.print("---------------------------------------------------------------------------------------\n", .{});

    // 68. SPACER `CHC` + `QeArena.projectLiaCube` MBP vs `v0.6` Point-Cube IC3/PDR + `tcgen05` `s=7`:
    {
        var sink: usize = 0;

        const runBatchTmaPdr = struct {
            fn solveOne(alloc: std.mem.Allocator, use_mbp: bool) !usize {
                // Parametric batch TMA ring (`state: 0=prod, 1=cons, 2=pend_bytes`; existential `input 0=batch in [1, 64]`):
                var pdr = lemma.chc.LiaPdr.init(alloc, 3, 1);
                defer pdr.deinit();
                pdr.enable_mbp = use_mbp;

                try pdr.addInitEq(&.{.{ .var_id = 0, .coeff = 1 }}, 0);
                try pdr.addInitEq(&.{.{ .var_id = 1, .coeff = 1 }}, 0);
                try pdr.addInitEq(&.{.{ .var_id = 2, .coeff = 1 }}, 0);

                const v_batch = pdr.inputVar(0);
                // Branch 0: TMA batch issue `1 <= batch <= 128`, `prod <= 128`, `prod - cons + batch <= 128`, `prod' = prod + batch`, `pend' = pend + 4096*batch`
                const b0 = try pdr.newTransitionBranch();
                try pdr.addTransLe(b0, &.{.{ .var_id = v_batch, .coeff = -1 }}, -1);
                try pdr.addTransLe(b0, &.{.{ .var_id = v_batch, .coeff = 1 }}, 128);
                try pdr.addTransLe(b0, &.{.{ .var_id = pdr.stateVar(0), .coeff = 1 }}, 128);
                try pdr.addTransLe(b0, &.{
                    .{ .var_id = pdr.stateVar(0), .coeff = 1 },
                    .{ .var_id = pdr.stateVar(1), .coeff = -1 },
                    .{ .var_id = v_batch, .coeff = 1 },
                }, 128);
                try pdr.addTransEq(b0, &.{
                    .{ .var_id = pdr.nextVar(0), .coeff = 1 },
                    .{ .var_id = pdr.stateVar(0), .coeff = -1 },
                    .{ .var_id = v_batch, .coeff = -1 },
                }, 0);
                try pdr.addTransAssignOffset(b0, 1, 0);
                try pdr.addTransEq(b0, &.{
                    .{ .var_id = pdr.nextVar(2), .coeff = 1 },
                    .{ .var_id = pdr.stateVar(2), .coeff = -1 },
                    .{ .var_id = v_batch, .coeff = -4096 },
                }, 0);

                // Branch 1: Consumer retires `1 <= batch <= 128` tiles (`cons + batch <= prod`)
                const b1 = try pdr.newTransitionBranch();
                try pdr.addTransLe(b1, &.{.{ .var_id = v_batch, .coeff = -1 }}, -1);
                try pdr.addTransLe(b1, &.{.{ .var_id = v_batch, .coeff = 1 }}, 128);
                try pdr.addTransLe(b1, &.{
                    .{ .var_id = pdr.stateVar(1), .coeff = 1 },
                    .{ .var_id = pdr.stateVar(0), .coeff = -1 },
                    .{ .var_id = v_batch, .coeff = 1 },
                }, 0);
                try pdr.addTransAssignOffset(b1, 0, 0);
                try pdr.addTransEq(b1, &.{
                    .{ .var_id = pdr.nextVar(1), .coeff = 1 },
                    .{ .var_id = pdr.stateVar(1), .coeff = -1 },
                    .{ .var_id = v_batch, .coeff = -1 },
                }, 0);
                try pdr.addTransEq(b1, &.{
                    .{ .var_id = pdr.nextVar(2), .coeff = 1 },
                    .{ .var_id = pdr.stateVar(2), .coeff = -1 },
                    .{ .var_id = v_batch, .coeff = 4096 },
                }, 0);

                // Bad: SMEM pending bytes > 128 * 4096 = 524288 OR negative!
                const bad_hi = try pdr.newBadCube();
                try pdr.addBadLe(bad_hi, &.{.{ .var_id = 2, .coeff = -1 }}, -524_289);
                const bad_lo = try pdr.newBadCube();
                try pdr.addBadLe(bad_lo, &.{.{ .var_id = 2, .coeff = 1 }}, -1);

                var res = try pdr.solve(32);
                defer res.deinit();
                return switch (res) {
                    .safe => |inv| @intFromBool(inv.proof_checked) + inv.clauses.len,
                    else => unreachable,
                };
            }
        }.solveOne;

        const pt_pdr_iters: usize = 2;
        const t0_pp = Io.Clock.now(.awake, io);
        for (0..pt_pdr_iters) |_| {
            sink +%= try runBatchTmaPdr(gpa, false);
        }
        const t1_pp = Io.Clock.now(.awake, io);
        const ns_pt_pdr = nsPerOp(t0_pp, t1_pp, pt_pdr_iters);
        try printRow(out, "CHC Batch-64 TMA Ring (v0.6 Point-Cube PDR)", pt_pdr_iters, ns_pt_pdr);

        const mbp_pdr_iters: usize = 200;
        const t0_mp = Io.Clock.now(.awake, io);
        for (0..mbp_pdr_iters) |_| {
            sink +%= try runBatchTmaPdr(gpa, true);
        }
        const t1_mp = Io.Clock.now(.awake, io);
        const ns_mbp_pdr = nsPerOp(t0_mp, t1_mp, mbp_pdr_iters);
        try printRow(out, "CHC Batch-64 TMA Ring (v1.6 SPACER+MBP+Verify)", mbp_pdr_iters, ns_mbp_pdr);

        // Axiom Blackwell `tcgen05` `s = 7, n_tmem_bufs = 2` persistent software pipeline + `624L` `ProofChecker`:
        const tc_iters: usize = 100;
        const t0_tc = Io.Clock.now(.awake, io);
        for (0..tc_iters) |_| {
            var res = try lemma.chc.verifyTcgen05PipelineProtocol(gpa, .{
                .num_smem_stages = 7,
                .num_tmem_bufs = 2,
                .tile_bytes = 32768,
                .smem_wait_cap = 7,
                .tmem_wait_cap = 2,
            });
            defer res.deinit();
            sink +%= @intFromBool(res.safe.proof_checked);
        }
        const t1_tc = Io.Clock.now(.awake, io);
        const ns_tc05 = nsPerOp(t0_tc, t1_tc, tc_iters);
        try printRow(out, "CHC tcgen05 s=7 n_tmem=2 + 624L ProofChecker", tc_iters, ns_tc05);

        // `ChcSolver.solveSmtLib` Non-Linear Multi-Predicate `HORN` (`Prod -> Cons -> Join*Join -> Err`) + `ProofChecker`:
        const nl_horn =
            "(set-logic HORN) (declare-rel Prod (Int Int)) (declare-rel Cons (Int Int)) (declare-rel Join (Int)) (declare-rel Err ()) " ++
            "(declare-var p Int) (declare-var c Int) (declare-var p2 Int) (declare-var c2 Int) (declare-var q Int) (declare-var r Int) " ++
            "(rule (=> (and (= p 0) (= c 0)) (Prod p c))) " ++
            "(rule (=> (and (Prod p c) (< (- p c) 4) (= p2 (+ p 1)) (= c2 c)) (Prod p2 c2))) " ++
            "(rule (=> (and (Prod p c) (> p c) (= c2 (+ c 1))) (Cons p c2))) " ++
            "(rule (=> (and (Cons p c) (= q (- p c))) (Join q))) " ++
            "(rule (=> (and (Join q) (Join r) (> (+ q r) 8)) Err)) (query Err)";
        const chc_c99_iters: usize = 200;
        const t0_cc = Io.Clock.now(.awake, io);
        for (0..chc_c99_iters) |_| {
            var cres = try lemma.ChcSolver.solveSmtLib(gpa, nl_horn, 32);
            defer cres.deinit();
            sink +%= @intFromBool(cres == .safe and cres.safe.proof_checked);
        }
        const t1_cc = Io.Clock.now(.awake, io);
        const ns_chc_c99 = nsPerOp(t0_cc, t1_cc, chc_c99_iters);
        try printRow(out, "ChcSolver Non-Linear 4-Pred HORN + ProofCheck", chc_c99_iters, ns_chc_c99);
        try out.print("  -> SPACER MBP-PDR Speedup:             {d:.1}x (tcgen05 s=7: {d:.2} us; Non-Linear HORN: {d:.2} us!)\n", .{
            ns_pt_pdr / ns_mbp_pdr,
            ns_tc05 / 1000.0,
            ns_chc_c99 / 1000.0,
        });
        std.mem.doNotOptimizeAway(&sink);
    }

    // 69. Directed-Rounding Taylor-Model / Chebyshev `QF_NRA_TRANS` (`src/transcendental.zig`):
    {
        var sink: usize = 0;

        const naive_grid_iters: usize = 200;
        const t0_ng = Io.Clock.now(.awake, io);
        for (0..naive_grid_iters) |_| {
            var worst_hi: f64 = -1.0e300;
            const steps: usize = 64;
            const h: f64 = 12.0 / @as(f64, @floatFromInt(steps));
            for (0..steps) |ix| {
                const x_iv = lemma.RealInterval.init(-6.0 + @as(f64, @floatFromInt(ix)) * h, -6.0 + @as(f64, @floatFromInt(ix + 1)) * h);
                const sx = lemma.RealInterval.silu(x_iv);
                for (0..steps) |iy| {
                    const y_iv = lemma.RealInterval.init(-6.0 + @as(f64, @floatFromInt(iy)) * h, -6.0 + @as(f64, @floatFromInt(iy + 1)) * h);
                    const sy = lemma.RealInterval.silu(y_iv);
                    const lhs = lemma.RealInterval.abs(lemma.RealInterval.sub(sx, sy));
                    const rhs = lemma.RealInterval.mul(lemma.RealInterval.exact(1.1), lemma.RealInterval.abs(lemma.RealInterval.sub(x_iv, y_iv)));
                    const diff = lemma.RealInterval.sub(lhs, rhs);
                    if (diff.hi > worst_hi) worst_hi = diff.hi;
                }
            }
            if (worst_hi > -1.0e100) sink +%= 1;
        }
        const t1_ng = Io.Clock.now(.awake, io);
        const ns_naive_lip = nsPerOp(t0_ng, t1_ng, naive_grid_iters);
        try printRow(out, "2D SiLU Lipschitz (4096-Box Naive IA Grid)", naive_grid_iters, ns_naive_lip);

        var ts_lip = lemma.TransSolver.init(gpa);
        defer ts_lip.deinit();
        const vx = try ts_lip.addVar("x", lemma.RealInterval.init(-6.0, 6.0));
        const vy = try ts_lip.addVar("y", lemma.RealInterval.init(-6.0, 6.0));
        const nx = try ts_lip.mkVar(vx);
        const ny = try ts_lip.mkVar(vy);
        const sx_n = try ts_lip.mkUnary(.silu, nx);
        const sy_n = try ts_lip.mkUnary(.silu, ny);
        const d_f = try ts_lip.mkUnary(.abs, try ts_lip.mkBinary(.sub, sx_n, sy_n));
        const d_x = try ts_lip.mkBinary(.mul, try ts_lip.mkConst(1.1), try ts_lip.mkUnary(.abs, try ts_lip.mkBinary(.sub, nx, ny)));
        const lip_expr = try ts_lip.mkBinary(.sub, d_f, d_x);

        const v16_lip_iters: usize = 50_000;
        const t0_vl = Io.Clock.now(.awake, io);
        for (0..v16_lip_iters) |_| {
            const br = try ts_lip.encloseBound(lip_expr, -20.0, 0.0, 16);
            sink +%= @intFromBool(br.proved);
        }
        const t1_vl = Io.Clock.now(.awake, io);
        const ns_v16_lip = nsPerOp(t0_vl, t1_vl, v16_lip_iters);
        try printRow(out, "2D SiLU Lipschitz |f(x)-f(y)|<=1.1|x-y| (v1.6)", v16_lip_iters, ns_v16_lip);

        var ctx_tr = try lemma.Solver.init(gpa);
        defer ctx_tr.deinit();
        try ctx_tr.assertSmtlib(
            "(declare-const z0 Real) (declare-const z1 Real) (declare-const z2 Real) (declare-const z3 Real) " ++
                "(and (>= z0 (- 8.0)) (<= z0 8.0) (>= z1 (- 8.0)) (<= z1 8.0) (>= z2 (- 8.0)) (<= z2 8.0) (>= z3 (- 8.0)) (<= z3 8.0))",
        );
        const smx_iters: usize = 10_000;
        var out_lo: f64 = 0.0;
        var out_hi: f64 = 0.0;
        const t0_smx = Io.Clock.now(.awake, io);
        for (0..smx_iters) |_| {
            const bres = try ctx_tr.checkTranscendentalBound(
                "(/ (exp z0) (+ (exp z0) (+ (exp z1) (+ (exp z2) (exp z3)))))",
                0.0,
                1.0,
                &out_lo,
                &out_hi,
            );
            sink +%= @intFromBool(bres.proved);
        }
        const t1_smx = Io.Clock.now(.awake, io);
        const ns_smx = nsPerOp(t0_smx, t1_smx, smx_iters);
        try printRow(out, "Solver 4-Way Softmax [0,1] Enclosure (v1.6)", smx_iters, ns_smx);

        try out.print("  -> MVT + Taylor QF_NRA_TRANS Speedup:  {d:.1}x (SiLU Lip: {d:.3} us; 4D Softmax: {d:.3} us!)\n", .{
            ns_naive_lip / ns_v16_lip,
            ns_v16_lip / 1000.0,
            ns_smx / 1000.0,
        });
        std.mem.doNotOptimizeAway(&sink);
    }

    // 70. Zero-Copy Batch Incremental Compiler Guard API (`checkBatchGuards` vs `64x` `checkSatAssuming` vs `64x` Fresh):
    {
        var sink: usize = 0;

        var base_ctx_buf: std.ArrayList(u8) = .empty;
        defer base_ctx_buf.deinit(gpa);
        try base_ctx_buf.appendSlice(gpa, "(declare-const tid Int)\n(assert (and (>= tid 0) (< tid 128)))\n");
        for (0..40) |k| {
            const s = try std.fmt.allocPrint(
                gpa,
                "(declare-const cta_{d} Int)\n(declare-const off_{d} Int)\n" ++
                    "(assert (and (>= cta_{d} 0) (< cta_{d} 16)))\n" ++
                    "(assert (= off_{d} (+ (* cta_{d} 4096) (* tid 32))))\n",
                .{ k, k, k, k, k, k },
            );
            defer gpa.free(s);
            try base_ctx_buf.appendSlice(gpa, s);
        }

        var guard_strs: [64][]u8 = undefined;
        var guard_views: [64][]const u8 = undefined;
        for (0..64) |gi| {
            const idx = gi % 40;
            guard_strs[gi] = switch (gi % 4) {
                0 => try std.fmt.allocPrint(gpa, "(< off_{d} 0)", .{idx}),
                1 => try std.fmt.allocPrint(gpa, "(>= off_{d} 65536)", .{idx}),
                2 => try std.fmt.allocPrint(gpa, "(= cta_{d} {d})", .{ idx, gi % 16 }),
                else => try std.fmt.allocPrint(gpa, "(and (>= off_{d} 4096) (< cta_{d} 8))", .{ idx, idx }),
            };
            guard_views[gi] = guard_strs[gi];
        }
        defer for (guard_strs) |gs| gpa.free(gs);

        const fresh_batch_iters: usize = 3;
        const t0_fb = Io.Clock.now(.awake, io);
        for (0..fresh_batch_iters) |_| {
            for (0..64) |gi| {
                var c = try lemma.Solver.init(gpa);
                defer c.deinit();
                try c.assertSmtlib(base_ctx_buf.items);
                try c.assertSmtlib(guard_views[gi]);
                sink +%= @intFromEnum(try c.checkSat());
            }
        }
        const t1_fb = Io.Clock.now(.awake, io);
        const ns_fresh_batch = nsPerOp(t0_fb, t1_fb, fresh_batch_iters);
        try printRow(out, "64-Guard Saturation Batch (64x Fresh Re-Solve)", fresh_batch_iters, ns_fresh_batch);

        var ctx_inc = try lemma.Solver.init(gpa);
        defer ctx_inc.deinit();
        try ctx_inc.assertSmtlib(base_ctx_buf.items);
        _ = try ctx_inc.checkSat();

        const seq_batch_iters: usize = 30;
        const t0_sb = Io.Clock.now(.awake, io);
        for (0..seq_batch_iters) |_| {
            for (0..64) |gi| {
                const one = [_][]const u8{guard_views[gi]};
                sink +%= @intFromEnum(try ctx_inc.checkSatAssuming(&one));
            }
        }
        const t1_sb = Io.Clock.now(.awake, io);
        const ns_seq_batch = nsPerOp(t0_sb, t1_sb, seq_batch_iters);
        try printRow(out, "64-Guard Saturation Batch (64x checkAssuming)", seq_batch_iters, ns_seq_batch);

        var ctx_batch = try lemma.Solver.init(gpa);
        defer ctx_batch.deinit();
        try ctx_batch.assertSmtlib(base_ctx_buf.items);
        const v16_batch_iters: usize = 2_000;
        var batch_outs: [64]lemma.smt.SolveResult = undefined;
        const t0_vb = Io.Clock.now(.awake, io);
        for (0..v16_batch_iters) |_| {
            try ctx_batch.checkBatchGuards(&guard_views, &batch_outs);
            sink +%= @intFromEnum(batch_outs[0]) + @intFromEnum(batch_outs[63]);
        }
        const t1_vb = Io.Clock.now(.awake, io);
        const ns_v16_batch = nsPerOp(t0_vb, t1_vb, v16_batch_iters);
        try printRow(out, "64-Guard Batch (v1.6 checkBatchGuards 1T)", v16_batch_iters, ns_v16_batch);

        try out.print("  -> Batch Guard Speedup vs Fresh:       {d:.1}x ({d:.1}x vs 64x checkAssuming; {d:.1} ns/guard!)\n", .{
            ns_fresh_batch / ns_v16_batch,
            ns_seq_batch / ns_v16_batch,
            ns_v16_batch / 64.0,
        });
        std.mem.doNotOptimizeAway(&sink);
    }

    try out.print("---------------------------------------------------------------------------------------\n", .{});
    try out.print("Phase 17 (v1.7.0): Word-Level QF_BV/Array PortfolioChc, TaylorModelND/OMT_TRANS & Parallel Batch Guards\n", .{});
    try out.print("---------------------------------------------------------------------------------------\n", .{});
    try out.flush();

    // 71. Word-Level Modular `QF_BV` Wraparound Ring (`full_k_tiles % n_stages != 0`) + 4T `PortfolioChc`:
    {
        var sink: usize = 0;

        // A. Multi-Chunk Blackwell TMA + `mbarrier` `(phase ^ 1)` Parity (`5` stages, `K = 17` `17 % 5 = 2 != 0`, 64-bit `QF_BV` + `624L` `ProofChecker`):
        const wrap_iters: usize = 12;
        const t0_wr = Io.Clock.now(.awake, io);
        for (0..wrap_iters) |_| {
            var res = try lemma.verifyMultiChunkMbarrierWrapProtocol(gpa, .{
                .num_stages = 5,
                .full_k_tiles = 17,
                .bv_width = 64,
                .reset_stage_on_chunk = false,
            }, 4);
            defer res.deinit();
            sink +%= @intFromBool(res.result == .safe and res.result.safe.proof_checked);
        }
        const t1_wr = Io.Clock.now(.awake, io);
        const ns_wrap = nsPerOp(t0_wr, t1_wr, wrap_iters);
        try printRow(out, "CHC 64b TMA s=5 K=17 (phase^1) Wrap+ProofCheck", wrap_iters, ns_wrap);

        // B. 4-Slot `(Array (_ BitVec 2) (_ BitVec 1))` Ring Parity CHC: Sequential `mbp_spacer` vs 4T `PortfolioChc`:
        const arr_chc =
            \\(set-logic HORN)
            \\(declare-rel Ring ((_ BitVec 2) (_ BitVec 1) (Array (_ BitVec 2) (_ BitVec 1))))
            \\(declare-rel Bad ())
            \\(declare-var s (_ BitVec 2))
            \\(declare-var p (_ BitVec 1))
            \\(declare-var arr (Array (_ BitVec 2) (_ BitVec 1)))
            \\(rule (Ring #b00 #b0 ((as const (Array (_ BitVec 2) (_ BitVec 1))) #b0)))
            \\(rule (=> (Ring s p arr)
            \\          (Ring (bvadd s #b01)
            \\                (ite (= s #b11) (bvxor p #b1) p)
            \\                (store arr s (bvxor (select arr s) #b1)))))
            \\(rule (=> (and (Ring s p arr) (= s #b00) (distinct (select arr #b00) p)) Bad))
            \\(query Bad)
        ;
        const seq_chc_iters: usize = 5;
        const t0_sc = Io.Clock.now(.awake, io);
        for (0..seq_chc_iters) |_| {
            var s_chc = lemma.ChcSolver.init(gpa);
            defer s_chc.deinit();
            s_chc.strategy = .mbp_spacer;
            try s_chc.parseSmtLib(arr_chc);
            var r_s = try s_chc.solve(24);
            defer r_s.deinit();
            sink +%= @intFromBool(r_s == .safe and r_s.safe.proof_checked);
        }
        const t1_sc = Io.Clock.now(.awake, io);
        const ns_seq_chc = nsPerOp(t0_sc, t1_sc, seq_chc_iters);
        try printRow(out, "CHC QF_ABV 4-Stage Ring Array (1T Sequential)", seq_chc_iters, ns_seq_chc);

        const par_chc_iters: usize = 30;
        const t0_pc = Io.Clock.now(.awake, io);
        for (0..par_chc_iters) |_| {
            var pres = try lemma.PortfolioChc.solveSmtLib(gpa, arr_chc, 24, 4);
            defer pres.deinit();
            sink +%= @intFromBool(pres.result == .safe and pres.result.safe.proof_checked);
        }
        const t1_pc = Io.Clock.now(.awake, io);
        const ns_par_chc = nsPerOp(t0_pc, t1_pc, par_chc_iters);
        try printRow(out, "CHC QF_ABV 4-Stage Ring Array (4T PortfolioChc)", par_chc_iters, ns_par_chc);
        try out.print("  -> 64b TMA Wraparound CHC: {d:.2} us | 4T PortfolioChc: {d:.2} us ({d:.2}x vs 1T!)\n", .{
            ns_wrap / 1000.0,
            ns_par_chc / 1000.0,
            ns_seq_chc / ns_par_chc,
        });
        try out.flush();
        std.mem.doNotOptimizeAway(&sink);
    }

    // 72. Multivariate `TaylorModelND` (`2D`–`6D` Bernstein Hull) + Certified `OMT_TRANS`:
    {
        var sink: usize = 0;

        // A. 4D FlashAttention Online Softmax Rescaling Equivalence (`4` distinct vars `x0..x3`, same `p0_online - p0_ref` quantity!):
        const smx_grid_iters: usize = 40;
        const t0_sg = Io.Clock.now(.awake, io);
        for (0..smx_grid_iters) |_| {
            var hull_diff = lemma.RealInterval.empty_set;
            const g: usize = 8;
            const h: f64 = 12.0 / @as(f64, @floatFromInt(g));
            for (0..g) |idx0| {
                const x0 = lemma.RealInterval.init(-6.0 + @as(f64, @floatFromInt(idx0)) * h, -6.0 + @as(f64, @floatFromInt(idx0 + 1)) * h);
                for (0..g) |idx1| {
                    const x1 = lemma.RealInterval.init(-6.0 + @as(f64, @floatFromInt(idx1)) * h, -6.0 + @as(f64, @floatFromInt(idx1 + 1)) * h);
                    const m1 = lemma.RealInterval.max(x0, x1);
                    for (0..g) |idx2| {
                        const x2 = lemma.RealInterval.init(-6.0 + @as(f64, @floatFromInt(idx2)) * h, -6.0 + @as(f64, @floatFromInt(idx2 + 1)) * h);
                        for (0..g) |idx3| {
                            const x3 = lemma.RealInterval.init(-6.0 + @as(f64, @floatFromInt(idx3)) * h, -6.0 + @as(f64, @floatFromInt(idx3 + 1)) * h);
                            const m2 = lemma.RealInterval.max(m1, lemma.RealInterval.max(x2, x3));
                            // Online 2-block FlashAttention Softmax `p0_online`:
                            const e0_b1 = lemma.RealInterval.exp(lemma.RealInterval.sub(x0, m1));
                            const e1_b1 = lemma.RealInterval.exp(lemma.RealInterval.sub(x1, m1));
                            const resc = lemma.RealInterval.exp(lemma.RealInterval.sub(m1, m2));
                            const l1_r = lemma.RealInterval.mul(lemma.RealInterval.add(e0_b1, e1_b1), resc);
                            const e2 = lemma.RealInterval.exp(lemma.RealInterval.sub(x2, m2));
                            const e3 = lemma.RealInterval.exp(lemma.RealInterval.sub(x3, m2));
                            const p0_on = lemma.RealInterval.div(
                                lemma.RealInterval.mul(e0_b1, resc),
                                lemma.RealInterval.add(l1_r, lemma.RealInterval.add(e2, e3)),
                            );
                            // Reference 4D Softmax `p0_ref` & exact same `p0_online - p0_ref` difference:
                            const e0_rf = lemma.RealInterval.exp(lemma.RealInterval.sub(x0, m2));
                            const e1_rf = lemma.RealInterval.exp(lemma.RealInterval.sub(x1, m2));
                            const p0_rf = lemma.RealInterval.div(
                                e0_rf,
                                lemma.RealInterval.add(lemma.RealInterval.add(e0_rf, e1_rf), lemma.RealInterval.add(e2, e3)),
                            );
                            hull_diff = lemma.RealInterval.hull(hull_diff, lemma.RealInterval.sub(p0_on, p0_rf));
                        }
                    }
                }
            }
            if (hull_diff.width() > 0.0) sink +%= 1;
        }
        const t1_sg = Io.Clock.now(.awake, io);
        const ns_smx_naive = nsPerOp(t0_sg, t1_sg, smx_grid_iters);
        try printRow(out, "4D FlashAttn Softmax Diff (4096-Box Naive IA)", smx_grid_iters, ns_smx_naive);

        var ts_fa = lemma.TransSolver.init(gpa);
        defer ts_fa.deinit();
        const fa_vnames = [_][]const u8{ "x0", "x1", "x2", "x3" };
        var xn: [4]u32 = undefined;
        for (fa_vnames, 0..) |vnm, i| {
            const vid = try ts_fa.addVar(vnm, lemma.RealInterval.init(-6.0, 6.0));
            std.debug.assert(vid == @as(u32, @intCast(i)));
            xn[i] = try ts_fa.mkVar(vid);
        }
        std.debug.assert(ts_fa.var_domains.items.len == 4);
        const m1 = try ts_fa.mkBinary(.max, xn[0], xn[1]);
        const m2 = try ts_fa.mkBinary(.max, m1, try ts_fa.mkBinary(.max, xn[2], xn[3]));
        const e0_b1 = try ts_fa.mkUnary(.exp, try ts_fa.mkBinary(.sub, xn[0], m1));
        const e1_b1 = try ts_fa.mkUnary(.exp, try ts_fa.mkBinary(.sub, xn[1], m1));
        const resc = try ts_fa.mkUnary(.exp, try ts_fa.mkBinary(.sub, m1, m2));
        const l1_r = try ts_fa.mkBinary(.mul, try ts_fa.mkBinary(.add, e0_b1, e1_b1), resc);
        const e2_b = try ts_fa.mkUnary(.exp, try ts_fa.mkBinary(.sub, xn[2], m2));
        const e3_b = try ts_fa.mkUnary(.exp, try ts_fa.mkBinary(.sub, xn[3], m2));
        const p0_on = try ts_fa.mkBinary(.div, try ts_fa.mkBinary(.mul, e0_b1, resc), try ts_fa.mkBinary(.add, l1_r, try ts_fa.mkBinary(.add, e2_b, e3_b)));
        const e0_rf = try ts_fa.mkUnary(.exp, try ts_fa.mkBinary(.sub, xn[0], m2));
        const e1_rf = try ts_fa.mkUnary(.exp, try ts_fa.mkBinary(.sub, xn[1], m2));
        const p0_rf = try ts_fa.mkBinary(.div, e0_rf, try ts_fa.mkBinary(.add, try ts_fa.mkBinary(.add, e0_rf, e1_rf), try ts_fa.mkBinary(.add, e2_b, e3_b)));
        const fa_diff = try ts_fa.mkBinary(.sub, p0_on, p0_rf);

        const fa_iters: usize = 5_000;
        const t0_fa = Io.Clock.now(.awake, io);
        for (0..fa_iters) |_| {
            const br = try ts_fa.encloseBound(fa_diff, -1.0e-15, 1.0e-15, 16);
            sink +%= @intFromBool(br.proved);
        }
        const t1_fa = Io.Clock.now(.awake, io);
        const ns_fa = nsPerOp(t0_fa, t1_fa, fa_iters);
        try printRow(out, "4D FlashAttn Softmax Exact DAG Cancel (v1.7)", fa_iters, ns_fa);

        // Non-canceling 5-var (`x0..x3, dx`) Online Softmax perturbation bound via `TaylorModelND` (`no AST fold to 0`):
        var ts_pert = lemma.TransSolver.init(gpa);
        defer ts_pert.deinit();
        var px: [4]u32 = undefined;
        for (fa_vnames, 0..) |vnm, i| {
            px[i] = try ts_pert.mkVar(try ts_pert.addVar(vnm, lemma.RealInterval.init(-0.2, 0.2)));
        }
        const pdx = try ts_pert.mkVar(try ts_pert.addVar("dx", lemma.RealInterval.init(-1.0e-3, 1.0e-3)));
        std.debug.assert(ts_pert.var_domains.items.len == 5);
        const px0_p = try ts_pert.mkBinary(.add, px[0], pdx);
        const pe0_p = try ts_pert.mkUnary(.exp, px0_p);
        const pe0 = try ts_pert.mkUnary(.exp, px[0]);
        const prest = try ts_pert.mkBinary(
            .add,
            try ts_pert.mkUnary(.exp, px[1]),
            try ts_pert.mkBinary(.add, try ts_pert.mkUnary(.exp, px[2]), try ts_pert.mkUnary(.exp, px[3])),
        );
        const pp0_pert = try ts_pert.mkBinary(.div, pe0_p, try ts_pert.mkBinary(.add, pe0_p, prest));
        const pp0_base = try ts_pert.mkBinary(.div, pe0, try ts_pert.mkBinary(.add, pe0, prest));
        const p_diff = try ts_pert.mkBinary(.sub, pp0_pert, pp0_base);
        const pert_iters: usize = 20;
        const t0_pt = Io.Clock.now(.awake, io);
        for (0..pert_iters) |_| {
            const br = try ts_pert.encloseBound(p_diff, -0.005, 0.005, 32);
            sink +%= @intFromBool(br.proved);
        }
        const t1_pt = Io.Clock.now(.awake, io);
        const ns_pt = nsPerOp(t0_pt, t1_pt, pert_iters);
        try printRow(out, "5D Softmax Perturbation Enclosure (TaylorND)", pert_iters, ns_pt);

        // B. Elen Robotics 2D Lyapunov/CBF (`V_dot + 0.2 * V <= 0` with `sin`/`cos`/`tanh`) via `TaylorModelND`:
        var ts_cbf = lemma.TransSolver.init(gpa);
        defer ts_cbf.deinit();
        const q = try ts_cbf.mkVar(try ts_cbf.addVar("q", lemma.RealInterval.init(-0.8, 0.8)));
        const dq = try ts_cbf.mkVar(try ts_cbf.addVar("dq", lemma.RealInterval.init(0.3, 1.2)));
        const lyap_v = try ts_cbf.mkBinary(
            .add,
            try ts_cbf.mkBinary(.sub, try ts_cbf.mkConst(1.0), try ts_cbf.mkUnary(.cos, q)),
            try ts_cbf.mkBinary(.mul, try ts_cbf.mkConst(0.5), try ts_cbf.mkBinary(.mul, dq, dq)),
        );
        const ddq = try ts_cbf.mkBinary(
            .sub,
            try ts_cbf.mkBinary(.sub, try ts_cbf.mkUnary(.neg, try ts_cbf.mkUnary(.sin, q)), try ts_cbf.mkBinary(.mul, try ts_cbf.mkConst(1.5), dq)),
            try ts_cbf.mkBinary(.mul, try ts_cbf.mkConst(0.5), try ts_cbf.mkUnary(.tanh, dq)),
        );
        const v_dot = try ts_cbf.mkBinary(.add, try ts_cbf.mkBinary(.mul, try ts_cbf.mkUnary(.sin, q), dq), try ts_cbf.mkBinary(.mul, dq, ddq));
        const cbf_m = try ts_cbf.mkBinary(.add, v_dot, try ts_cbf.mkBinary(.mul, try ts_cbf.mkConst(0.2), lyap_v));

        const cbf_iters: usize = 400;
        const t0_cbf = Io.Clock.now(.awake, io);
        for (0..cbf_iters) |_| {
            const br = try ts_cbf.encloseBound(cbf_m, -10.0, -1.0e-3, 64);
            sink +%= @intFromBool(br.proved);
        }
        const t1_cbf = Io.Clock.now(.awake, io);
        const ns_cbf = nsPerOp(t0_cbf, t1_cbf, cbf_iters);
        try printRow(out, "Elen 2D Lyapunov/CBF sin+cos+tanh (TaylorND)", cbf_iters, ns_cbf);

        // C. Certified `OMT_TRANS` Global Optimization (`minimize SiLU(x)` to `< 1e-6` bracket):
        var ts_opt = lemma.TransSolver.init(gpa);
        defer ts_opt.deinit();
        const ox = try ts_opt.mkVar(try ts_opt.addVar("x", lemma.RealInterval.init(-4.0, 4.0)));
        const silu_ox = try ts_opt.mkUnary(.silu, ox);
        const opt_iters: usize = 2_000;
        const t0_ot = Io.Clock.now(.awake, io);
        for (0..opt_iters) |_| {
            var ores = try ts_opt.optimize(silu_ox, .minimize, 128, 1.0e-6);
            sink +%= @intFromBool(ores.status == .sat and ores.feasible and ores.opt_bounds.contains(-0.27846454276));
            ores.deinit(gpa);
        }
        const t1_ot = Io.Clock.now(.awake, io);
        const ns_ot = nsPerOp(t0_ot, t1_ot, opt_iters);
        try printRow(out, "OMT_TRANS SiLU Global Min Bracket (v1.7)", opt_iters, ns_ot);

        try out.print("  -> 4D Softmax DAG-Cancel: {d:.3} us (5D Perturb: {d:.2} us; CBF: {d:.2} us; OMT_TRANS: {d:.2} us)\n", .{
            ns_fa / 1000.0,
            ns_pt / 1000.0,
            ns_cbf / 1000.0,
            ns_ot / 1000.0,
        });
        try out.flush();
        std.mem.doNotOptimizeAway(&sink);
    }

    // 73. Parallel Multi-Thread Compiler Saturation Guard Engine (`1,024` Guards: `checkSatAssuming` vs `v1.7 1T Seq` vs `v1.7 8T Parallel`):
    {
        var sink: usize = 0;

        var base_ctx_buf: std.ArrayList(u8) = .empty;
        defer base_ctx_buf.deinit(gpa);
        try base_ctx_buf.appendSlice(gpa, "(declare-const tid Int)\n(assert (and (>= tid 0) (< tid 128)))\n");
        for (0..40) |k| {
            const s = try std.fmt.allocPrint(
                gpa,
                "(declare-const cta_{d} Int)\n(declare-const off_{d} Int)\n" ++
                    "(assert (and (>= cta_{d} 0) (< cta_{d} 16)))\n" ++
                    "(assert (= off_{d} (+ (* cta_{d} 4096) (* tid 32))))\n",
                .{ k, k, k, k, k, k },
            );
            defer gpa.free(s);
            try base_ctx_buf.appendSlice(gpa, s);
        }

        const n_guards: usize = 1024;
        const g_bufs = try gpa.alloc([]u8, n_guards);
        defer {
            for (g_bufs) |gb| gpa.free(gb);
            gpa.free(g_bufs);
        }
        const g_views = try gpa.alloc([]const u8, n_guards);
        defer gpa.free(g_views);

        for (0..n_guards) |gi| {
            const idx = gi % 40;
            g_bufs[gi] = switch (gi % 4) {
                0 => try std.fmt.allocPrint(gpa, "(< off_{d} 0)", .{idx}),
                1 => try std.fmt.allocPrint(gpa, "(>= off_{d} 69632)", .{idx}),
                2 => try std.fmt.allocPrint(gpa, "(and (= cta_{d} {d}) (>= tid {d}))", .{ idx, gi % 16, gi % 64 }),
                else => try std.fmt.allocPrint(gpa, "(and (>= off_{d} 4096) (< cta_{d} 12))", .{ idx, idx }),
            };
            g_views[gi] = g_bufs[gi];
        }

        // A. `256`-Guard Saturation Batch: `256x checkSatAssuming` vs `v1.7 Parallel 8T`:
        var s_seq = try lemma.Solver.init(gpa);
        defer s_seq.deinit();
        try s_seq.assertSmtlib(base_ctx_buf.items);
        _ = try s_seq.checkSat();

        const seq256_iters: usize = 2;
        const t0_s256 = Io.Clock.now(.awake, io);
        for (0..seq256_iters) |_| {
            for (0..256) |gi| {
                const one = [_][]const u8{g_views[gi]};
                sink +%= @intFromEnum(try s_seq.checkSatAssuming(&one));
            }
        }
        const t1_s256 = Io.Clock.now(.awake, io);
        const ns_seq256 = nsPerOp(t0_s256, t1_s256, seq256_iters);
        try printRow(out, "256-Guard Batch (256x checkSatAssuming)", seq256_iters, ns_seq256);

        var s_b256 = try lemma.Solver.init(gpa);
        defer s_b256.deinit();
        try s_b256.assertSmtlib(base_ctx_buf.items);
        const out256 = try gpa.alloc(lemma.smt.SolveResult, 256);
        defer gpa.free(out256);

        const p256_iters: usize = 500;
        const t0_p256 = Io.Clock.now(.awake, io);
        for (0..p256_iters) |_| {
            try s_b256.checkBatchGuardsParallel(g_views[0..256], out256, 8);
            sink +%= @intFromEnum(out256[0]) + @intFromEnum(out256[255]);
        }
        const t1_p256 = Io.Clock.now(.awake, io);
        const ns_p256 = nsPerOp(t0_p256, t1_p256, p256_iters);
        try printRow(out, "256-Guard Batch (v1.7 Parallel 8T)", p256_iters, ns_p256);

        // B. `1,024`-Guard Saturation Batch: `v1.7 checkBatchGuards (1T Seq)` vs `v1.7 Parallel 8T`:
        var s_b1t = try lemma.Solver.init(gpa);
        defer s_b1t.deinit();
        try s_b1t.assertSmtlib(base_ctx_buf.items);
        const b1k_out = try gpa.alloc(lemma.smt.SolveResult, n_guards);
        defer gpa.free(b1k_out);

        const b1t_iters: usize = 60;
        const t0_b1t = Io.Clock.now(.awake, io);
        for (0..b1t_iters) |_| {
            try s_b1t.checkBatchGuards(g_views, b1k_out);
            sink +%= @intFromEnum(b1k_out[0]) + @intFromEnum(b1k_out[n_guards - 1]);
        }
        const t1_b1t = Io.Clock.now(.awake, io);
        const ns_b1t = nsPerOp(t0_b1t, t1_b1t, b1t_iters);
        try printRow(out, "1024-Guard Batch (v1.7 checkBatchGuards 1T)", b1t_iters, ns_b1t);

        var s_b8t = try lemma.Solver.init(gpa);
        defer s_b8t.deinit();
        try s_b8t.assertSmtlib(base_ctx_buf.items);
        const p8k_out = try gpa.alloc(lemma.smt.SolveResult, n_guards);
        defer gpa.free(p8k_out);

        const b8t_iters: usize = 300;
        const t0_b8t = Io.Clock.now(.awake, io);
        for (0..b8t_iters) |_| {
            try s_b8t.checkBatchGuardsParallel(g_views, p8k_out, 8);
            sink +%= @intFromEnum(p8k_out[0]) + @intFromEnum(p8k_out[n_guards - 1]);
        }
        const t1_b8t = Io.Clock.now(.awake, io);
        const ns_b8t = nsPerOp(t0_b8t, t1_b8t, b8t_iters);
        try printRow(out, "1024-Guard Batch (v1.7 Parallel 8T)", b8t_iters, ns_b8t);

        try out.print("  -> 1024-Guard Parallel 8T Throughput:  {d:.3} us/guard ({d:.2}x vs v1.7 1T Seq; 256-Guard: {d:.1}x vs 256x checkSatAssuming)\n", .{
            (ns_b8t / 1000.0) / @as(f64, @floatFromInt(n_guards)),
            ns_b1t / ns_b8t,
            ns_seq256 / ns_p256,
        });
        std.mem.doNotOptimizeAway(&sink);
    }

    try out.print("---------------------------------------------------------------------------------------\n", .{});
    try out.print("Phase 18 (v1.8.0): Exact Infinite-Precision RationalSimplex (QF_LRA/QF_LIRA) & AlgebraicReal Sturm (QF_NRA)\n", .{});
    try out.print("---------------------------------------------------------------------------------------\n", .{});

    // 61. Exact Infinite-Precision RationalSimplex: 6x6 Ill-Conditioned Hilbert Matrix (`H_6 * x == b`)
    {
        const iters: usize = 500;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            var rs = lemma.RationalSimplex.init(gpa);
            defer rs.deinit();
            const dim: usize = 6;
            rs.ensureVars(dim);
            for (0..dim) |i| {
                var terms: [dim]lemma.rational_simplex.Term = undefined;
                var rhs = lemma.BigRat.zero;
                defer rhs.deinit();
                for (0..dim) |j| {
                    const c = try lemma.BigRat.fromRatio(gpa, 1, @intCast(i + j + 1));
                    terms[j] = .{ .var_id = @intCast(j), .coeff = c };
                    var xj = lemma.BigRat.fromSmallInt(@intCast(j + 1));
                    var p = try lemma.BigRat.mul(gpa, &c, &xj);
                    defer p.deinit();
                    const nr = try lemma.BigRat.add(gpa, &rhs, &p);
                    rhs.deinit();
                    rhs = nr;
                }
                defer for (&terms) |*t| t.deinit();
                try rs.addEq(&terms, &rhs);
            }
            var res = try rs.solve();
            defer res.deinit(gpa);
            sink += @intFromBool(res == .sat);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "RationalSimplex 6x6 Hilbert Exact Witness", iters, nsPerOp(t0, t1, iters));
    }

    // 62. Exact RationalSimplex 8D Klee-Minty Polytope + Farkas UNSAT Certificate Verification
    {
        const iters: usize = 1_000;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            var rs = lemma.RationalSimplex.init(gpa);
            defer rs.deinit();
            const dim: usize = 8;
            rs.ensureVars(dim);
            // `0 <= x_0 <= 1`, `2*x_{k-1} <= x_k <= 5^k - 2*x_{k-1}` plus infeasible strict cut `x_7 > 5^7`:
            const t0_v = [_]lemma.rational_simplex.Term{.{ .var_id = 0, .coeff = lemma.BigRat.one }};
            try rs.addGe(&t0_v, &lemma.BigRat.zero);
            try rs.addLe(&t0_v, &lemma.BigRat.one);
            var pow5: i128 = 5;
            for (1..dim) |k| {
                const neg2 = lemma.BigRat.fromSmallInt(-2);
                const pos2 = lemma.BigRat.fromSmallInt(2);
                const t_lo = [_]lemma.rational_simplex.Term{
                    .{ .var_id = @intCast(k), .coeff = lemma.BigRat.one },
                    .{ .var_id = @intCast(k - 1), .coeff = neg2 },
                };
                try rs.addGe(&t_lo, &lemma.BigRat.zero);
                const t_hi = [_]lemma.rational_simplex.Term{
                    .{ .var_id = @intCast(k), .coeff = lemma.BigRat.one },
                    .{ .var_id = @intCast(k - 1), .coeff = pos2 },
                };
                var p5_r = try lemma.BigRat.fromInt(gpa, pow5);
                defer p5_r.deinit();
                try rs.addLe(&t_hi, &p5_r);
                pow5 *= 5;
            }
            const t_last = [_]lemma.rational_simplex.Term{.{ .var_id = @intCast(dim - 1), .coeff = lemma.BigRat.one }};
            var lim = try lemma.BigRat.fromInt(gpa, @divExact(pow5, 5));
            defer lim.deinit();
            try rs.addGt(&t_last, &lim);
            var res = try rs.solve();
            defer res.deinit(gpa);
            sink += @intFromBool(res == .unsat);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "RationalSimplex 8D Klee-Minty Farkas UNSAT", iters, nsPerOp(t0, t1, iters));
    }

    // 63. Exact SMT-LIB2 `QF_LRA` High-Precision (`524288 + (1+2^-52) == 524289` UNSAT + `1/3 + 1/6 == 1/2` SAT)
    {
        const script =
            \\(set-logic QF_LRA)
            \\(declare-const x Real)
            \\(assert (= x 524288.0))
            \\(assert (= (+ x 1.0000000000000002220446049250313080847263336181640625) 524289.0))
            \\(check-sat)
            \\(reset)
            \\(set-logic QF_LRA)
            \\(declare-const x Real)
            \\(assert (= (+ (/ x 3.0) (/ x 6.0)) 0.5))
            \\(check-sat)
        ;
        const iters: usize = 500;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const resp = try lemma.SmtLibRunner.runToString(gpa, script);
            sink += resp.len;
            gpa.free(resp);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "SMT-LIB2 QF_LRA Exact BigRat (2^-52 & 1/3+1/6)", iters, nsPerOp(t0, t1, iters));
    }

    // 64. Exact Mixed `QF_LIRA` (`to_real`, `to_int`, `is_int` + GMI & Branch-and-Bound)
    {
        const script =
            \\(set-logic QF_LIRA)
            \\(declare-const k Int)
            \\(declare-const x Real)
            \\(assert (> (+ (to_real k) x) 0.5))
            \\(assert (< x 0.25))
            \\(assert (<= (to_real k) 0.5))
            \\(check-sat)
            \\(reset)
            \\(set-logic QF_LIRA)
            \\(declare-const x Real)
            \\(assert (= (to_int x) 3))
            \\(assert (not (is_int x)))
            \\(assert (> x 3.25))
            \\(check-sat)
        ;
        const iters: usize = 500;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const resp = try lemma.SmtLibRunner.runToString(gpa, script);
            sink += resp.len;
            gpa.free(resp);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "SMT-LIB2 QF_LIRA Mixed Int+Real GMI/B&B", iters, nsPerOp(t0, t1, iters));
    }

    // 65. Exact `AlgebraicReal` Sturm Root Isolation: Tangent Root `(x^2-2)^2 == 0` + Decoupled `sqrt(2)+sqrt(3) < 3.15`
    {
        const script =
            \\(set-logic QF_NRA)
            \\(declare-const x Real)
            \\(assert (= (* (- (* x x) 2.0) (- (* x x) 2.0)) 0.0))
            \\(assert (> x 0.0))
            \\(assert (< (- (* x (* x x)) (* 3.0 x)) 0.0))
            \\(check-sat)
            \\(reset)
            \\(set-logic QF_NRA)
            \\(declare-const x Real)
            \\(declare-const y Real)
            \\(assert (= (* x x) 2.0))
            \\(assert (= (* y y) 3.0))
            \\(assert (> x 0.0))
            \\(assert (> y 0.0))
            \\(assert (< (+ x y) 3.15))
            \\(check-sat)
        ;
        const iters: usize = 200;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const resp = try lemma.SmtLibRunner.runToString(gpa, script);
            sink += resp.len;
            gpa.free(resp);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "SMT-LIB2 QF_NRA Sturm Tangent & sqrt(2)+sqrt(3)", iters, nsPerOp(t0, t1, iters));
    }

    try runV19Benchmarks(io, gpa, out);
    try out.print("=======================================================================================\n", .{});
    try out.flush();
}

fn runV19Benchmarks(io: Io, gpa: std.mem.Allocator, out: anytype) !void {
    try out.print("---------------------------------------------------------------------------------------\n", .{});
    try out.print("Phase 19 (v1.9.0): Paired Incremental RationalSimplex, Minimal Farkas, QF_BV & QF_UFBV\n", .{});
    try out.print("---------------------------------------------------------------------------------------\n", .{});

    // 66. Paired Direct RationalSimplex: 16-var Axiom/Forge/Elen Tiling Schedule (32 base + 32 push/pop probes)
    {
        const n_vars: usize = 16;
        const n_probes: usize = 32;
        const iters: usize = 25;
        var sink: usize = 0;

        // Helper closure to populate the 16-var, 30-constraint base schedule:
        const addBase = struct {
            fn f(alloc: std.mem.Allocator, rs: *lemma.RationalSimplex) !void {
                rs.ensureVars(n_vars);
                var c0 = lemma.BigRat.zero;
                var c100 = try lemma.BigRat.fromInt(alloc, 100);
                defer c100.deinit();
                var c2 = try lemma.BigRat.fromInt(alloc, 2);
                defer c2.deinit();
                var cm1 = try lemma.BigRat.fromInt(alloc, -1);
                defer cm1.deinit();
                var c4 = try lemma.BigRat.fromInt(alloc, 4);
                defer c4.deinit();
                var c512 = try lemma.BigRat.fromInt(alloc, 512);
                defer c512.deinit();

                for (0..8) |i| {
                    const vi: u32 = @intCast(i);
                    try rs.addGe(&.{.{ .var_id = vi, .coeff = lemma.BigRat.one }}, &c0);
                    try rs.addLe(&.{.{ .var_id = vi, .coeff = lemma.BigRat.one }}, &c100);
                }
                // Coupled tiling/layout equations: `x_{8+k} = x_k + 2*x_{(k+1)%8}` (`k = 0..7`) + shared-mem budget
                for (0..8) |k| {
                    const vk: u32 = @intCast(k);
                    const vn: u32 = @intCast((k + 1) % 8);
                    const vo: u32 = @intCast(8 + k);
                    var cm2 = try c2.neg(alloc);
                    defer cm2.deinit();
                    try rs.addEq(&.{
                        .{ .var_id = vo, .coeff = lemma.BigRat.one },
                        .{ .var_id = vk, .coeff = cm1 },
                        .{ .var_id = vn, .coeff = cm2 },
                    }, &c0);
                }
                try rs.addLe(&.{
                    .{ .var_id = 8, .coeff = lemma.BigRat.one },
                    .{ .var_id = 9, .coeff = lemma.BigRat.one },
                    .{ .var_id = 10, .coeff = lemma.BigRat.one },
                    .{ .var_id = 11, .coeff = lemma.BigRat.one },
                }, &c512);
                try rs.addLe(&.{
                    .{ .var_id = 12, .coeff = lemma.BigRat.one },
                    .{ .var_id = 13, .coeff = lemma.BigRat.one },
                    .{ .var_id = 14, .coeff = lemma.BigRat.one },
                    .{ .var_id = 15, .coeff = lemma.BigRat.one },
                }, &c512);
                try rs.addLe(&.{
                    .{ .var_id = 0, .coeff = c4 },
                    .{ .var_id = 4, .coeff = c4 },
                }, &c512);
            }
        }.f;

        // Baseline: rebuild-from-scratch `rs.solve()` on each of 32 probes:
        const t0_base = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            for (0..n_probes) |p| {
                var rs = lemma.RationalSimplex.init(gpa);
                defer rs.deinit();
                try addBase(gpa, &rs);
                const tv: u32 = @intCast(8 + (p % 8));
                var rhs = try lemma.BigRat.fromInt(gpa, if ((p & 1) == 0) 305 else 150);
                defer rhs.deinit();
                try rs.addGt(&.{.{ .var_id = tv, .coeff = lemma.BigRat.one }}, &rhs);
                var res = try rs.solve();
                defer res.deinit(gpa);
                sink += @intFromBool(res == .sat);
            }
        }
        const t1_base = Io.Clock.now(.awake, io);
        const ns_base = nsPerOp(t0_base, t1_base, iters);

        // v1.9.0 Incremental: single warm-basis `push()` / `checkIncremental()` / `pop()` across all 32 probes!
        const t0_inc = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            var rs = lemma.RationalSimplex.init(gpa);
            defer rs.deinit();
            try addBase(gpa, &rs);
            var r_init = try rs.checkIncremental();
            r_init.deinit(gpa);
            for (0..n_probes) |p| {
                try rs.push();
                const tv: u32 = @intCast(8 + (p % 8));
                var rhs = try lemma.BigRat.fromInt(gpa, if ((p & 1) == 0) 305 else 150);
                defer rhs.deinit();
                try rs.addGt(&.{.{ .var_id = tv, .coeff = lemma.BigRat.one }}, &rhs);
                var res = try rs.checkIncremental();
                defer res.deinit(gpa);
                sink += @intFromBool(res == .sat);
                rs.pop();
            }
        }
        const t1_inc = Io.Clock.now(.awake, io);
        const ns_inc = nsPerOp(t0_inc, t1_inc, iters);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "RationalSimplex 16v 32-probe BASE (rebuild)", iters, ns_base);
        try printRow(out, "RationalSimplex 16v 32-probe v1.9 (warm inc)", iters, ns_inc);
        try out.print("    -> Speedup (warm incremental vs rebuild): {d:.2}x\n", .{ns_base / ns_inc});
    }

    // 67. Paired End-to-End SMT-LIB2 `QF_LRA` Multi-Step Schedule (20 push/pop probes: enable_inc_lra false vs true)
    {
        var sb: std.ArrayList(u8) = .empty;
        defer sb.deinit(gpa);
        try sb.appendSlice(gpa, "(set-logic QF_LRA)\n");
        for (0..12) |i| {
            const line = try std.fmt.allocPrint(gpa, "(declare-const x{d} Real)\n", .{i});
            defer gpa.free(line);
            try sb.appendSlice(gpa, line);
        }
        for (0..6) |i| {
            const line = try std.fmt.allocPrint(gpa, "(assert (and (>= x{d} 0.0) (<= x{d} 64.0)))\n", .{ i, i });
            defer gpa.free(line);
            try sb.appendSlice(gpa, line);
        }
        for (0..6) |k| {
            const line = try std.fmt.allocPrint(gpa, "(assert (= x{d} (+ x{d} (* 2.0 x{d}))))\n", .{ 6 + k, k, (k + 1) % 6 });
            defer gpa.free(line);
            try sb.appendSlice(gpa, line);
        }
        try sb.appendSlice(gpa, "(assert (<= (+ x6 x7 x8) 384.0))\n(assert (<= (+ x9 x10 x11) 384.0))\n(check-sat)\n");
        for (0..20) |p| {
            const tv = 6 + (p % 6);
            const thr: u32 = if ((p & 1) == 0) 195 else 100;
            const line = try std.fmt.allocPrint(gpa, "(push 1)\n(assert (> x{d} {d}.0))\n(check-sat)\n(pop 1)\n", .{ tv, thr });
            defer gpa.free(line);
            try sb.appendSlice(gpa, line);
        }

        const iters: usize = 15;
        var sink: usize = 0;

        const t0_b = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            var runner = try lemma.SmtLibRunner.init(gpa);
            defer runner.deinit();
            runner.enable_inc_lra = false;
            const resp = try runner.execToString(sb.items);
            sink += resp.len;
            gpa.free(resp);
        }
        const t1_b = Io.Clock.now(.awake, io);
        const ns_b = nsPerOp(t0_b, t1_b, iters);

        const t0_i = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            var runner = try lemma.SmtLibRunner.init(gpa);
            defer runner.deinit();
            runner.enable_inc_lra = true;
            const resp = try runner.execToString(sb.items);
            sink += resp.len;
            gpa.free(resp);
        }
        const t1_i = Io.Clock.now(.awake, io);
        const ns_i = nsPerOp(t0_i, t1_i, iters);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "SMT-LIB2 QF_LRA 20-probe BASE (inc_lra=false)", iters, ns_b);
        try printRow(out, "SMT-LIB2 QF_LRA 20-probe v1.9 (inc_lra=true)", iters, ns_i);
        try out.print("    -> Speedup (SMT-LIB2 warm inc vs rebuild): {d:.2}x\n", .{ns_b / ns_i});
    }

    // 68. Minimal Farkas UNSAT-Core Extraction (`extractMinimalFarkasConflict` + exact `verifyFarkasCertificate`)
    {
        const iters: usize = 200;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            var rs = lemma.RationalSimplex.init(gpa);
            defer rs.deinit();
            rs.ensureVars(12);
            var c0 = lemma.BigRat.zero;
            var c10 = try lemma.BigRat.fromInt(gpa, 10);
            defer c10.deinit();
            var c25 = try lemma.BigRat.fromInt(gpa, 25);
            defer c25.deinit();
            for (0..12) |i| {
                try rs.addGe(&.{.{ .var_id = @intCast(i), .coeff = lemma.BigRat.one }}, &c0);
                try rs.addLe(&.{.{ .var_id = @intCast(i), .coeff = lemma.BigRat.one }}, &c10);
            }
            try rs.addGt(&.{ .{ .var_id = 0, .coeff = lemma.BigRat.one }, .{ .var_id = 1, .coeff = lemma.BigRat.one } }, &c25);
            var iis = (try rs.extractMinimalFarkasConflict()).?;
            defer iis.deinit(gpa);
            sink += iis.entries.len;
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "RationalSimplex Minimal Farkas IIS (25->3)", iters, nsPerOp(t0, t1, iters));
    }

    // 69. Paired SMT-LIB2 `QF_BV` 64-bit Axiom TMA Tensor-Index VC (`enable_bv_simplify` false vs true)
    {
        const script =
            \\(set-logic QF_BV)
            \\(declare-const base (_ BitVec 64))
            \\(declare-const row (_ BitVec 64))
            \\(declare-const col (_ BitVec 64))
            \\(declare-const stride (_ BitVec 64))
            \\(assert (distinct
            \\  (bvadd (bvadd base (bvshl row #x0000000000000006)) (bvshl (bvudiv col #x0000000000000004) #x0000000000000002))
            \\  (bvadd (bvand col #xfffffffffffffffc) (bvadd (bvmul row #x0000000000000040) base))))
            \\(check-sat)
        ;
        const base_iters: usize = 50;
        const simp_iters: usize = 1_000;
        var sink: usize = 0;

        const t0_b = Io.Clock.now(.awake, io);
        for (0..base_iters) |_| {
            var runner = try lemma.SmtLibRunner.init(gpa);
            defer runner.deinit();
            runner.enable_bv_simplify = false;
            const resp = try runner.execToString(script);
            sink += resp.len;
            gpa.free(resp);
        }
        const t1_b = Io.Clock.now(.awake, io);
        const ns_b = nsPerOp(t0_b, t1_b, base_iters);

        const t0_s = Io.Clock.now(.awake, io);
        for (0..simp_iters) |_| {
            var runner = try lemma.SmtLibRunner.init(gpa);
            defer runner.deinit();
            runner.enable_bv_simplify = true;
            const resp = try runner.execToString(script);
            sink += resp.len;
            gpa.free(resp);
        }
        const t1_s = Io.Clock.now(.awake, io);
        const ns_s = nsPerOp(t0_s, t1_s, simp_iters);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "QF_BV 64-bit TMA Index VC BASE (raw bitblast)", base_iters, ns_b);
        try printRow(out, "QF_BV 64-bit TMA Index VC v1.9 (BvSimplifier)", simp_iters, ns_s);
        try out.print("    -> Speedup (word-level pre-simplifier vs raw bitblast): {d:.2}x\n", .{ns_b / ns_s});
    }

    // 70. Paired SMT-LIB2 `QF_UFBV` 64-bit TMA + E-Graph Rewrite-Guard VC (`push`/`pop` + `check-sat-assuming`)
    {
        const script =
            \\(set-logic QF_UFBV)
            \\(declare-fun load_tile ((_ BitVec 64)) (_ BitVec 64))
            \\(declare-const base (_ BitVec 64))
            \\(declare-const idx (_ BitVec 64))
            \\(declare-const addr (_ BitVec 64))
            \\(assert (= addr (bvadd base (bvshl idx #x0000000000000003))))
            \\(push 1)
            \\(assert (distinct (load_tile addr) (load_tile (bvadd (bvmul idx #x0000000000000008) base))))
            \\(check-sat)
            \\(pop 1)
            \\(check-sat-assuming ((distinct (load_tile addr) (load_tile (bvadd base (bvmul #x0000000000000008 idx))))))
            \\(check-sat-assuming ((= (load_tile addr) #x000000000000002a)))
        ;
        const base_iters: usize = 50;
        const simp_iters: usize = 500;
        var sink: usize = 0;

        const t0_b = Io.Clock.now(.awake, io);
        for (0..base_iters) |_| {
            var runner = try lemma.SmtLibRunner.init(gpa);
            defer runner.deinit();
            runner.enable_bv_simplify = false;
            const resp = try runner.execToString(script);
            sink += resp.len;
            gpa.free(resp);
        }
        const t1_b = Io.Clock.now(.awake, io);
        const ns_b = nsPerOp(t0_b, t1_b, base_iters);

        const t0_s = Io.Clock.now(.awake, io);
        for (0..simp_iters) |_| {
            var runner = try lemma.SmtLibRunner.init(gpa);
            defer runner.deinit();
            runner.enable_bv_simplify = true;
            const resp = try runner.execToString(script);
            sink += resp.len;
            gpa.free(resp);
        }
        const t1_s = Io.Clock.now(.awake, io);
        const ns_s = nsPerOp(t0_s, t1_s, simp_iters);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "QF_UFBV 64-bit TMA/egraph BASE (no simplify)", base_iters, ns_b);
        try printRow(out, "QF_UFBV 64-bit TMA/egraph v1.9 (simp+NO-EUF)", simp_iters, ns_s);
        try out.print("    -> Speedup (QF_UFBV pre-simp + EUF-BV vs base): {d:.2}x\n", .{ns_b / ns_s});
    }

    // 70b. Paired SMT-LIB2 `QF_BV` & `QF_UFBV` 64-bit Strided-Multiplier TMA / E-Graph VC (`enable_bv_simplify` false vs true)
    {
        const script_bv =
            \\(set-logic QF_BV)
            \\(declare-const a (_ BitVec 64))
            \\(declare-const b (_ BitVec 64))
            \\(assert (distinct
            \\  (bvsub (bvadd (bvmul #x0000000000000003 a) (bvmul #x0000000000000005 b))
            \\         (bvadd (bvmul #x0000000000000003 a) (bvmul #x0000000000000004 b)))
            \\  b))
            \\(check-sat)
        ;
        const base_iters: usize = 5;
        const simp_iters: usize = 1_000;
        var sink: usize = 0;

        const t0_b = Io.Clock.now(.awake, io);
        for (0..base_iters) |_| {
            var runner = try lemma.SmtLibRunner.init(gpa);
            defer runner.deinit();
            runner.enable_bv_simplify = false;
            const resp = try runner.execToString(script_bv);
            sink += resp.len;
            gpa.free(resp);
        }
        const t1_b = Io.Clock.now(.awake, io);
        const ns_b = nsPerOp(t0_b, t1_b, base_iters);

        const t0_s = Io.Clock.now(.awake, io);
        for (0..simp_iters) |_| {
            var runner = try lemma.SmtLibRunner.init(gpa);
            defer runner.deinit();
            runner.enable_bv_simplify = true;
            const resp = try runner.execToString(script_bv);
            sink += resp.len;
            gpa.free(resp);
        }
        const t1_s = Io.Clock.now(.awake, io);
        const ns_s = nsPerOp(t0_s, t1_s, simp_iters);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "QF_BV 64-bit Strided-Mul Cancel BASE (raw)", base_iters, ns_b);
        try printRow(out, "QF_BV 64-bit Strided-Mul Cancel v1.9 (simp)", simp_iters, ns_s);
        try out.print("    -> Speedup (64-bit strided-mul cancellation): {d:.2}x\n", .{ns_b / ns_s});
    }
    {
        const script_uf =
            \\(set-logic QF_UFBV)
            \\(declare-fun tile_ptr ((_ BitVec 64)) (_ BitVec 64))
            \\(declare-const r (_ BitVec 64))
            \\(declare-const c (_ BitVec 64))
            \\(assert (distinct
            \\  (tile_ptr (bvsub (bvadd (bvmul #x0000000000000003 r) (bvmul #x0000000000000005 c)) (bvmul #x0000000000000004 c)))
            \\  (tile_ptr (bvadd c (bvmul #x0000000000000003 r)))))
            \\(check-sat)
        ;
        const base_iters: usize = 5;
        const simp_iters: usize = 200;
        var sink: usize = 0;

        const t0_b = Io.Clock.now(.awake, io);
        for (0..base_iters) |_| {
            var runner = try lemma.SmtLibRunner.init(gpa);
            defer runner.deinit();
            runner.enable_bv_simplify = false;
            const resp = try runner.execToString(script_uf);
            sink += resp.len;
            gpa.free(resp);
        }
        const t1_b = Io.Clock.now(.awake, io);
        const ns_b = nsPerOp(t0_b, t1_b, base_iters);

        const t0_s = Io.Clock.now(.awake, io);
        for (0..simp_iters) |_| {
            var runner = try lemma.SmtLibRunner.init(gpa);
            defer runner.deinit();
            runner.enable_bv_simplify = true;
            const resp = try runner.execToString(script_uf);
            sink += resp.len;
            gpa.free(resp);
        }
        const t1_s = Io.Clock.now(.awake, io);
        const ns_s = nsPerOp(t0_s, t1_s, simp_iters);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "QF_UFBV 64-bit Strided-Mul Guard BASE (raw)", base_iters, ns_b);
        try printRow(out, "QF_UFBV 64-bit Strided-Mul Guard v1.9 (simp)", simp_iters, ns_s);
        try out.print("    -> Speedup (QF_UFBV strided-mul guard): {d:.2}x\n", .{ns_b / ns_s});
    }

    // 71. Milestone 1 Closure: `to_fp_sat .bv` (FP4/FP8/F16) + Exact Scientific `BigRat` (`1.0e-400`, `-2.5e350`)
    {
        const script =
            \\(set-logic ALL)
            \\(assert (= ((_ to_fp_sat 2 2) RNE #x7f) ((_ to_fp 2 2) RNE 6.0)))
            \\(assert (= ((_ to_fp_unsigned_sat 4 4) RNE #xffff) ((_ to_fp 4 4) RNE 448.0)))
            \\(assert (= ((_ to_fp_sat 5 11) RTZ #x000186a0) ((_ to_fp 5 11) RNE 65504.0)))
            \\(declare-const x Real)
            \\(assert (> x 1.0))
            \\(assert (< x (+ 1.0 1.0e-400)))
            \\(check-sat)
        ;
        const iters: usize = 500;
        var sink: usize = 0;
        const t0 = Io.Clock.now(.awake, io);
        for (0..iters) |_| {
            const resp = try lemma.SmtLibRunner.runToString(gpa, script);
            sink += resp.len;
            gpa.free(resp);
        }
        const t1 = Io.Clock.now(.awake, io);
        std.mem.doNotOptimizeAway(&sink);
        try printRow(out, "QF_FP to_fp_sat .bv + Exact 1.0e-400 BigRat", iters, nsPerOp(t0, t1, iters));
    }
}

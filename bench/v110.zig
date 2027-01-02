//! Paired in-process ablations, not a claim to execute the old release binary.
//! The identical script/allocator/lifecycle is timed on both sides. Warmup is
//! untimed; timed rounds alternate order. Every result must match the expected
//! status. UNKNOWN on either side is coverage-only, never a claimed speedup.
const std = @import("std");
const Io = std.Io;
const lemma = @import("lemma");
const Allocator = std.mem.Allocator;
const Mode = enum { arrays, nra, integer };

fn once(a: Allocator, script: []const u8, mode: Mode, enabled: bool) ![]u8 {
    var runner = try lemma.SmtLibRunner.init(a);
    defer runner.deinit();
    switch (mode) {
        .arrays => runner.enable_bv_simplify = enabled,
        .nra => runner.enable_exact_cad = enabled,
        .integer => {
            runner.enable_inc_gmi_bnb = enabled;
            runner.smt.enable_exact_gmi_bnb = enabled;
        },
    }
    return runner.execToString(script);
}

fn pairedScript(io: Io, a: Allocator, out: anytype, name: []const u8, script: []const u8, expected: []const u8, mode: Mode) !void {
    const rounds = 5;
    var totals = [_]f64{ 0, 0 };
    var solved = [_]bool{ true, true };
    for (0..2) |variant| {
        const resp = try once(a, script, mode, variant == 1);
        defer a.free(resp);
        if (!std.mem.eql(u8, resp, expected)) {
            if (std.mem.indexOf(u8, resp, "unknown") == null) return error.WrongBenchmarkAnswer;
            solved[variant] = false;
        }
    }
    for (0..rounds) |round| {
        for (0..2) |slot| {
            const variant = (round + slot) % 2;
            const t0 = Io.Clock.now(.awake, io);
            const resp = try once(a, script, mode, variant == 1);
            const matches = std.mem.eql(u8, resp, expected);
            const unknown = std.mem.indexOf(u8, resp, "unknown") != null;
            a.free(resp);
            const t1 = Io.Clock.now(.awake, io);
            if (!matches and (solved[variant] or !unknown)) return error.UnstableBenchmarkAnswer;
            totals[variant] += @floatFromInt(t0.durationTo(t1).nanoseconds);
        }
    }
    const baseline = totals[0] / rounds / 1000;
    const current = totals[1] / rounds / 1000;
    try out.print("{s}\n  base={d:.3} us/op; v1.10={d:.3} us/op; rounds={d}; ", .{ name, baseline, current, rounds });
    if (solved[0] and solved[1]) {
        try out.print("base/new={d:.3}x\n", .{baseline / current});
    } else {
        try out.print("coverage-only (base solved={any}, new solved={any}); NO speedup claim\n", .{ solved[0], solved[1] });
    }
    try out.flush();
}

const array_script =
    "(set-logic QF_AUFBV) " ++
    "(declare-fun f ((_ BitVec 16)) (_ BitVec 16)) " ++
    "(declare-const a (Array (_ BitVec 64) (_ BitVec 16))) " ++
    "(declare-const base (_ BitVec 64)) (declare-const i (_ BitVec 64)) " ++
    "(declare-const j (_ BitVec 64)) (declare-const k (_ BitVec 64)) " ++
    "(define-fun offset () (_ BitVec 64) " ++
    "  (bvsub (bvadd (bvmul #x0000000000000003 i) (bvmul #x0000000000000005 j)) (bvmul #x0000000000000004 j))) " ++
    "(define-fun p () (_ BitVec 64) (bvadd base (bvmul #x0000000000000010 offset))) " ++
    "(define-fun q () (_ BitVec 64) (bvadd base (bvadd (bvmul #x0000000000000030 k) #x0000000000000008))) " ++
    "(define-fun target () (_ BitVec 64) (bvadd base (bvmul #x0000000000000010 (bvadd (bvmul #x0000000000000003 i) j)))) " ++
    "(define-fun bytes () (_ BitVec 64) (concat ((_ extract 63 32) target) (concat ((_ extract 31 16) target) ((_ extract 15 0) target)))) " ++
    "(assert (distinct (f (select (store (store a p #x3344) q #x5566) bytes)) (f #x3344))) " ++
    "(check-sat)";

const circle_script =
    "(set-logic QF_NRA) (declare-const x Real) (declare-const y Real) " ++
    "(assert (= (+ (* x x) (* y y)) 3.0)) (assert (= (* x y) 1.0)) " ++
    "(assert (> x 0.0)) (assert (> y 0.0)) (check-sat)";

const hypersphere_script =
    "(set-logic QF_NRA) (declare-const a Real) (declare-const b Real) " ++
    "(declare-const c Real) (declare-const d Real) " ++
    "(assert (= (+ (* a a) (* b b) (* c c) (* d d)) 4.0)) " ++
    "(assert (and (>= a 1.0) (>= b 1.0) (>= c 1.0))) " ++
    "(push 1) (assert (> d 1.0)) (check-sat) (pop 1) " ++
    "(assert (= d 1.0)) (check-sat)";

fn registerScript(a: Allocator) ![]u8 {
    var buf: std.ArrayList(u8) = .empty;
    errdefer buf.deinit(a);
    try buf.appendSlice(
        a,
        "(set-logic QF_LIRA) (declare-const w Int) (declare-const s Int) (declare-const o Real) " ++
            "(assert (and (>= w 4) (>= s 0) (<= (+ (* 32 w) (* 16 s)) 192) (>= (+ (* 3 w) (* 2 s)) 19))) " ++
            "(assert (<= o (- (/ (to_real w) 6.0) (/ (to_real s) 10.0)))) ",
    );
    for (0..8) |_| try buf.appendSlice(
        a,
        "(push 1) (assert (>= o 0.75)) (check-sat) (pop 1) " ++
            "(push 1) (assert (>= o 0.6)) (check-sat) (pop 1) ",
    );
    return buf.toOwnedSlice(a);
}

/// 16 probes over the same bounded integer knapsack. Both engines retain the
/// same public push/pop base; the baseline clones its internal work tableau,
/// while the new engine performs GMI/FBBT/DFS on its incremental exact basis.
const IntegerStats = struct { cuts: u32 = 0, unknown: u32 = 0 };

fn directInteger(a: Allocator, enabled: bool, parity: bool) !IntegerStats {
    var rs = lemma.RationalSimplex.init(a);
    defer rs.deinit();
    rs.ensureVars(if (parity) 4 else 2);
    const c1 = lemma.BigRat.one;
    const c2 = lemma.BigRat.fromSmallInt(2);
    const c3 = lemma.BigRat.fromSmallInt(3);
    const c4 = lemma.BigRat.fromSmallInt(4);
    const c100 = lemma.BigRat.fromSmallInt(100);
    const int_mask = [_]bool{ true, true, true, true };
    const integral = int_mask[0..if (parity) @as(usize, 4) else 2];
    for (0..2) |v| {
        try rs.addGe(&.{.{ .var_id = @intCast(v), .coeff = c1 }}, &lemma.BigRat.zero);
        try rs.addLe(&.{.{ .var_id = @intCast(v), .coeff = c1 }}, if (parity) &c100 else &c1);
    }
    if (parity) {
        // z is unbounded: per-variable FBBT cannot close the odd parity row.
        // w contributes irrelevant bounds for conflict-support extraction.
        try rs.addGe(&.{.{ .var_id = 3, .coeff = c1 }}, &lemma.BigRat.zero);
        try rs.addLe(&.{.{ .var_id = 3, .coeff = c1 }}, &c100);
    }
    var stats: IntegerStats = .{};
    for (0..16) |probe| {
        try rs.push();
        defer rs.pop();
        const impossible = probe % 2 == 0;
        if (parity) {
            try rs.addEq(&.{
                .{ .var_id = 0, .coeff = c2 },
                .{ .var_id = 1, .coeff = c2 },
                .{ .var_id = 2, .coeff = c2 },
            }, if (impossible) &c1 else &c2);
        } else {
            try rs.addEq(&.{ .{ .var_id = 0, .coeff = c2 }, .{ .var_id = 1, .coeff = c3 } }, if (impossible) &c4 else &c3);
        }
        if (enabled) {
            var result = try rs.solveMixedIntegerIncremental(integral, .{});
            defer result.deinit(a);
            if (result == .unknown) {
                stats.unknown += 1;
                continue;
            }
            if (impossible) {
                if (result != .unsat) return error.WrongBenchmarkAnswer;
                if (parity and result.unsat.gmi_cuts_added == 0) return error.GmiBenchmarkDidNotExerciseCuts;
                stats.cuts += result.unsat.gmi_cuts_added;
            } else {
                if (result != .sat or !(try lemma.rational_simplex.verifyPrimalWitness(a, rs.constraints.items, &result.sat)))
                    return error.WrongBenchmarkAnswer;
                for (result.sat.values[0..integral.len]) |value|
                    if (!value.isInt()) return error.NonIntegralBenchmarkModel;
            }
        } else {
            var result = try rs.solveMixedInteger(integral, 16, 1024);
            defer result.deinit(a);
            if (result == .unknown) {
                stats.unknown += 1;
                continue;
            }
            if (impossible) {
                if (result != .unsat) return error.WrongBenchmarkAnswer;
            } else {
                if (result != .sat or !(try lemma.rational_simplex.verifyPrimalWitness(a, rs.constraints.items, &result.sat)))
                    return error.WrongBenchmarkAnswer;
                for (result.sat.values[0..integral.len]) |value|
                    if (!value.isInt()) return error.NonIntegralBenchmarkModel;
            }
        }
    }
    return stats;
}

pub fn run(io: Io, a: Allocator, out: anytype) !void {
    if (@import("builtin").mode != .ReleaseSafe) return error.UseReleaseSafeForV110Benchmarks;
    try out.writeAll(
        "Lemma v1.10.0 paired ReleaseSafe CPU benchmarks\n" ++
            "Same-build feature ablations; one untimed warmup, five alternating paired rounds.\n" ++
            "All setup/parse/solve/free included; no GPU work. Ratios below 1 are slowdowns.\n",
    );
    try out.flush();
    try pairedScript(io, a, out, "A: 64-bit two-bank SMEM, affine cancellation, byte slices + EUF", array_script, "unsat\n", .arrays);
    try pairedScript(io, a, out, "B: 2D irrational circle/product intersection", circle_script, "sat\n", .nra);
    try pairedScript(io, a, out, "B: 4D hypersphere/barrier push/pop", hypersphere_script, "unsat\nsat\n", .nra);
    const registers = try registerScript(a);
    defer a.free(registers);
    try pairedScript(io, a, out, "C: QF_LIRA register budget, 16 occupancy probes", registers, "unsat\nsat\n" ** 8, .integer);
    for ([_]bool{ false, true }) |parity| {
        var totals = [_]f64{ 0, 0 };
        var cuts: u32 = 0;
        var unknown = [_]u32{ 0, 0 };
        for (0..2) |v| unknown[v] = (try directInteger(a, v == 1, parity)).unknown;
        for (0..5) |round| {
            for (0..2) |slot| {
                const v = (round + slot) % 2;
                const t0 = Io.Clock.now(.awake, io);
                const added = try directInteger(a, v == 1, parity);
                const t1 = Io.Clock.now(.awake, io);
                totals[v] += @floatFromInt(t0.durationTo(t1).nanoseconds);
                if (added.unknown != unknown[v]) return error.UnstableBenchmarkAnswer;
                if (v == 1) cuts = added.cuts;
            }
        }
        try out.print("C: RationalSimplex {s}, 16 exact incremental probes\n  base={d:.3} us/op; v1.10={d:.3} us/op; ", .{
            if (parity) "3-var parity + distractor" else "bounded knapsack",
            totals[0] / 5000,
            totals[1] / 5000,
        });
        if (unknown[0] == 0 and unknown[1] == 0) {
            try out.print("base/new={d:.3}x; ", .{totals[0] / totals[1]});
        } else {
            try out.print("coverage-only (base UNKNOWN={d}/16, new UNKNOWN={d}/16); NO speedup claim; ", .{ unknown[0], unknown[1] });
        }
        try out.print("new GMI cuts={d}\n", .{cuts});
        try out.flush();
    }
}

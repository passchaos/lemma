//! v1.10 integration regressions. Standalone algebraic_real, bv_simplify and
//! rational_simplex tests also exhaustively inject allocation failures.
const std = @import("std");
const testing = std.testing;
const Allocator = std.mem.Allocator;
const smtlib = @import("smtlib.zig");
const lia = @import("lia.zig");
const nlsat = @import("nlsat.zig");
const proof_io = @import("proof_io.zig");

fn expectScript(a: Allocator, script: []const u8, expected: []const u8) !void {
    const out = try smtlib.SmtLibRunner.runToString(a, script);
    defer a.free(out);
    try testing.expectEqualStrings(expected, out);
}

fn scopedObjectives(a: Allocator) !void {
    var runner = try smtlib.SmtLibRunner.init(a);
    defer runner.deinit();
    const setup = try runner.execToString(
        "(set-logic QF_NRA_TRANS) (declare-const x Real) " ++
            "(assert (and (>= x 0.0) (<= x 2.0))) (minimize x)",
    );
    defer a.free(setup);
    try testing.expectEqual(@as(usize, 1), runner.trans_objectives.items.len);
    const nested = try runner.execToString(
        "(push 1) (declare-const y Real) (maximize (+ x y)) " ++
            "(push 1) (minimize (* x x))",
    );
    defer a.free(nested);
    try testing.expectEqual(@as(usize, 3), runner.trans_objectives.items.len);
    try runner.popScopes(1);
    try testing.expectEqual(@as(usize, 2), runner.trans_objectives.items.len);
    try runner.popScopes(1);
    try testing.expectEqual(@as(usize, 1), runner.trans_objectives.items.len);
    const again = try runner.execToString("(push 1) (declare-const y Real) (maximize y) (pop 1)");
    defer a.free(again);
    try testing.expectEqual(@as(usize, 1), runner.trans_objectives.items.len);
}

test "v1.10 hygiene: duplicate datatype, objective scopes, BV define-fun shadowing & OOM" {
    const a = testing.allocator;
    try testing.expectError(error.DuplicateSymbol, smtlib.SmtLibRunner.runToString(
        a,
        "(declare-datatype Pair ((pair (left Int) (right Int)))) " ++
            "(declare-datatype Pair ((other)))",
    ));
    const scripts = [_]struct { script: []const u8, expected: []const u8 }{
        .{
            .script = "(push 1) (declare-datatype Pair ((pair (left Int)))) " ++
                "(assert (= (left (pair 3)) 3)) (check-sat) (pop 1) " ++
                "(push 1) (declare-datatype Pair ((pair (left Int)))) " ++
                "(assert (= (left (pair 4)) 4)) (check-sat) (pop 1)",
            .expected = "sat\nsat\n",
        },
        .{
            .script = "(declare-const x (_ BitVec 8)) (push 1) " ++
                "(define-fun x () Int 7) (assert (= x 7)) (check-sat) (pop 1) " ++
                "(assert (= x #xaa)) (check-sat)",
            .expected = "sat\nsat\n",
        },
    };
    for (scripts) |tc| {
        try expectScript(a, tc.script, tc.expected);
        try testing.checkAllAllocationFailures(a, expectScript, .{ tc.script, tc.expected });
    }
    try scopedObjectives(a);
    try testing.checkAllAllocationFailures(a, scopedObjectives, .{});
}

// Independent audit [G100-V1-B1]: these are the original counterexamples.
const scoped_int_counterexample =
    \\(set-logic QF_LIA)
    \\(declare-const x Int)
    \\(assert (and (>= x 2) (<= x 9)))
    \\(push 1)
    \\(maximize x)
    \\(check-sat)
    \\(get-objectives)
    \\(pop 1)
    \\(minimize x)
    \\(check-sat)
    \\(get-objectives)
    \\(get-model)
;

const scoped_soft_counterexample =
    \\(set-logic QF_LIA)
    \\(declare-const p Bool)
    \\(push 1)
    \\(assert-soft p :weight 100)
    \\(check-sat)
    \\(get-model)
    \\(pop 1)
    \\(assert-soft (not p) :weight 1)
    \\(check-sat)
    \\(get-model)
;

test "v1.10 v2 scoped Int objectives: popped maximize cannot override outer minimize" {
    const a = testing.allocator;
    var runner = try smtlib.SmtLibRunner.init(a);
    defer runner.deinit();
    const out = try runner.execToString(scoped_int_counterexample);
    defer a.free(out);
    try testing.expect(std.mem.indexOf(u8, out, "(obj!0 9)") != null);
    try testing.expect(std.mem.indexOf(u8, out, "(obj!0 2)") != null);
    try testing.expect(std.mem.indexOf(u8, out, "(obj!1") == null);
    try testing.expect(std.mem.indexOf(u8, out, "(define-fun x () Int 2)") != null);
    try testing.expectEqual(@as(usize, 1), runner.objectives.items.len);
    try testing.expectEqual(@as(i128, 2), runner.last_obj_outcomes.items[0].optimal);

    // Nested objectives referencing popped declarations must also disappear.
    const nested = try runner.execToString(
        "(push 1) (declare-const y Int) (assert (and (>= y 1) (<= y 4))) (maximize y) " ++
            "(push 1) (declare-const z Int) (assert (= z 3)) (minimize z) (check-sat)",
    );
    defer a.free(nested);
    try testing.expectEqualStrings("sat\n", nested);
    try testing.expectEqual(@as(usize, 3), runner.last_obj_outcomes.items.len);
    try runner.popScopes(1);
    try testing.expectEqual(@as(usize, 2), runner.objectives.items.len);
    try testing.expectEqual(@as(usize, 0), runner.last_obj_outcomes.items.len);
    try testing.expectEqual(.sat, try runner.checkSat());
    try testing.expectEqual(@as(usize, 2), runner.last_obj_outcomes.items.len);
    try testing.expectEqual(@as(i128, 4), runner.last_obj_outcomes.items[1].optimal);
    try runner.popScopes(1);
    try testing.expectEqual(@as(usize, 1), runner.objectives.items.len);
    const cleared = try runner.execToString("(get-objectives)");
    defer a.free(cleared);
    try testing.expectEqualStrings("(objectives\n)\n", cleared);
    try testing.expectEqual(.sat, try runner.checkSat());
    try testing.expectEqual(@as(i128, 2), runner.last_obj_outcomes.items[0].optimal);

    // A pop must invalidate cached outcomes even when it removes no objective.
    const constrained = try runner.execToString("(push 1) (assert (= x 8)) (check-sat)");
    defer a.free(constrained);
    try testing.expectEqual(@as(i128, 8), runner.last_obj_outcomes.items[0].optimal);
    try runner.popScopes(1);
    try testing.expectEqual(@as(usize, 0), runner.last_obj_outcomes.items.len);
    try testing.expectEqual(.sat, try runner.checkSat());
    try testing.expectEqual(@as(i128, 2), runner.last_obj_outcomes.items[0].optimal);
}

test "v1.10 v2 scoped MaxSMT: popped assert-soft cannot override active soft clauses" {
    const a = testing.allocator;
    var runner = try smtlib.SmtLibRunner.init(a);
    defer runner.deinit();
    const out = try runner.execToString(scoped_soft_counterexample);
    defer a.free(out);
    try testing.expect(std.mem.indexOf(u8, out, "(define-fun p () Bool true)") != null);
    try testing.expect(std.mem.indexOf(u8, out, "(define-fun p () Bool false)") != null);
    try testing.expectEqual(@as(usize, 1), runner.soft_clauses.items.len);
    try testing.expectEqual(@as(u64, 1), runner.soft_clauses.items[0].weight);
    try testing.expectEqual(@as(?u64, 0), runner.last_maxsmt_cost);
    const nested = try runner.execToString(
        "(push 1) (assert-soft p :weight 100) " ++
            "(push 1) (assert-soft (not p) :weight 1000) (check-sat)",
    );
    defer a.free(nested);
    try testing.expectEqual(@as(usize, 3), runner.soft_clauses.items.len);
    try runner.popScopes(1);
    try testing.expectEqual(@as(usize, 2), runner.soft_clauses.items.len);
    try testing.expect(runner.last_maxsmt_cost == null);
    try testing.expectEqual(.sat, try runner.checkSat());
    const inner_value = try runner.evalModelValueToString("p");
    defer a.free(inner_value);
    try testing.expectEqualStrings("true", inner_value);
    try runner.popScopes(1);
    try testing.expectEqual(@as(usize, 1), runner.soft_clauses.items.len);
    try testing.expect(runner.last_maxsmt_cost == null);
    try testing.expectEqual(.sat, try runner.checkSat());
    const outer_value = try runner.evalModelValueToString("p");
    defer a.free(outer_value);
    try testing.expectEqualStrings("false", outer_value);
}

fn scopedOptimizationOwnership(a: Allocator) !void {
    var runner = try smtlib.SmtLibRunner.init(a);
    defer runner.deinit();
    const setup = try runner.execToString(
        "(set-option :print-success true) (declare-const x Int) (declare-const p Bool) " ++
            "(minimize x) (assert-soft p :weight 2)",
    );
    defer a.free(setup);
    const nested = try runner.execToString(
        "(push 1) (declare-const y Int) (maximize (+ x y)) (assert-soft (not p) :weight 3) " ++
            "(push 2) (minimize (+ (* 2 x) y)) (assert-soft p :weight 4)",
    );
    defer a.free(nested);
    try testing.expectEqual(@as(usize, 3), runner.objectives.items.len);
    try testing.expectEqual(@as(usize, 3), runner.soft_clauses.items.len);
    try runner.popScopes(1);
    try testing.expectEqual(@as(usize, 2), runner.objectives.items.len);
    try testing.expectEqual(@as(usize, 2), runner.soft_clauses.items.len);
    try runner.popScopes(2);
    try testing.expectEqual(@as(usize, 1), runner.objectives.items.len);
    try testing.expectEqual(@as(usize, 1), runner.soft_clauses.items.len);
    try testing.expectEqual(@as(u64, 2), runner.soft_clauses.items[0].weight);
    try testing.expectError(error.ScopeUnderflow, runner.popScopes(1));
    const again = try runner.execToString(
        "(push 2) (declare-const y Int) (maximize y) (assert-soft (not p)) (pop 2)",
    );
    defer a.free(again);
    try testing.expectEqual(@as(usize, 1), runner.objectives.items.len);
    try testing.expectEqual(@as(usize, 1), runner.soft_clauses.items.len);

    // Exercise the other owned objective representation with print-success
    // enabled: output OOM after insertion must not free transferred ownership.
    const trans = try runner.execToString(
        "(push 1) (declare-const r Real) (maximize r) " ++
            "(push 1) (minimize (+ r 1.0)) (pop 2)",
    );
    defer a.free(trans);
    try testing.expectEqual(@as(usize, 0), runner.trans_objectives.items.len);
    try testing.expectEqual(@as(usize, 1), runner.objectives.items.len);
}

test "v1.10 v2 scoped optimization nested multi-pop ownership and exhaustive OOM" {
    try scopedOptimizationOwnership(testing.allocator);
    try testing.checkAllAllocationFailures(testing.allocator, scopedOptimizationOwnership, .{});
}

const bank_script =
    "(set-logic QF_AUFBV) " ++
    "(declare-fun f ((_ BitVec 16)) (_ BitVec 16)) " ++
    "(declare-const a (Array (_ BitVec 16) (_ BitVec 16))) " ++
    "(declare-const base (_ BitVec 16)) (declare-const i (_ BitVec 16)) (declare-const j (_ BitVec 16)) " ++
    "(define-fun p () (_ BitVec 16) (bvadd base (bvmul #x0030 i))) " ++
    "(define-fun q () (_ BitVec 16) (bvadd base (bvadd (bvmul #x0030 j) #x0008))) " ++
    "(define-fun pbytes () (_ BitVec 16) (concat ((_ extract 15 8) p) ((_ extract 7 0) p))) " ++
    "(assert (distinct (f (select (store (store a p #x3344) q #x5566) pbytes)) (f #x3344))) " ++
    "(check-sat)";

test "v1.10 Pillar A: QF_AUFBV affine banks, byte slices, exact SAT & LMPRF replay" {
    const a = testing.allocator;
    try expectScript(a, bank_script, "unsat\n");
    try testing.checkAllAllocationFailures(a, expectScript, .{ bank_script, "unsat\n" });

    // Proof production deliberately keeps the checked bit-level fallback: no
    // unchecked word-level axiom is added to the 624-line trusted kernel.
    var runner = try smtlib.SmtLibRunner.initWithProofLog(a);
    defer runner.deinit();
    runner.enable_bv_simplify = false;
    const out = try runner.execToString(bank_script);
    defer a.free(out);
    try testing.expectEqualStrings("unsat\n", out);
    var bundle = try runner.buildProof(a);
    defer bundle.deinit();
    try testing.expect(try bundle.verifyChecked());
    const encoded = try proof_io.serializeBinary(a, bundle.asProblem(), bundle.cert);
    defer a.free(encoded);
    try testing.expect(try @import("root.zig").verifyProofBuffer(a, encoded));

    try expectScript(
        a,
        "(set-logic QF_ABV) (declare-const a (Array (_ BitVec 8) (_ BitVec 16))) " ++
            "(declare-const i (_ BitVec 8)) (assert (= i #xff)) " ++
            "(assert (= (select (store a (bvadd i #x01) #xabcd) #x00) #xabcd)) " ++
            "(check-sat) (get-value (i (select (store a (bvadd i #x01) #xabcd) #x00)))",
        "sat\n((i (_ bv255 8))\n ((select (store a (bvadd i #x01) #xabcd) #x00) (_ bv43981 16)))\n",
    );
}

test "v1.10 Pillar B: exact coupled QF_NRA witnesses, degeneracy, 4D scopes & OOM" {
    const a = testing.allocator;
    const scripts = [_]struct { script: []const u8, expected: []const u8 }{
        .{
            .script = "(set-logic QF_NRA) (declare-const x Real) (declare-const y Real) " ++
                "(assert (= (+ (* x x) (* y y)) 3.0)) (assert (= (* x y) 1.0)) " ++
                "(assert (> x 0.0)) (assert (> y 0.0)) (check-sat)",
            .expected = "sat\n",
        },
        .{
            .script = "(set-logic QF_NRA) (declare-const x Real) (declare-const y Real) " ++
                "(assert (= (+ (* x x) (* y y)) 1.0)) (assert (= (* x y) 1.0)) (check-sat)",
            .expected = "unsat\n",
        },
        .{
            .script = "(set-logic QF_NRA) (declare-const x Real) (declare-const y Real) " ++
                "(assert (= (* (- (* x x) 2.0) (- (* x x) 2.0)) 0.0)) " ++
                "(assert (= (* x y) 1.0)) (assert (> x 0.0)) (check-sat)",
            .expected = "sat\n",
        },
        .{
            .script = "(set-logic QF_NRA) (declare-const a Real) (declare-const b Real) " ++
                "(declare-const c Real) (declare-const d Real) " ++
                "(assert (= (+ (* a a) (* b b) (* c c) (* d d)) 4.0)) " ++
                "(assert (and (>= a 1.0) (>= b 1.0) (>= c 1.0))) " ++
                "(push 1) (assert (> d 1.0)) (check-sat) (pop 1) " ++
                "(assert (= d 1.0)) (check-sat)",
            .expected = "unsat\nsat\n",
        },
    };
    for (scripts) |tc| try expectScript(a, tc.script, tc.expected);
    // Compact coupled rational SAT visits CAD, model reconstruction and exact
    // substitution under every allocation failure without a huge 4D OOM run.
    const oom_script =
        "(set-logic QF_NRA) (declare-const x Real) (declare-const y Real) " ++
        "(assert (= (+ (* x x) (* y y)) 2.0)) (assert (= (* x y) 1.0)) (check-sat)";
    try testing.checkAllAllocationFailures(a, expectScript, .{ oom_script, "sat\n" });
}

fn liaIntegerScopes(a: Allocator) !void {
    var solver = lia.LiaSolver.init(a);
    defer solver.deinit();
    try solver.addGe(&.{.{ .var_id = 0, .coeff = 1 }}, 0);
    try solver.addLe(&.{.{ .var_id = 0, .coeff = 1 }}, 4);
    try solver.addDivisible(&.{.{ .var_id = 0, .coeff = 1 }}, 0, 2);
    try solver.push();
    try solver.addEq(&.{.{ .var_id = 0, .coeff = 1 }}, 1);
    var impossible = try solver.solveIntegerIncremental(.{});
    defer impossible.deinit(a);
    try testing.expect(impossible == .unsat);
    solver.pop();
    var possible = try solver.solveIntegerIncremental(.{});
    defer possible.deinit(a);
    try testing.expect(possible == .sat);
    try testing.expect(possible.sat.values[0].isInt());
    try testing.expectEqual(@as(usize, 2), solver.inc_rat.?.constraints.items.len);
}

test "v1.10 Pillar C: QF_LIA/QF_LIRA incremental cuts, assumptions, LiaSolver & OOM" {
    const a = testing.allocator;
    const scripts = [_]struct { script: []const u8, expected: []const u8 }{
        .{
            .script = "(set-logic QF_LIA) (declare-const x Int) (declare-const y Int) " ++
                "(assert (and (>= x 0) (<= x 1) (>= y 0) (<= y 1))) " ++
                "(push 1) (assert (= (+ (* 2 x) (* 3 y)) 4)) (check-sat) (pop 1) " ++
                "(check-sat) (check-sat-assuming ((= (+ (* 2 x) (* 3 y)) 4))) (check-sat)",
            .expected = "unsat\nsat\nunsat\nsat\n",
        },
        .{
            .script = "(set-logic QF_LIRA) (declare-const w Int) (declare-const s Int) (declare-const o Real) " ++
                "(assert (and (>= w 4) (>= s 0) (<= (+ (* 32 w) (* 16 s)) 192) (>= (+ (* 3 w) (* 2 s)) 19))) " ++
                "(assert (<= o (- (/ (to_real w) 6.0) (/ (to_real s) 10.0)))) " ++
                "(push 1) (assert (>= o 0.75)) (check-sat) (pop 1) " ++
                "(push 1) (assert (>= o 0.6)) (check-sat) (pop 1) " ++
                "(push 1) (assert (> o (/ 19.0 30.0))) (check-sat) (pop 1)",
            .expected = "unsat\nsat\nunsat\n",
        },
    };
    for (scripts) |tc| try expectScript(a, tc.script, tc.expected);
    // Keep the failure-injection scenarios small but cover both permanent-base
    // cache insertion and temporary integer/real cuts across push/pop. The
    // larger scheduling/assumption regressions above run without injection;
    // generalized GMI/branch provenance has its own standalone exhaustive sweep.
    for ([_][]const u8{
        "(set-logic QF_LIA) (declare-const x Int) " ++
            "(assert (and (>= x 0) (<= x 1))) " ++
            "(push 1) (assert (= (* 2 x) 1)) (check-sat) (pop 1) (check-sat)",
        "(set-logic QF_LIRA) (declare-const x Int) (declare-const r Real) " ++
            "(assert (and (>= x 0) (<= x 1))) (assert (= r (/ (to_real x) 2.0))) " ++
            "(push 1) (assert (and (> r 0.0) (< r 0.5))) (check-sat) (pop 1) (check-sat)",
    }) |script| try testing.checkAllAllocationFailures(a, expectScript, .{ script, "unsat\nsat\n" });
    try liaIntegerScopes(a);
    try testing.checkAllAllocationFailures(a, liaIntegerScopes, .{});
}

const pure_alethe_assumptions =
    \\(assume h0 (or b0 b1))
    \\(assume h1 (or b0 (not b1)))
    \\(assume h2 (or (not b0) b1))
    \\(assume h3 (or (not b0) (not b1)))
    \\
;
const pure_alethe_steps =
    \\(step t0 (cl b0) :rule rup :premises (h0 h1))
    \\(step t1 (cl) :rule rup :premises (t0 h2 h3))
    \\
;
const pure_alethe_good = pure_alethe_assumptions ++ pure_alethe_steps;

fn unbundledAletheIntegrity(a: Allocator) !void {
    try testing.expect(try proof_io.verifyProofBuffer(a, pure_alethe_good));
    try testing.expect(try @import("cli_runner.zig").checkProofBytes(a, pure_alethe_good));
    var bundle = try proof_io.deserializeAlethe(a, pure_alethe_good);
    defer bundle.deinit();
    const emitted = try proof_io.serializeAlethe(a, bundle.asProblem(), bundle.cert);
    defer a.free(emitted);
    try testing.expect(std.mem.indexOf(u8, emitted, "; lemma-bundle-hex:") == null);
    try testing.expect(try proof_io.verifyProofBuffer(a, emitted));
    // Premises are optional; syntactically valid whitespace and comments are
    // supported without imposing the bundled byte-for-byte canonical contract.
    try testing.expect(try proof_io.verifyProofBuffer(
        a,
        "; pure RUP\n ( assume first b0 ) \n(assume second ( not b0 ))\n" ++
            "(step last ( cl ) :rule rup)\n; finished\n",
    ));

    const bad_steps = [_][]const u8{
        // Exact adversarial transcript from independent audit [G100-V1-B2].
        "(step t0 (cl b0) :rule Xup :premises (BOGUS) GARBAGE )))\n" ++
            "(step t1 (cl) :rule FAKE_RULE :premises (h999))\n" ++
            "(step t2 (cl b99999) :rule FORGED_TRAILING_STEP)\n",
        "(step t0 (cl b0) :rule Xup)\n(step t1 (cl) :rule rup)\n",
        "(step t0 (cl b0) :rule rup :premises (h999))\n(step t1 (cl) :rule rup)\n",
        "(step t0 (cl b0) :rule rup :premises (t1))\n(step t1 (cl) :rule rup)\n",
        "(step t0 (cl b0) :rule rup :premises (t0))\n(step t1 (cl) :rule rup)\n",
        "(step t0 (cl b0) :rule rup GARBAGE)\n(step t1 (cl) :rule rup)\n",
        "(step t0 (cl b0) :rule rup :unknown ())\n(step t1 (cl) :rule rup)\n",
        "(step t0 (cl b0) :rule rup :rule rup)\n(step t1 (cl) :rule rup)\n",
        "(step t0 (cl b0) :rule rup :premises (h0) :premises (h1))\n(step t1 (cl) :rule rup)\n",
        "(step t0 (cl b0) :rule rup)))\n(step t1 (cl) :rule rup)\n",
        "(step t0 (cl b0) :rule rup\n(step t1 (cl) :rule rup)\n",
        "(step t0 (cl b0))\n(step t1 (cl) :rule rup)\n",
        "(step t0 (cl b0) :rule RUP)\n(step t1 (cl) :rule rup)\n",
        "(step t0 (clb0) :rule rup)\n(step t1 (cl) :rule rup)\n",
        "(step t0 (cl b0) :rule rup)\n(step t0 (cl) :rule rup)\n",
        "(step h0 (cl b0) :rule rup)\n(step t1 (cl) :rule rup)\n",
        "(step () (cl b0) :rule rup)\n(step t1 (cl) :rule rup)\n",
        "(step t0 (cl b0) :rule rup :premises h0)\n(step t1 (cl) :rule rup)\n",
        "(step t0 (cl b0) :rule rup :premises ((h0)))\n(step t1 (cl) :rule rup)\n",
        "(step t0 (cl b0) :rule rup :premises (h0 h1))\n", // No empty conclusion.
        "(step t0 (cl b0) :rule rup)\n(assume late b0)\n(step t1 (cl) :rule rup)\n",
        pure_alethe_steps ++ "(step t2 (cl b99999) :rule rup)\n",
        pure_alethe_steps ++ "(step t2 (cl) :rule FORGED_TRAILING_STEP)\n",
        pure_alethe_steps ++ "(assume late false)\n",
        pure_alethe_steps ++ ")))\n",
    };
    for (bad_steps) |steps| {
        const bad = try std.fmt.allocPrint(a, "{s}{s}", .{ pure_alethe_assumptions, steps });
        defer a.free(bad);
        try testing.expect(!(try proof_io.verifyProofBuffer(a, bad)));
        if (@import("cli_runner.zig").checkProofBytes(a, bad)) |_| {
            return error.ExpectedInvalidFormat;
        } else |err| {
            if (err == error.OutOfMemory) return err;
            try testing.expect(err == error.InvalidFormat);
        }
    }
    const bad_assumptions = [_][]const u8{
        "(assume h0 b0)\n(assume h0 (not b0))\n",
        "(assume h0 b0) GARBAGE\n(assume h1 (not b0))\n",
        "(assume h0 b0)))\n(assume h1 (not b0))\n",
        "(assume h0 (not b0 b1))\n(assume h1 b0)\n",
        "(assume h0 (or b0) :junk 0)\n(assume h1 (not b0))\n",
        "(assume () b0)\n(assume h1 (not b0))\n",
        "(assume h0 (or b0)))\n(assume h1 (not b0))\n",
        "(assume h0 b2147483648)\n(assume h1 (not b0))\n", // No wrapping u32 shift.
        "(assume h0 b4294967296)\n(assume h1 (not b0))\n",
        "(assume h0 b00)\n(assume h1 (not b0))\n",
        "(assume h0 b+0)\n(assume h1 (not b0))\n",
        "(assume h0 b0_0)\n(assume h1 (not b0))\n",
    };
    for (bad_assumptions) |assumes| {
        const bad = try std.fmt.allocPrint(a, "{s}(step t0 (cl) :rule rup)\n", .{assumes});
        defer a.free(bad);
        try testing.expect(!(try proof_io.verifyProofBuffer(a, bad)));
    }
}

test "v1.10 v2 unbundled Alethe strict rules, labels, premises, balanced syntax & OOM" {
    try unbundledAletheIntegrity(testing.allocator);
    try testing.checkAllAllocationFailures(testing.allocator, unbundledAletheIntegrity, .{});
}

fn replaceProofText(a: Allocator, text: []const u8, from: []const u8, to: []const u8) ![]u8 {
    const pos = std.mem.indexOf(u8, text, from) orelse return error.MissingProofToken;
    return std.fmt.allocPrint(a, "{s}{s}{s}", .{ text[0..pos], to, text[pos + from.len ..] });
}

test "v1.10 v2 stripped-bundle bank Alethe rejects rule, premise and trailing-step tampering" {
    const a = testing.allocator;
    var runner = try smtlib.SmtLibRunner.initWithProofLog(a);
    defer runner.deinit();
    runner.enable_bv_simplify = false;
    const out = try runner.execToString(bank_script);
    defer a.free(out);
    try testing.expectEqualStrings("unsat\n", out);
    var bundle = try runner.buildProof(a);
    defer bundle.deinit();
    const bundled = try proof_io.serializeAlethe(a, bundle.asProblem(), bundle.cert);
    defer a.free(bundled);
    const hex = std.mem.indexOf(u8, bundled, "; lemma-bundle-hex: ") orelse return error.MissingBundle;
    const stripped = bundled[0..hex];
    try testing.expect(try proof_io.verifyProofBuffer(a, stripped));
    try testing.expect(try @import("cli_runner.zig").checkProofBytes(a, stripped));
    for ([_]struct { from: []const u8, to: []const u8 }{
        .{ .from = ":rule rup", .to = ":rule Xup" },
        .{ .from = ":premises (", .to = ":premises (h999 " },
        .{ .from = "(assume h0 ", .to = "(assume h999 " },
        .{ .from = ":rule rup", .to = ":rule rup GARBAGE" },
    }) |mutation| {
        const bad = try replaceProofText(a, stripped, mutation.from, mutation.to);
        defer a.free(bad);
        try testing.expect(!(try proof_io.verifyProofBuffer(a, bad)));
        if (@import("cli_runner.zig").checkProofBytes(a, bad)) |_| {
            return error.ExpectedInvalidFormat;
        } else |err| {
            if (err == error.OutOfMemory) return err;
            try testing.expect(err == error.InvalidFormat);
        }
    }
    for ([_][]const u8{
        ")))\n", "(step trailing (cl b99999) :rule rup)\n",
    }) |suffix| {
        const bad = try std.fmt.allocPrint(a, "{s}{s}", .{ stripped, suffix });
        defer a.free(bad);
        try testing.expect(!(try proof_io.verifyProofBuffer(a, bad)));
    }
}

fn aletheIntegrity(a: Allocator) !void {
    var runner = try smtlib.SmtLibRunner.initWithProofLog(a);
    defer runner.deinit();
    const out = try runner.execToString(
        "(set-logic QF_LIA) (declare-const x Int) " ++
            "(assert (>= x 1)) (assert (<= x 0)) (check-sat)",
    );
    defer a.free(out);
    try testing.expectEqualStrings("unsat\n", out);
    var bundle = try runner.buildProof(a);
    defer bundle.deinit();
    const good = try proof_io.serializeAlethe(a, bundle.asProblem(), bundle.cert);
    defer a.free(good);
    try testing.expect(try proof_io.verifyProofBuffer(a, good));
    const bad = try a.dupe(u8, good);
    defer a.free(bad);
    const rup = std.mem.indexOf(u8, good, ":rule rup") orelse return error.MissingRupRule;
    bad[rup + ":rule ".len] = 'X';
    try testing.expect(!(try proof_io.verifyProofBuffer(a, bad)));
    @memcpy(bad, good);
    const assume = std.mem.indexOf(u8, good, "(assume h0 ") orelse return error.MissingAssumption;
    bad[assume + "(assume h".len] = '9';
    try testing.expect(!(try proof_io.verifyProofBuffer(a, bad)));
    @memcpy(bad, good);
    bad[assume + "(assume h0 ".len] = '!';
    try testing.expect(!(try proof_io.verifyProofBuffer(a, bad)));
    @memcpy(bad, good);
    const hex = std.mem.indexOf(u8, good, "; lemma-bundle-hex: ") orelse return error.MissingBundle;
    bad[hex + "; lemma-bundle-hex: ".len] = 'z';
    try testing.expect(!(try proof_io.verifyProofBuffer(a, bad)));
    const appended = try std.fmt.allocPrint(a, "{s}(step forged (cl) :rule Xup)\n", .{good});
    defer a.free(appended);
    try testing.expect(!(try proof_io.verifyProofBuffer(a, appended)));
    // Inject failures in the changed bundled decoder/re-renderer itself,
    // rather than rebuilding a complete SMT proof at every failure point.
    try testing.checkAllAllocationFailures(a, struct {
        fn run(alloc: Allocator, encoded: []const u8) !void {
            try testing.expect(try proof_io.verifyProofBuffer(alloc, encoded));
            const corrupted = try alloc.dupe(u8, encoded);
            defer alloc.free(corrupted);
            const r = std.mem.indexOf(u8, encoded, ":rule rup").?;
            corrupted[r + ":rule ".len] = 'X';
            try testing.expect(!(try proof_io.verifyProofBuffer(alloc, corrupted)));
        }
    }.run, .{good});
}

test "v1.10 Alethe bundled text/binary binding rejects rule, assume and hex tampering & OOM" {
    try aletheIntegrity(testing.allocator);
}

test "v1.10 Pillar A: lazy unblasted AIG gates obey exact SAT array-address models" {
    const a = testing.allocator;
    var runner = try smtlib.SmtLibRunner.init(a);
    defer runner.deinit();
    const script =
        "(set-logic QF_ABV) (declare-const x (_ BitVec 5)) (declare-const y (_ BitVec 5)) " ++
        "(declare-const a (Array (_ BitVec 5) (_ BitVec 8))) " ++
        "(define-fun p () (_ BitVec 5) (bvadd (bvmul (_ bv12 5) x) (_ bv8 5))) " ++
        "(define-fun q () (_ BitVec 5) (bvmul (_ bv10 5) y)) " ++
        "(assert (distinct (select (store a p #x5a) q) (select a q))) (check-sat)";
    const out = try runner.execToString(script);
    defer a.free(out);
    try testing.expectEqualStrings("sat\n", out);
    const x = runner.smt.getBvValue(runner.fun_list.items[runner.funs.get("x").?].const_bv.?);
    const y = runner.smt.getBvValue(runner.fun_list.items[runner.funs.get("y").?].const_bv.?);
    try testing.expectEqual((12 * x + 8) % 32, (10 * y) % 32);
    try testing.checkAllAllocationFailures(a, expectScript, .{ script, "sat\n" });

    // A dense shared carry DAG used to take exponential time when evaluated
    // recursively. Also exercise reset so scratch never outlives its AIG.
    const wide = try runner.execToString(
        "(reset) (set-logic QF_ABV) " ++
            "(declare-const x (_ BitVec 64)) (declare-const y (_ BitVec 64)) " ++
            "(declare-const a (Array (_ BitVec 64) (_ BitVec 8))) " ++
            "(define-fun p () (_ BitVec 64) (bvadd (bvmul (_ bv13 64) x) (_ bv12042970771441202254 64))) " ++
            "(define-fun q () (_ BitVec 64) (bvadd (bvmul (_ bv14 64) y) (_ bv14818072493018978578 64))) " ++
            "(assert (distinct (select (store a p #x5a) q) (select a q))) (check-sat)",
    );
    defer a.free(wide);
    try testing.expectEqualStrings("sat\n", wide);
    const wx = runner.smt.getBvValue(runner.fun_list.items[runner.funs.get("x").?].const_bv.?);
    const wy = runner.smt.getBvValue(runner.fun_list.items[runner.funs.get("y").?].const_bv.?);
    try testing.expectEqual(13 *% wx +% 12042970771441202254, 14 *% wy +% 14818072493018978578);
}

fn exactNlsatAdapter(a: Allocator) !void {
    for ([_]f64{ 1.0, -2.0 }) |constant| {
        var solver = nlsat.NlsatSolver.init(a);
        defer solver.deinit();
        _ = try solver.newVar();
        _ = try solver.newVar();
        var terms: std.ArrayList(nlsat.Monomial) = .empty;
        defer terms.deinit(a);
        var xx: nlsat.Monomial = .{ .coeff = 1.0 };
        xx.exp[0] = 2;
        var yy: nlsat.Monomial = .{ .coeff = 1.0 };
        yy.exp[1] = 2;
        try terms.appendSlice(a, &.{ xx, yy, .{ .coeff = constant } });
        var p = try nlsat.MultiPoly.fromMonomialsOwned(a, &terms);
        defer p.deinit(a);
        const atom = try solver.addAtom(p, if (constant > 0.0) .le else .eq);
        try solver.addClause(&.{nlsat.posAtom(atom)});
        var res = try solver.solveExactCad(a, .{});
        defer res.deinit(a);
        if (constant > 0.0) {
            try testing.expect(res == .unsat);
        } else {
            try testing.expect(res == .sat);
        }
    }
}

test "v1.10 NLSAT exact CAD adapter certifies rational dyadic coefficients & OOM" {
    try exactNlsatAdapter(testing.allocator);
    try testing.checkAllAllocationFailures(testing.allocator, exactNlsatAdapter, .{});
}

// EXACT transcripts from the independent v2 audit. The CLI fixture generator
// extracts these constants too, so neither interface can silently omit a case.
const audit_v3_b1_1 =
    \\(set-logic QF_LIA)
    \\(declare-const p Bool)
    \\(assert-soft (not p) :weight 1)
    \\(push 1)
    \\(assert-soft p :weight 100)
    \\(check-sat)
    \\(get-objectives)
    \\(get-model)
    \\(push 1)
    \\(assert-soft (not p) :weight 1000)
    \\(check-sat)
    \\(get-objectives)
    \\(get-model)
    \\(pop 1)
    \\(pop 1)
;
const audit_v3_b1_2 =
    \\(set-logic QF_LIA)
    \\(declare-const x Int)
    \\(assert (and (>= x 2) (<= x 9)))
    \\(minimize x)
    \\(push 1)
    \\(declare-const y Int)
    \\(assert (and (>= y 1) (<= y 4)))
    \\(maximize y)
    \\(check-sat)
    \\(get-objectives)
    \\(push 1)
    \\(assert (>= x 5))
    \\(check-sat)
    \\(get-objectives)
    \\(pop 1)
    \\(pop 1)
;
const audit_v3_b1_3 =
    \\(set-logic QF_LIA)
    \\(declare-const x Int)
    \\(declare-const y Int)
    \\(assert (and (>= x 0) (<= x 10) (>= y 0) (<= y 10) (>= (+ x y) 1)))
    \\(minimize (+ (* 100 x) y))
    \\(check-sat)
    \\(push 1)
    \\(assert (= y 0))
    \\(check-sat)
    \\(pop 1)
;
const audit_v3_b1_4 =
    \\(set-logic QF_LIA)
    \\(declare-const p Bool)
    \\(declare-const q Bool)
    \\(assert (or (not p) (not q)))
    \\(assert-soft p :weight 100)
    \\(assert-soft q :weight 1)
    \\(check-sat)
    \\(push 1)
    \\(assert (not p))
    \\(check-sat)
    \\(pop 1)
;
const audit_v3_b2_1 =
    \\(set-option :produce-unsat-cores true)
    \\(set-logic QF_LIA)
    \\(declare-const x Int)
    \\(assert (and (>= x 0) (<= x 10)))
    \\(assert (! (>= x 20) :named impossible))
    \\(minimize x)
    \\(check-sat)
    \\(get-objectives)
    \\(get-model)
;
const audit_v3_b2_2 =
    \\(set-logic QF_LIA)
    \\(declare-const p Bool)
    \\(assert-soft p :weight 100)
    \\(check-sat-assuming ((not p)))
    \\(get-objectives)
    \\(get-model)
;

test "v1.10 v3 all six exact OMT MaxSMT independent audit counterexamples" {
    const a = testing.allocator;
    try expectScript(a, audit_v3_b1_1, "sat\n(objectives\n  (soft-penalty 1)\n)\n" ++
        "(model\n  (define-fun p () Bool true)\n)\nsat\n(objectives\n  (soft-penalty 100)\n)\n" ++
        "(model\n  (define-fun p () Bool false)\n)\n");
    try expectScript(a, audit_v3_b1_2, "sat\n(objectives\n  (obj!0 2)\n  (obj!1 4)\n)\n" ++
        "sat\n(objectives\n  (obj!0 5)\n  (obj!1 4)\n)\n");
    try expectScript(a, audit_v3_b1_3, "sat\nsat\n");
    try expectScript(a, audit_v3_b1_4, "sat\nsat\n");
    // The exact script asks for a model of UNSAT: the check must be UNSAT,
    // and the invalid get-model must fail rather than fabricate x = 0.
    var runner = try smtlib.SmtLibRunner.init(a);
    defer runner.deinit();
    try testing.expectError(error.NoModelAvailable, runner.execToString(audit_v3_b2_1));
    try testing.expectEqual(.unsat, runner.last_result.?);
    const core = try runner.execToString("(get-unsat-core)");
    defer a.free(core);
    try testing.expectEqualStrings("(impossible)\n", core);
    try testing.expectEqual(@as(usize, 0), runner.smt.sat.scope_lits.items.len);
    try expectScript(a, audit_v3_b2_2, "sat\n(objectives\n  (soft-penalty 100)\n)\n" ++
        "(model\n  (define-fun p () Bool false)\n)\n");
}

const v3_sequential_models =
    \\(set-logic QF_LIA)
    \\(declare-const p Bool)
    \\(declare-const q Bool)
    \\(assert (not (and p q)))
    \\(assert-soft p :weight 100)
    \\(assert-soft q :weight 1)
    \\(check-sat)
    \\(get-value (p q))
    \\(assert (not p))
    \\(check-sat)
    \\(get-objectives)
    \\(get-value (p q))
    \\(get-model)
    \\(check-sat)
    \\(get-value (p q))
;
const v3_sequential_omt =
    \\(set-logic QF_LIA)
    \\(declare-const x Int)
    \\(declare-const y Int)
    \\(assert (and (>= x 0) (<= x 10) (>= y 0) (<= y 10) (>= (+ x y) 1)))
    \\(minimize (+ (* 100 x) y))
    \\(check-sat)
    \\(get-value (x y))
    \\(assert (= y 0))
    \\(check-sat)
    \\(get-objectives)
    \\(get-value (x y))
    \\(get-model)
;
const v3_assumed_omt =
    \\(set-option :produce-unsat-cores true)
    \\(set-logic QF_LIA)
    \\(declare-const x Int)
    \\(declare-const flag Bool)
    \\(assert (and (>= x 0) (<= x 10)))
    \\(assert (! (=> flag (>= x 5)) :named guarded))
    \\(minimize x)
    \\(check-sat-assuming (flag))
    \\(get-objectives)
    \\(get-value (flag x))
    \\(check-sat)
    \\(get-objectives)
    \\(get-value (flag x))
;
const v3_mixed_models =
    \\(set-logic ALL)
    \\(declare-const p Bool)
    \\(declare-const x Int)
    \\(declare-const b (_ BitVec 8))
    \\(assert (and (>= x 0) (<= x 10)))
    \\(assert (= b (ite p #xa5 #x5a)))
    \\(assert-soft p :weight 100)
    \\(minimize (ite p 10 0))
    \\(minimize x)
    \\(check-sat)
    \\(get-objectives)
    \\(get-value (p x b (bvadd b #x01)))
    \\(get-model)
    \\(push 1)
    \\(assert (not p))
    \\(assert (>= x 5))
    \\(check-sat)
    \\(get-objectives)
    \\(get-value (p x b))
    \\(pop 1)
    \\(check-sat)
    \\(get-value (p x b))
;
const v3_assumption_core =
    \\(set-option :produce-unsat-cores true)
    \\(set-logic QF_LIA)
    \\(declare-const p Bool)
    \\(assert (! p :named force))
    \\(assert-soft (not p) :weight 7)
    \\(check-sat-assuming ((not p)))
    \\(get-unsat-core)
    \\(check-sat)
    \\(get-objectives)
    \\(get-value (p))
;
const v3_omt_core =
    \\(set-option :produce-unsat-cores true)
    \\(set-logic QF_LIA)
    \\(declare-const x Int)
    \\(assert (and (>= x 0) (<= x 10)))
    \\(minimize 0)
    \\(push 1)
    \\(assert (! (>= x 20) :named impossible))
    \\(check-sat)
    \\(get-unsat-core)
    \\(pop 1)
    \\(check-sat)
    \\(get-objectives)
;

test "v1.10 v3 sequential solves retain winning models without permanent hardening" {
    try expectScript(testing.allocator, v3_sequential_models, "sat\n((p true)\n (q false))\n" ++
        "sat\n(objectives\n  (soft-penalty 100)\n)\n((p false)\n (q true))\n" ++
        "(model\n  (define-fun p () Bool false)\n  (define-fun q () Bool true)\n)\n" ++
        "sat\n((p false)\n (q true))\n");
    try expectScript(testing.allocator, v3_sequential_omt, "sat\n((x 0)\n (y 1))\n" ++
        "sat\n(objectives\n  (obj!0 100)\n)\n((x 1)\n (y 0))\n" ++
        "(model\n  (define-fun x () Int 1)\n  (define-fun y () Int 0)\n)\n");
    try expectScript(testing.allocator, v3_assumed_omt, "sat\n(objectives\n  (obj!0 5)\n)\n" ++
        "((flag true)\n (x 5))\nsat\n(objectives\n  (obj!0 0)\n)\n((flag false)\n (x 0))\n");
}

test "v1.10 v3 mixed MaxSMT OMT Bool Int BV model snapshots and lexicographic priority" {
    try expectScript(testing.allocator, v3_mixed_models, "sat\n(objectives\n  (soft-penalty 0)\n  (obj!0 10)\n  (obj!1 0)\n)\n" ++
        "((p true)\n (x 0)\n (b (_ bv165 8))\n ((bvadd b #x01) (_ bv166 8)))\n" ++
        "(model\n  (define-fun p () Bool true)\n  (define-fun x () Int 0)\n  (define-fun b () (_ BitVec 8) (_ bv165 8))\n)\n" ++
        "sat\n(objectives\n  (soft-penalty 100)\n  (obj!0 0)\n  (obj!1 5)\n)\n" ++
        "((p false)\n (x 5)\n (b (_ bv90 8)))\nsat\n((p true)\n (x 0)\n (b (_ bv165 8)))\n");
}

const v3_wide_models =
    \\(set-logic QF_BV)
    \\(declare-const w (_ BitVec 128))
    \\(assert-soft (= w (_ bv1 128)) :weight 7)
    \\(check-sat)
    \\(get-value (w))
    \\(get-model)
    \\(assert (= w (_ bv2 128)))
    \\(check-sat)
    \\(get-value (w))
    \\(get-objectives)
;
fn wideOptimizedModels(a: Allocator) !void {
    try expectScript(a, v3_wide_models, "sat\n((w (_ bv1 128)))\n" ++
        "(model\n  (define-fun w () (_ BitVec 128) (_ bv1 128))\n)\n" ++
        "sat\n((w (_ bv2 128)))\n(objectives\n  (soft-penalty 7)\n)\n");
}
test "v1.10 v3 retained 128-bit propagation witnesses across internal pops and exhaustive OOM" {
    try wideOptimizedModels(testing.allocator);
    try testing.checkAllAllocationFailures(testing.allocator, wideOptimizedModels, .{});
}

fn optimizedCores(a: Allocator) !void {
    try expectScript(a, v3_assumption_core, "unsat\n(force (not p))\nsat\n" ++
        "(objectives\n  (soft-penalty 7)\n)\n((p true))\n");
    try expectScript(a, v3_omt_core, "unsat\n(impossible)\nsat\n(objectives\n  (obj!0 0)\n)\n");
}
test "v1.10 v3 optimization hard assumptions and clean UNSAT core reconstruction" {
    try optimizedCores(testing.allocator);
}

fn directMaxRepeated(a: Allocator) !void {
    const smt_mod = @import("smt.zig");
    const sat_mod = @import("sat.zig");
    const omt_mod = @import("omt.zig");
    var s = try smt_mod.SmtSolver.init(a);
    defer s.deinit();
    const p = try s.newBoolVar();
    const q = try s.newBoolVar();
    try s.assertClause(&.{ sat_mod.neg(p), sat_mod.neg(q) });
    var opt = omt_mod.MaxSmtOptimizer.init(a, &s);
    defer opt.deinit();
    try opt.addSoft(p, 100);
    try opt.addSoft(q, 1);
    // Keep a caller-owned scope active too.
    try s.push();
    for (0..3) |i| {
        var result = if (i == 2) try opt.solveLinearSearch() else try opt.solve();
        defer result.deinit(a);
        try testing.expect(result == .optimal);
        try testing.expectEqual(@as(u64, if (i == 0) 1 else 100), result.optimal.cost);
        try testing.expectEqual(i == 0, s.getBoolValue(p));
        try testing.expectEqual(i != 0, s.getBoolValue(q));
        try testing.expectEqual(s.getBoolValue(p), result.optimal.satisfied[0]);
        try testing.expectEqual(s.getBoolValue(q), result.optimal.satisfied[1]);
        try testing.expectEqual(@as(usize, 1), s.sat.scope_lits.items.len);
        if (i == 0) try s.assertLit(sat_mod.neg(p));
    }
    try s.pop();
    try testing.expect(s.last_opt_sat_model == null);
    var again = try opt.solve();
    defer again.deinit(a);
    try testing.expectEqual(@as(u64, 1), again.optimal.cost);
    try s.assertLit(sat_mod.neg(p));
    try s.assertLit(sat_mod.neg(q));
    try testing.expectEqual(.sat, try s.checkSat());
}

fn directOmtRepeated(a: Allocator) !void {
    const smt_mod = @import("smt.zig");
    const omt_mod = @import("omt.zig");
    var s = try smt_mod.SmtSolver.init(a);
    defer s.deinit();
    const x = try s.newIntVar();
    const y = try s.newIntVar();
    for ([_]u32{ x, y }) |v| {
        try s.assertLit(try s.mkLiaGe(&.{.{ .var_id = v, .coeff = 1 }}, 0));
        try s.assertLit(try s.mkLiaLe(&.{.{ .var_id = v, .coeff = 1 }}, 1));
    }
    try s.assertLit(try s.mkLiaGe(&.{ .{ .var_id = x, .coeff = 1 }, .{ .var_id = y, .coeff = 1 } }, 1));
    var opt = omt_mod.OmtOptimizer.init(a, &s);
    defer opt.deinit();
    var terms = [_]lia.Term{ .{ .var_id = x, .coeff = 100 }, .{ .var_id = y, .coeff = 1 } };
    try opt.addObjective(.minimize, &terms, 0);
    try opt.addObjective(.maximize, &.{.{ .var_id = y, .coeff = 1 }}, 0);
    for (0..2) |i| {
        const results = try opt.solveLexicographic();
        defer a.free(results);
        try testing.expectEqual(@as(i128, if (i == 0) 1 else 100), results[0].optimal);
        try testing.expectEqual(@as(i128, if (i == 0) 1 else 0), results[1].optimal);
        try testing.expectEqual(@as(i128, @intCast(i)), s.getIntValue(x));
        try testing.expectEqual(@as(i128, if (i == 0) 1 else 0), s.getIntValue(y));
        try testing.expectEqual(@as(usize, 0), s.sat.scope_lits.items.len);
        if (i == 0) try s.assertLit(try s.mkLiaEq(&.{.{ .var_id = y, .coeff = 1 }}, 0));
    }
    const linear = try opt.optimizeOneLinearSearch(.{ .direction = .minimize, .terms = &terms });
    try testing.expectEqual(@as(i128, 100), linear.optimal);
    try testing.expectEqual(@as(i128, 1), s.getIntValue(x));
    try testing.expectEqual(@as(usize, 0), s.sat.scope_lits.items.len);
    try testing.expectEqual(.sat, try s.checkSat());
}
test "v1.10 v3 direct Zig RC2 linear-search and lexicographic APIs never pollute callers" {
    try directMaxRepeated(testing.allocator);
    try directOmtRepeated(testing.allocator);
}

fn retainedModelLifetime(a: Allocator) !void {
    var r = try smtlib.SmtLibRunner.init(a);
    defer r.deinit();
    try r.assertSmtlib("(declare-const p Bool) (assert-soft p :weight 2)");
    try testing.expectEqual(.sat, try r.checkSat());
    try testing.expect(r.smt.last_opt_sat_model != null);
    const value = try r.evalModelValueToString("p");
    defer a.free(value);
    try testing.expectEqualStrings("true", value);
    try r.push();
    try testing.expect(r.smt.last_opt_sat_model == null);
    try testing.expectError(error.NoModelAvailable, r.evalModelValueToString("p"));
    try r.assertSmtlib("(not p)");
    try testing.expectEqual(.sat, try r.checkSat());
    const inner = try r.evalModelValueToString("p");
    defer a.free(inner);
    try testing.expectEqualStrings("false", inner);
    try r.pop();
    try testing.expect(r.smt.last_opt_sat_model == null);
    try testing.expectError(error.NoModelAvailable, r.evalModelValueToString("p"));
    try testing.expectEqual(.sat, try r.checkSat());
    try r.assertSmtlib("(not p)");
    try testing.expect(r.smt.last_opt_sat_model == null);
    try testing.expectError(error.NoModelAvailable, r.evalModelValueToString("p"));
    try testing.expectEqual(.sat, try r.checkSat());
    try r.reset();
    try testing.expect(r.smt.last_opt_sat_model == null);
    try testing.expectError(error.NoModelAvailable, r.evalModelValueToString("p"));
}

test "v1.10 v3 retained optimization model invalidation on mutation push pop solve reset" {
    try retainedModelLifetime(testing.allocator);
}

test "v1.10 v3 exhaustive optimization scope model and core allocation failure cleanup" {
    try testing.checkAllAllocationFailures(testing.allocator, directMaxRepeated, .{});
    try testing.checkAllAllocationFailures(testing.allocator, directOmtRepeated, .{});
    try testing.checkAllAllocationFailures(testing.allocator, retainedModelLifetime, .{});
    try testing.checkAllAllocationFailures(testing.allocator, optimizedCores, .{});
}

test "v1.10 v3 explicit empty Alethe premises are invalid while omission remains valid" {
    const prefix = "(assume h0 b0)\n(assume h1 (not b0))\n";
    try testing.expect(try proof_io.verifyProofBuffer(testing.allocator, prefix ++ "(step t0 (cl) :rule rup)\n"));
    try testing.expectError(error.InvalidFormat, proof_io.deserializeAlethe(testing.allocator, prefix ++ "(step t0 (cl) :rule rup :premises ())\n"));
}

// Verbatim b92b report scripts: inspection must not lower fresh solver terms.
const audit_v4_b1_lia =
    \\(set-logic QF_LIA)
    \\(declare-const x Int)
    \\(declare-const y Int)
    \\(assert (and (>= x 2) (<= x 10) (>= y 3) (<= y 10)))
    \\(minimize (+ x y))
    \\(check-sat)
    \\(get-value (x y))
    \\(get-value ((= x y)))
    \\(get-value (x y))
    \\(get-model)
;
const audit_v4_b1_uf =
    \\(set-logic QF_UFLIA)
    \\(declare-const x Int)
    \\(declare-const y Int)
    \\(declare-fun f (Int) Int)
    \\(assert (and (>= x 1) (<= x 5) (>= y 1) (<= y 5)))
    \\(assert (= (f x) 10))
    \\(assert (= (f y) 20))
    \\(minimize (+ x y))
    \\(check-sat)
    \\(get-objectives)
    \\(get-value (x y (f x) (f y) (= x y)))
    \\(get-model)
;
const audit_v4_b2_or =
    \\(set-logic QF_LIA)
    \\(declare-const p Bool)
    \\(declare-const q Bool)
    \\(assert-soft (not p) :weight 10)
    \\(assert-soft (not q) :weight 10)
    \\(check-sat)
    \\(get-value (p q (or p q) (xor p q)))
;
const audit_v4_b2_and =
    \\(set-logic QF_LIA)
    \\(declare-const p Bool)
    \\(declare-const q Bool)
    \\(assert (not (and p q)))
    \\(assert-soft p :weight 100)
    \\(assert-soft q :weight 1)
    \\(check-sat)
    \\(get-value (p q (and p (not q))))
;
const audit_v4_b2_bv =
    \\(set-logic QF_BV)
    \\(declare-const a (_ BitVec 8))
    \\(declare-const b (_ BitVec 8))
    \\(assert (= a #x05))
    \\(assert-soft (= b #x03) :weight 10)
    \\(check-sat)
    \\(get-value (a b (bvadd a b) (bvult b a) (= (bvadd a b) #x08)))
;
const audit_v4_b2_wide =
    \\(set-logic QF_BV)
    \\(declare-const w (_ BitVec 128))
    \\(assert-soft (= w (_ bv1 128)) :weight 7)
    \\(check-sat)
    \\(get-value (w (bvult w (_ bv5 128))))
;
const v4_mixed_inspection =
    \\(set-logic ALL)
    \\(declare-const p Bool)
    \\(declare-const x Int)
    \\(declare-const y Int)
    \\(declare-const b (_ BitVec 8))
    \\(declare-const w (_ BitVec 128))
    \\(declare-sort U 0)
    \\(declare-const u1 U)
    \\(declare-const u2 U)
    \\(assert (and (>= x 2) (<= x 10) (>= y 3) (<= y 10)))
    \\(assert (= w (_ bv42 128)))
    \\(assert-soft p :weight 100)
    \\(assert-soft (= b #xa5) :weight 50)
    \\(assert-soft (= u1 u2) :weight 25)
    \\(minimize (+ x y))
    \\(check-sat)
    \\(get-value (p x y b w u1 u2))
    \\(get-value ((= x y) (ite p x y) (abs (- x)) (div (- y) 2) (mod (- y) 2) ((_ divisible 3) y)))
    \\(get-value (p x y b w u1 u2))
    \\(get-model)
;
const v4_pop_plain =
    \\(set-logic QF_LIA)
    \\(declare-const x Int)
    \\(push 1)
    \\(assert (= x 7))
    \\(check-sat)
    \\(get-model)
    \\(pop 1)
    \\(get-model)
;
const v4_saturated_weights =
    \\(set-logic QF_LIA)
    \\(declare-const p Bool)
    \\(declare-const q Bool)
    \\(assert (not p))
    \\(assert (not q))
    \\(assert-soft p :weight 10000000000000000000)
    \\(assert-soft q :weight 10000000000000000000)
    \\(check-sat)
    \\(get-objectives)
    \\(get-value (p q (or p q)))
;

fn inspectionFingerprint(r: *const smtlib.SmtLibRunner) u64 {
    var hash = std.hash.Wyhash.init(0x1104);
    const s = &r.smt;
    const counts = [_]usize{
        s.sat.assigns.items.len,     s.sat.clauses.items.len,     s.sat.trail.items.len,     s.sat.trail_lim.items.len,
        s.sat.scope_lits.items.len,  s.euf.nodes.items.len,       s.euf.arg_pool.items.len,  s.lia_atoms.items.len,
        s.bv.aig.nodes.items.len,    s.bv.aig.sat_map.items.len,  s.bv_prop.nodes.items.len, s.arrays.stores.items.len,
        s.arrays.selects.items.len,  s.strings.terms.items.len,   r.nra_atoms.items.len,     r.nra_solver.vars.items.len,
        r.fp_engine.nodes.items.len, r.fp_engine.atoms.items.len, r.fun_list.items.len,      r.defined_fun_list.items.len,
        r.word_arrays.items.len,
    };
    hash.update(std.mem.asBytes(&counts));
    hash.update(s.sat.assigns.items);
    hash.update(std.mem.sliceAsBytes(s.sat.trail.items));
    hash.update(std.mem.sliceAsBytes(s.sat.scope_lits.items));
    hash.update(std.mem.sliceAsBytes(s.bv.aig.model_scratch.items));
    if (s.last_opt_sat_model) |values| hash.update(values);
    if (s.last_opt_euf_model) |values| hash.update(std.mem.sliceAsBytes(values));
    if (s.last_bv_prop_model) |values| hash.update(std.mem.sliceAsBytes(values));
    for (r.fun_list.items) |decl| {
        if (decl.const_int_var) |variable| {
            const value = s.getIntValue(variable);
            hash.update(std.mem.asBytes(&value));
        }
    }
    return hash.final();
}

fn expectReadValue(r: *const smtlib.SmtLibRunner, text: []const u8, expected: []const u8) !void {
    const before = inspectionFingerprint(r);
    const value = r.evalModelValueToString(text) catch |err| {
        try testing.expectEqual(before, inspectionFingerprint(r));
        return err;
    };
    defer r.allocator.free(value);
    try testing.expectEqualStrings(expected, value);
    try testing.expectEqual(before, inspectionFingerprint(r));
}

test "v1.10 v4 exact b92b integer UF Boolean and BV counterexamples" {
    const a = testing.allocator;
    try expectScript(a, audit_v4_b1_lia, "sat\n((x 2)\n (y 3))\n(((= x y) false))\n((x 2)\n (y 3))\n" ++
        "(model\n  (define-fun x () Int 2)\n  (define-fun y () Int 3)\n)\n");
    try expectScript(a, audit_v4_b2_or, "sat\n((p false)\n (q false)\n ((or p q) false)\n ((xor p q) false))\n");
    try expectScript(a, audit_v4_b2_and, "sat\n((p true)\n (q false)\n ((and p (not q)) true))\n");
    try expectScript(a, audit_v4_b2_bv, "sat\n((a (_ bv5 8))\n (b (_ bv3 8))\n ((bvadd a b) (_ bv8 8))\n ((bvult b a) true)\n ((= (bvadd a b) #x08) true))\n");
    try expectScript(a, audit_v4_b2_wide, "sat\n((w (_ bv1 128))\n ((bvult w (_ bv5 128)) true))\n");
    var r = try smtlib.SmtLibRunner.init(a);
    defer r.deinit();
    const out = try r.execToString(audit_v4_b1_uf);
    defer a.free(out);
    try expectReadValue(&r, "(+ x y)", "3");
    try expectReadValue(&r, "(= x y)", "false");
    try expectReadValue(&r, "(and (>= x 1) (>= y 1) (<= x 5) (<= y 5))", "true");
    try expectReadValue(&r, "(f (+ x 0))", "10");
    try expectReadValue(&r, "(f (+ y 0))", "20");
}

test "v1.10 v4 mixed winning model stays bit-identical through compound queries" {
    const a = testing.allocator;
    var r = try smtlib.SmtLibRunner.init(a);
    defer r.deinit();
    const out = try r.execToString(v4_mixed_inspection);
    defer a.free(out);
    const before = try r.execToString("(get-model)");
    defer a.free(before);
    const queries = [_][2][]const u8{
        .{ "(= x y)", "false" },                                                                                .{ "(= u1 u2)", "true" },           .{ "(ite p x y)", "2" },
        .{ "(abs (- x))", "2" },                                                                                .{ "(div (- y) 2)", "(- 2)" },      .{ "(mod (- y) 2)", "1" },
        .{ "(div y (- 2))", "(- 1)" },                                                                          .{ "(mod y (- 2))", "1" },          .{ "(div (- y) (- 2))", "2" },
        .{ "(mod (- y) (- 2))", "1" },                                                                          .{ "((_ divisible 3) y)", "true" }, .{ "((_ divisible 3) x)", "false" },
        .{ "(and p (= x 2) (= y 3) (<= x 4) (< x y) (>= y x) (> y x) (= b #xa5) (= w (_ bv42 128)))", "true" }, .{ "(or false false)", "false" },   .{ "(xor true false true)", "false" },
        .{ "(=> p false p)", "true" },                                                                          .{ "(distinct x y 4)", "true" },
    };
    for (queries) |q| try expectReadValue(&r, q[0], q[1]);
    const hash = inspectionFingerprint(&r);
    try testing.expectError(error.UnsupportedTerm, r.evalModelValueToString("(forall ((t Int)) (= t t))"));
    try testing.expectEqual(hash, inspectionFingerprint(&r));
    const after = try r.execToString("(get-model)");
    defer a.free(after);
    try testing.expectEqualStrings(before, after);
    try testing.expectEqual(hash, inspectionFingerprint(&r));
}

test "v1.10 v4 read-only let define-fun exact Int Real and large arithmetic" {
    const a = testing.allocator;
    var r = try smtlib.SmtLibRunner.init(a);
    defer r.deinit();
    try r.assertSmtlib("(set-logic ALL) (declare-const x Int) (declare-const y Int) (declare-const z Real) " ++
        "(assert (= x 2)) (assert (= y 3)) (assert (= z (/ 1.0 3.0))) " ++
        "(define-fun f ((v Int)) Int (+ v x)) (define-fun g () Bool (<= x y))");
    try testing.expectEqual(.sat, try r.checkSatDirect());
    const queries = [_][2][]const u8{
        .{ "(let ((x 10) (q x)) (+ x q))", "12" },
        .{ "(let ((x 10)) (f 1))", "3" },
        .{ "(let ((x 10)) (let ((x (+ x 1))) x))", "11" },
        .{ "(f (ite g x y))", "4" },
        .{ "(and g (= (* z 3.0) 1.0))", "true" },
        .{ "(to_int (- (/ 5.0 2.0)))", "(- 3)" },
        .{ "(is_int (/ 6.0 2.0))", "true" },
        .{ "(is_int (/ 5.0 2.0))", "false" },
        .{ "(= (to_real x) 2.0)", "true" },
        .{ "(+ 170141183460469231731687303715884105727 1)", "170141183460469231731687303715884105728" },
        .{ "(div (- 170141183460469231731687303715884105728) 3)", "(- 56713727820156410577229101238628035243)" },
        .{ "(mod (- 170141183460469231731687303715884105728) 3)", "1" },
        .{ "(= (+ (/ 1.0 3.0) (/ 2.0 3.0)) 1.0)", "true" },
    };
    for (queries) |q| try expectReadValue(&r, q[0], q[1]);
}

test "v1.10 v4 full-width read-only BV arithmetic bitwise shifts and indexed operators" {
    const a = testing.allocator;
    var r = try smtlib.SmtLibRunner.init(a);
    defer r.deinit();
    try testing.expectEqual(.sat, try r.checkSatDirect());
    const queries = [_][2][]const u8{
        .{ "(bvadd #xff #x02)", "(_ bv1 8)" },                                                                                                .{ "(bvsub #x00 #x01)", "(_ bv255 8)" },
        .{ "(bvmul #xff #x02)", "(_ bv254 8)" },                                                                                              .{ "(bvneg #x80)", "(_ bv128 8)" },
        .{ "(bvnot #xf0)", "(_ bv15 8)" },                                                                                                    .{ "(bvand #xaa #x55)", "(_ bv0 8)" },
        .{ "(bvor #xa0 #x05)", "(_ bv165 8)" },                                                                                               .{ "(bvxor #xa5 #xff)", "(_ bv90 8)" },
        .{ "(bvnand #xff #xf0)", "(_ bv15 8)" },                                                                                              .{ "(bvnor #xa0 #x05)", "(_ bv90 8)" },
        .{ "(bvxnor #xaa #x55)", "(_ bv0 8)" },                                                                                               .{ "(bvcomp #x05 #x05)", "(_ bv1 1)" },
        .{ "(bvudiv #x0f #x02)", "(_ bv7 8)" },                                                                                               .{ "(bvurem #x0f #x02)", "(_ bv1 8)" },
        .{ "(bvudiv #x04 #x00)", "(_ bv255 8)" },                                                                                             .{ "(bvurem #x04 #x00)", "(_ bv4 8)" },
        .{ "(bvsdiv #xf9 #x03)", "(_ bv254 8)" },                                                                                             .{ "(bvsrem #xf9 #x03)", "(_ bv255 8)" },
        .{ "(bvsmod #xf9 #x03)", "(_ bv2 8)" },                                                                                               .{ "(bvsmod #x07 #xfd)", "(_ bv254 8)" },
        .{ "(bvshl #x81 #x08)", "(_ bv0 8)" },                                                                                                .{ "(bvlshr #x81 #x01)", "(_ bv64 8)" },
        .{ "(bvashr #x81 #x08)", "(_ bv255 8)" },                                                                                             .{ "(bvashr #x81 #x01)", "(_ bv192 8)" },
        .{ "((_ extract 7 4) #xa5)", "(_ bv10 4)" },                                                                                          .{ "(concat #xa #x5)", "(_ bv165 8)" },
        .{ "((_ zero_extend 4) #xf)", "(_ bv15 8)" },                                                                                         .{ "((_ sign_extend 4) #xf)", "(_ bv255 8)" },
        .{ "((_ repeat 2) #xa5)", "(_ bv42405 16)" },                                                                                         .{ "((_ rotate_left 9) #x81)", "(_ bv3 8)" },
        .{ "((_ rotate_right 9) #x81)", "(_ bv192 8)" },                                                                                      .{ "((_ int2bv 8) (- 1))", "(_ bv255 8)" },
        .{ "(bv2nat #xff)", "255" },                                                                                                          .{ "(sbv_to_int #xff)", "(- 1)" },
        .{ "(and (bvult #x01 #xff) (bvule #xff #xff) (bvugt #xff #x01) (bvuge #xff #xff))", "true" },                                         .{ "(and (bvslt #xff #x01) (bvsle #xff #xff) (bvsgt #x01 #xff) (bvsge #x01 #x01))", "true" },
        .{ "(bvredand #xff)", "(_ bv1 1)" },                                                                                                  .{ "(bvredor #x00)", "(_ bv0 1)" },
        .{ "(bvredxor #x07)", "(_ bv1 1)" },                                                                                                  .{ "(bvadd (_ bv340282366920938463463374607431768211455 128) (_ bv1 128))", "(_ bv0 128)" },
        .{ "(bvashr (_ bv170141183460469231731687303715884105728 128) (_ bv128 128))", "(_ bv340282366920938463463374607431768211455 128)" }, .{ "(bvsdiv (_ bv170141183460469231731687303715884105728 128) (_ bv340282366920938463463374607431768211455 128))", "(_ bv170141183460469231731687303715884105728 128)" },
        .{ "(concat (_ bv18446744073709551615 64) (_ bv18446744073709551615 64))", "(_ bv340282366920938463463374607431768211455 128)" },     .{ "((_ zero_extend 120) #xa5)", "(_ bv165 128)" },
        .{ "((_ sign_extend 120) #xff)", "(_ bv340282366920938463463374607431768211455 128)" },
    };
    for (queries) |q| try expectReadValue(&r, q[0], q[1]);
}

test "v1.10 v4 read-only array string datatype and FP model inspection" {
    const a = testing.allocator;
    var r = try smtlib.SmtLibRunner.init(a);
    defer r.deinit();
    try r.assertSmtlib("(set-logic ALL) (declare-const arr (Array Int Int)) (declare-const s String) " ++
        "(declare-datatype D ((empty) (box (content Int)))) (declare-const d D) " ++
        "(assert (= (select arr 2) 9)) (assert (= s \"aba\")) (assert (= d (box 7)))");
    try testing.expectEqual(.sat, try r.checkSatDirect());
    const queries = [_][2][]const u8{
        .{ "(select arr (+ 1 1))", "9" },                                                             .{ "(select (store arr 2 8) 2)", "8" },
        .{ "(select (store arr 3 8) 2)", "9" },                                                       .{ "(select ((as const (Array Int Int)) 6) 5)", "6" },
        .{ "(= (store ((as const (Array Int Int)) 6) 5 6) ((as const (Array Int Int)) 6))", "true" }, .{ "(select ((_ map +) ((as const (Array Int Int)) 2) ((as const (Array Int Int)) 3)) 7)", "5" },
        .{ "s", "\"aba\"" },                                                                          .{ "(str.++ s \"!\")", "\"aba!\"" },
        .{ "(str.len s)", "3" },                                                                      .{ "(str.substr s 1 2)", "\"ba\"" },
        .{ "(str.indexof s \"a\" 1)", "2" },                                                          .{ "(str.replace s \"a\" \"x\")", "\"xba\"" },
        .{ "(str.replace_all s \"a\" \"x\")", "\"xbx\"" },                                            .{ "(str.in_re s (re.++ (str.to_re \"a\") (re.* (re.union (str.to_re \"a\") (str.to_re \"b\")))))", "true" },
        .{ "(str.contains s \"ba\")", "true" },                                                       .{ "(str.to_int \"123\")", "123" },
        .{ "(content d)", "7" },                                                                      .{ "((_ is box) d)", "true" },
        .{ "(= d (box 7))", "true" },
    };
    for (queries) |q| try expectReadValue(&r, q[0], q[1]);
    var f = try smtlib.SmtLibRunner.init(a);
    defer f.deinit();
    try f.assertSmtlib("(set-logic QF_FP) (declare-const f (_ FloatingPoint 8 24)) (assert (= f ((_ to_fp 8 24) #x3fc00000)))");
    try testing.expectEqual(.sat, try f.checkSatDirect());
    try expectReadValue(&f, "(fp.eq f ((_ to_fp 8 24) #x3fc00000))", "true");
    try expectReadValue(&f, "(fp.isNormal f)", "true");
    try expectReadValue(&f, "(fp.to_ieee_bv (fp.add RNE f f))", "(_ bv1077936128 32)");
}

test "v1.10 v4 pop invalidates every engine and extreme weights saturate" {
    const a = testing.allocator;
    var r = try smtlib.SmtLibRunner.init(a);
    defer r.deinit();
    try testing.expectError(error.NoModelAvailable, r.execToString(v4_pop_plain));
    try testing.expect(r.last_result == null);
    try testing.expectError(error.NoModelAvailable, r.evalModelValueToString("x"));
    try expectScript(a, v4_saturated_weights, "sat\n(objectives\n  (soft-penalty 18446744073709551615)\n)\n" ++
        "((p false)\n (q false)\n ((or p q) false))\n");
    try expectScript(a, "(declare-const p Bool) (assert (not p)) " ++
        "(assert-soft p :weight 10000000000000000000) (assert-soft p :weight 10000000000000000000) " ++
        "(check-sat) (get-objectives)", "sat\n(objectives\n  (soft-penalty 18446744073709551615)\n)\n");

    // The linear-search API and later lexicographic objectives obey the same
    // saturating penalty semantics, without excluding feasible hard models.
    const smt_mod = @import("smt.zig");
    const omt_mod = @import("omt.zig");
    const sat_mod = @import("sat.zig");
    var s = try smt_mod.SmtSolver.init(a);
    defer s.deinit();
    const p = try s.newBoolVar();
    try s.assertLit(sat_mod.neg(p));
    var opt = omt_mod.MaxSmtOptimizer.init(a, &s);
    defer opt.deinit();
    try opt.addSoft(p, 10000000000000000000);
    try opt.addSoft(p, 10000000000000000000);
    var result = try opt.solveLinearSearch();
    defer result.deinit(a);
    try testing.expect(result == .optimal);
    try testing.expectEqual(std.math.maxInt(u64), result.optimal.cost);
    try testing.expect(!s.getBoolValue(p));
    try testing.expectEqual(@as(usize, 0), s.sat.scope_lits.items.len);
    try expectScript(a, "(declare-const p Bool) (declare-const x Int) (assert (not p)) " ++
        "(assert (and (>= x 2) (<= x 4))) (assert-soft p :weight 10000000000000000000) " ++
        "(assert-soft p :weight 10000000000000000000) (minimize x) " ++
        "(check-sat) (get-objectives) (get-value (p x))", "sat\n(objectives\n  (soft-penalty 18446744073709551615)\n  (obj!0 2)\n)\n((p false)\n (x 2))\n");
    // Integer OMT remains exact above u64::max instead of using capped RC2.
    try expectScript(a, "(declare-const x Int) (declare-const y Int) " ++
        "(assert (and (>= x 2) (<= x 4) (>= y 3) (<= y 4))) " ++
        "(minimize (+ (* 10000000000000000000 x) y)) (check-sat) (get-objectives) (get-value (x y))", "sat\n(objectives\n  (obj!0 20000000000000000003)\n)\n((x 2)\n (y 3))\n");
}

fn queryAllocationFailures(allocator: Allocator, runner: *const smtlib.SmtLibRunner) !void {
    // The view borrows all solver/model data and owns no part of it. Only
    // parsing/evaluation/output allocations use the injected allocator.
    var view = runner.*;
    view.allocator = allocator;
    const before = inspectionFingerprint(runner);
    defer std.debug.assert(before == inspectionFingerprint(runner));
    const value = try view.evalModelValueToString("(let ((z (ite p (+ x 1) y))) (and (= z 3) (= u1 u2) " ++
        "(= (bvadd w (_ bv1 128)) (_ bv43 128)) ((_ divisible 3) z) " ++
        "(= (mod (- y) 2) 1) (= (str.len (str.++ \"a\" \"b\")) 2)))");
    defer allocator.free(value);
    try testing.expectEqualStrings("true", value);
}

test "v1.10 v4 inspection OOM never mutates borrowed winning models" {
    const a = testing.allocator;
    var r = try smtlib.SmtLibRunner.init(a);
    defer r.deinit();
    const out = try r.execToString(v4_mixed_inspection);
    defer a.free(out);
    try testing.checkAllAllocationFailures(a, queryAllocationFailures, .{&r});
    try expectReadValue(&r, "(and p (= x 2) (= y 3) (= b #xa5))", "true");
}

// Exact 2ef7 audit scripts, also extracted by the v5 CLI validator.
const audit_v5_b1_right =
    \\(set-logic QF_DT)
    \\(declare-datatype Either ((left (l Int)) (right (r Int))))
    \\(declare-const e Either)
    \\(assert ((_ is right) e))
    \\(check-sat)
    \\(get-value (e ((_ is left) e) ((_ is right) e)))
;
const audit_v5_b1_not_left =
    \\(set-logic QF_DT)
    \\(declare-datatype Either ((left (l Int)) (right (r Int))))
    \\(declare-const e Either)
    \\(assert (not ((_ is left) e)))
    \\(check-sat)
    \\(get-value (e ((_ is left) e) ((_ is right) e) (or ((_ is left) e) ((_ is right) e))))
;
const audit_v5_b1_pair =
    \\(set-logic QF_DT)
    \\(declare-datatype Pair ((mk (fst Int) (snd Int))))
    \\(declare-const p Pair)
    \\(assert ((_ is mk) p))
    \\(check-sat)
    \\(get-value (p ((_ is mk) p) (is-mk p)))
;
const audit_v5_b1_maxsmt =
    \\(set-logic ALL)
    \\(declare-datatype Either ((left (l Int)) (right (r Int))))
    \\(declare-const e Either)
    \\(assert-soft ((_ is right) e) :weight 10)
    \\(check-sat)
    \\(get-value (e ((_ is left) e) ((_ is right) e)))
;
const audit_v5_b2_int =
    \\(set-logic QF_UFLIA)
    \\(declare-const x Int)
    \\(declare-fun bv_f (Int) Int)
    \\(define-fun bv_inc ((z Int)) Int (+ z 1))
    \\(assert (= x 7))
    \\(assert (= (bv_f x) 42))
    \\(check-sat)
    \\(get-value (x (bv_f x) (bv_inc x)))
;
const audit_v5_b2_bv =
    \\(set-logic QF_UFBV)
    \\(declare-fun bv_custom ((_ BitVec 8) (_ BitVec 8)) (_ BitVec 8))
    \\(assert (= (bv_custom #x01 #x02) #x42))
    \\(check-sat)
    \\(get-value ((bv_custom #x01 #x02)))
;
const audit_v5_b2_datatype =
    \\(declare-datatype Reg ((bv_reg (bv_val Int))))
    \\(declare-const r Reg)
    \\(assert (= r (bv_reg 42)))
    \\(check-sat)
    \\(get-value ((bv_val r) (= r (bv_reg 42))))
;
const audit_v5_b2_prefixes =
    \\(declare-fun str.myfn (Int) Int)
    \\(define-fun re.myfn ((z Int)) Int (+ z 3))
    \\(define-fun fp.myfn ((z Int)) Int (+ z 5))
    \\(assert (= (str.myfn 5) 99))
    \\(check-sat)
    \\(get-value ((str.myfn 5)))
    \\(get-value ((re.myfn 5)))
    \\(get-value ((fp.myfn 5)))
;
const audit_v5_n1_fp =
    \\(set-logic QF_FP)
    \\(declare-const a (_ FloatingPoint 8 24))
    \\(declare-const b (_ FloatingPoint 8 24))
    \\(declare-const c (_ FloatingPoint 8 24))
    \\(assert (= a ((_ to_fp 8 24) RNE 1.0)))
    \\(assert (= b ((_ to_fp 8 24) RNE 2.0)))
    \\(assert (= c ((_ to_fp 8 24) RNE 3.0)))
    \\(assert (fp.lt a b c))
    \\(check-sat)
    \\(get-value ((fp.lt a b c) (fp.leq a b b c) (fp.gt c b a) (fp.geq c b b a) (fp.eq a a a)))
;

test "v1.10 v5 datatype testers read retained tag assignments and singleton constructors" {
    const a = testing.allocator;
    for ([_][]const u8{ audit_v5_b1_right, audit_v5_b1_not_left, audit_v5_b1_maxsmt }) |script| {
        var r = try smtlib.SmtLibRunner.init(a);
        defer r.deinit();
        const out = try r.execToString(script);
        defer a.free(out);
        try testing.expect(std.mem.startsWith(u8, out, "sat\n"));
        const model = try r.execToString("(get-model)");
        defer a.free(model);
        try expectReadValue(&r, "((_ is left) e)", "false");
        try expectReadValue(&r, "((_ is right) e)", "true");
        try expectReadValue(&r, "(is-left e)", "false");
        try expectReadValue(&r, "(is-right e)", "true");
        try expectReadValue(&r, "(let ((v e)) (or ((_ is left) v) ((_ is right) v)))", "true");
        const after = try r.execToString("(get-model)");
        defer a.free(after);
        try testing.expectEqualStrings(model, after);
    }
    for ([_][]const u8{ audit_v5_b1_pair, "(declare-datatype Pair ((mk (fst Int) (snd Int)))) (declare-const p Pair) (check-sat)" }) |script| {
        var r = try smtlib.SmtLibRunner.init(a);
        defer r.deinit();
        const out = try r.execToString(script);
        defer a.free(out);
        try expectReadValue(&r, "((_ is mk) p)", "true");
        try expectReadValue(&r, "(is-mk p)", "true");
    }
}

test "v1.10 v5 user functions macros constructors and selectors keep theory-prefixed names" {
    const a = testing.allocator;
    try expectScript(a, audit_v5_b2_int, "sat\n((x 7)\n ((bv_f x) 42)\n ((bv_inc x) 8))\n");
    try expectScript(a, audit_v5_b2_bv, "sat\n(((bv_custom #x01 #x02) (_ bv66 8)))\n");
    try expectScript(a, audit_v5_b2_datatype, "sat\n(((bv_val r) 42)\n ((= r (bv_reg 42)) true))\n");
    try expectScript(a, audit_v5_b2_prefixes, "sat\n(((str.myfn 5) 99))\n(((re.myfn 5) 8))\n(((fp.myfn 5) 10))\n");
    var r = try smtlib.SmtLibRunner.init(a);
    defer r.deinit();
    const out = try r.execToString(audit_v5_b2_prefixes);
    defer a.free(out);
    try expectReadValue(&r, "(let ((x 5)) (+ (str.myfn x) (re.myfn x) (fp.myfn x)))", "117");
    try expectReadValue(&r, "(bvadd #x01 #x02)", "(_ bv3 8)");
    try expectReadValue(&r, "(str.len (str.++ \"a\" \"b\"))", "2");
    try expectReadValue(&r, "(str.in_re \"a\" (str.to_re \"a\"))", "true");
}

test "v1.10 v5 floating-point predicates evaluate adjacent chains including IEEE edge values" {
    const a = testing.allocator;
    var r = try smtlib.SmtLibRunner.init(a);
    defer r.deinit();
    const out = try r.execToString(audit_v5_n1_fp);
    defer a.free(out);
    try testing.expectEqualStrings("sat\n(((fp.lt a b c) true)\n ((fp.leq a b b c) true)\n ((fp.gt c b a) true)\n ((fp.geq c b b a) true)\n ((fp.eq a a a) true))\n", out);
    for ([_][2][]const u8{
        .{ "(fp.lt a c b)", "false" },
        .{ "(fp.leq a c b)", "false" },
        .{ "(fp.gt c a b)", "false" },
        .{ "(fp.geq c a b)", "false" },
        .{ "(fp.eq a a b)", "false" },
        .{ "(fp.eq (_ +zero 8 24) (_ -zero 8 24) (_ +zero 8 24))", "true" },
        .{ "(fp.eq a a (_ NaN 8 24))", "false" },
        .{ "(fp.lt (_ -oo 8 24) a (_ +oo 8 24))", "true" },
        .{ "(fp.leq (_ -oo 8 24) a (_ NaN 8 24))", "false" },
    }) |q| try expectReadValue(&r, q[0], q[1]);
    const before = inspectionFingerprint(&r);
    try testing.expectError(error.ArityMismatch, r.evalModelValueToString("(fp.lt a)"));
    try testing.expectError(error.TypeMismatch, r.evalModelValueToString("(fp.eq a a (_ +zero 11 53))"));
    try testing.expectEqual(before, inspectionFingerprint(&r));
}

fn v5QueryAllocationFailures(allocator: Allocator, runner: *const smtlib.SmtLibRunner) !void {
    var view = runner.*;
    view.allocator = allocator;
    const before = inspectionFingerprint(runner);
    defer std.debug.assert(before == inspectionFingerprint(runner));
    const value = try view.evalModelValueToString("(and ((_ is right) e) (= (bv_inc (bv_f 7)) 43) " ++
        "(fp.lt ((_ to_fp 8 24) RNE 1.0) ((_ to_fp 8 24) RNE 2.0) ((_ to_fp 8 24) RNE 3.0)))");
    defer allocator.free(value);
    try testing.expectEqualStrings("true", value);
}

test "v1.10 v5 datatype tag prefix dispatch and FP chain inspection remains immutable on OOM" {
    const a = testing.allocator;
    var r = try smtlib.SmtLibRunner.init(a);
    defer r.deinit();
    const out = try r.execToString("(declare-datatype Either ((left (l Int)) (right (r Int)))) (declare-const e Either) " ++
        "(declare-fun bv_f (Int) Int) (define-fun bv_inc ((z Int)) Int (+ z 1)) (assert (= (bv_f 7) 42)) " ++
        "(assert-soft ((_ is right) e) :weight 10) (check-sat)");
    defer a.free(out);
    try testing.expectEqualStrings("sat\n", out);
    try testing.checkAllAllocationFailures(a, v5QueryAllocationFailures, .{&r});
    try expectReadValue(&r, "(is-right e)", "true");
}

// Exact 3b1a audit scripts; the CLI validator extracts these verbatim.
const audit_v6_wrap =
    \\(set-logic QF_DT)
    \\(declare-datatype Pair ((mk (fst Int) (snd Int))))
    \\(declare-datatype Wrap ((w (p Pair))))
    \\(declare-const w1 Wrap)
    \\(declare-const w2 Wrap)
    \\(assert (distinct w1 w2))
    \\(check-sat)
    \\(get-value (w1 w2 (= w1 w2) (distinct w1 w2)))
;
const audit_v6_list =
    \\(set-logic QF_DT)
    \\(declare-datatype Either ((left (l Int)) (right (r Int))))
    \\(declare-datatype List ((nil) (cons (hd Either) (tl List))))
    \\(declare-const e1 Either)
    \\(declare-const e2 Either)
    \\(assert ((_ is right) e1))
    \\(assert ((_ is right) e2))
    \\(assert (distinct (cons e1 nil) (cons e2 nil)))
    \\(check-sat)
    \\(get-value (e1 e2 (= e1 e2) (= (cons e1 nil) (cons e2 nil)) (distinct (cons e1 nil) (cons e2 nil))))
;
const audit_v6_either_uf =
    \\(set-logic QF_UFDT)
    \\(declare-datatype Either ((left (l Int)) (right (r Int))))
    \\(declare-fun f (Either) Int)
    \\(declare-const e1 Either)
    \\(declare-const e2 Either)
    \\(assert ((_ is right) e1))
    \\(assert ((_ is right) e2))
    \\(assert (= (f e1) 1))
    \\(assert (= (f e2) 2))
    \\(check-sat)
    \\(get-value (e1 e2 (f e1) (f e2) (= e1 e2) (distinct e1 e2)))
;
const audit_v6_pair_uf =
    \\(set-logic QF_UFDT)
    \\(declare-datatype Pair ((mk (fst Int) (snd Int))))
    \\(declare-fun f (Pair) Int)
    \\(declare-const p Pair)
    \\(declare-const q Pair)
    \\(assert (= (f p) 1))
    \\(assert (= (f q) 2))
    \\(check-sat)
    \\(get-value (p q (f p) (f q) (= p q)))
;
const audit_v6_pair_bool =
    \\(set-logic QF_UFDT)
    \\(declare-datatype Pair ((mk (fst Int) (snd Int))))
    \\(declare-fun P (Pair) Bool)
    \\(declare-const p Pair)
    \\(declare-const q Pair)
    \\(assert (P p))
    \\(assert (not (P q)))
    \\(check-sat)
    \\(get-value (p q (P p) (P q) (= p q)))
;
const audit_v6_maxsmt =
    \\(set-logic ALL)
    \\(declare-datatype Pair ((mk (fst Int) (snd Int))))
    \\(declare-fun f (Pair) Int)
    \\(declare-const p Pair)
    \\(declare-const q Pair)
    \\(assert-soft (= (f p) 10) :weight 5)
    \\(assert-soft (= (f q) 20) :weight 5)
    \\(check-sat)
    \\(get-value (p q (f p) (f q) (= p q)))
;

fn expectDistinctDatatypeFormatting(r: *const smtlib.SmtLibRunner, x: []const u8, y: []const u8) !void {
    const before = inspectionFingerprint(r);
    const vx = try r.evalModelValueToString(x);
    defer r.allocator.free(vx);
    const vy = try r.evalModelValueToString(y);
    defer r.allocator.free(vy);
    try testing.expect(std.mem.indexOf(u8, vx, "!val!") != null);
    try testing.expect(std.mem.indexOf(u8, vy, "!val!") != null);
    try testing.expect(!std.mem.eql(u8, vx, vy));
    try testing.expectEqual(before, inspectionFingerprint(r));
}

test "v1.10 v6 nested datatype equality preserves unexpanded EUF identities" {
    const a = testing.allocator;
    for ([_][]const u8{ audit_v6_wrap, audit_v6_list }) |script| {
        var r = try smtlib.SmtLibRunner.init(a);
        defer r.deinit();
        const out = try r.execToString(script);
        defer a.free(out);
        try testing.expect(std.mem.startsWith(u8, out, "sat\n"));
        const model = try r.execToString("(get-model) (get-info :all-statistics)");
        defer a.free(model);
        if (std.mem.eql(u8, script, audit_v6_wrap)) {
            try expectReadValue(&r, "(= w1 w2)", "false");
            try expectReadValue(&r, "(distinct w1 w2)", "true");
            try expectReadValue(&r, "(= w1 w1)", "true");
            try expectReadValue(&r, "(let ((a w1) (b w2)) (distinct a b))", "true");
            try expectDistinctDatatypeFormatting(&r, "w1", "w2");
        } else {
            try expectReadValue(&r, "(= e1 e2)", "false");
            try expectReadValue(&r, "(= (cons e1 nil) (cons e2 nil))", "false");
            try expectReadValue(&r, "(distinct (cons e1 nil) (cons e2 nil))", "true");
            try expectReadValue(&r, "(= (cons e1 nil) (cons e1 nil))", "true");
            try expectReadValue(&r, "(and ((_ is right) e1) ((_ is right) e2))", "true");
            try expectDistinctDatatypeFormatting(&r, "e1", "e2");
        }
        const after = try r.execToString("(get-model) (get-info :all-statistics)");
        defer a.free(after);
        try testing.expectEqualStrings(model, after);
    }
}

test "v1.10 v6 datatype UF lookup preserves distinct Int Bool and MaxSMT witnesses" {
    const a = testing.allocator;
    for ([_][]const u8{ audit_v6_either_uf, audit_v6_pair_uf, audit_v6_pair_bool, audit_v6_maxsmt }) |script| {
        var r = try smtlib.SmtLibRunner.init(a);
        defer r.deinit();
        const out = try r.execToString(script);
        defer a.free(out);
        try testing.expect(std.mem.startsWith(u8, out, "sat\n"));
        const model = try r.execToString("(get-model) (get-info :all-statistics)");
        defer a.free(model);
        if (std.mem.eql(u8, script, audit_v6_either_uf)) {
            try expectReadValue(&r, "(f e1)", "1");
            try expectReadValue(&r, "(f e2)", "2");
            try expectReadValue(&r, "(= e1 e2)", "false");
            try expectReadValue(&r, "(distinct e1 e2)", "true");
            try expectDistinctDatatypeFormatting(&r, "e1", "e2");
        } else {
            try expectReadValue(&r, "(= p q)", "false");
            try expectReadValue(&r, "(= p p)", "true");
            try expectDistinctDatatypeFormatting(&r, "p", "q");
            if (std.mem.eql(u8, script, audit_v6_pair_bool)) {
                try expectReadValue(&r, "(P p)", "true");
                try expectReadValue(&r, "(P q)", "false");
            } else {
                try expectReadValue(&r, "(f p)", if (std.mem.eql(u8, script, audit_v6_maxsmt)) "10" else "1");
                try expectReadValue(&r, "(f q)", if (std.mem.eql(u8, script, audit_v6_maxsmt)) "20" else "2");
                try expectReadValue(&r, "(let ((x p) (y q)) (= (f x) (f y)))", "false");
            }
        }
        const after = try r.execToString("(get-model) (get-info :all-statistics)");
        defer a.free(after);
        try testing.expectEqualStrings(model, after);
    }
}

test "v1.10 v6 complete constructor fields nullary constructors and equal reps remain equal" {
    const a = testing.allocator;
    var r = try smtlib.SmtLibRunner.init(a);
    defer r.deinit();
    const out = try r.execToString("(declare-datatype Pair ((mk (fst Int) (snd Int)))) " ++
        "(declare-datatype Wrap ((w (p Pair)))) (declare-datatype Color ((red) (blue))) " ++
        "(declare-const x Pair) (declare-const alias Pair) (assert (= x alias)) (check-sat)");
    defer a.free(out);
    for ([_][2][]const u8{
        .{ "(= x alias)", "true" },
        .{ "(= (w x) (w alias))", "true" },
        .{ "(= red red)", "true" },
        .{ "(distinct red blue)", "true" },
        .{ "(= (mk 1 2) (mk (+ 1 0) 2))", "true" },
        .{ "(distinct (mk 1 2) (mk 1 3))", "true" },
        .{ "(= (w (mk 1 2)) (w (mk 1 2)))", "true" },
        .{ "(distinct (w (mk 1 2)) (w (mk 1 3)))", "true" },
        .{ "(mk 1 2)", "(mk 1 2)" },
    }) |q| try expectReadValue(&r, q[0], q[1]);
    const x = try r.evalModelValueToString("x");
    defer a.free(x);
    const alias = try r.evalModelValueToString("alias");
    defer a.free(alias);
    try testing.expectEqualStrings(x, alias);
}

fn v6QueryAllocationFailures(allocator: Allocator, runner: *const smtlib.SmtLibRunner) !void {
    var view = runner.*;
    view.allocator = allocator;
    const before = inspectionFingerprint(runner);
    defer std.debug.assert(before == inspectionFingerprint(runner));
    const value = try view.evalModelValueToString("(ite (distinct p q) (mk (f p) (f q)) (mk 0 0))");
    defer allocator.free(value);
    try testing.expectEqualStrings("(mk 10 20)", value);
}

test "v1.10 v6 datatype identity and UF model inspection stays immutable on OOM" {
    const a = testing.allocator;
    var r = try smtlib.SmtLibRunner.init(a);
    defer r.deinit();
    const out = try r.execToString(audit_v6_maxsmt);
    defer a.free(out);
    try testing.checkAllAllocationFailures(a, v6QueryAllocationFailures, .{&r});
    try expectReadValue(&r, "(and (= (f p) 10) (= (f q) 20) (distinct p q))", "true");
}

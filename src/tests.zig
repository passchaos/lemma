const std = @import("std");
const testing = std.testing;
const Allocator = std.mem.Allocator;

const expr = @import("expr.zig");
const analyzer_mod = @import("analyzer.zig");
const proof = @import("proof.zig");
const lia = @import("lia.zig");
const ilp = @import("ilp.zig");
const compiler = @import("compiler.zig");

const ExprArena = expr.ExprArena;
const Interval = analyzer_mod.Interval;
const Modular = analyzer_mod.Modular;
const Analyzer = analyzer_mod.Analyzer;
const ProofChecker = proof.ProofChecker;
const LiaSolver = lia.LiaSolver;
const IlpSolver = ilp.IlpSolver;

// ---------------------------------------------------------------------------
// 1. ExprArena: Hashconsing, Canonicalization & Constant Folding
// ---------------------------------------------------------------------------

test "expr: hashconsing, affine folding, and floor div/mod simplification" {
    const gpa = testing.allocator;
    var arena = ExprArena.init(gpa);
    defer arena.deinit();

    const vx = try arena.declareIntVar("x");
    const vy = try arena.declareIntVar("y");
    const ex = try arena.varExpr(vx);
    const ey = try arena.varExpr(vy);
    const c2 = try arena.int64(2);
    const c3 = try arena.int64(3);
    const c1 = try arena.int64(1);
    const c64 = try arena.int64(64);
    const c16 = try arena.int64(16);

    // Commutative hashconsing identity.
    try testing.expectEqual(try arena.add(ex, ey), try arena.add(ey, ex));
    try testing.expectEqual(try arena.mul(c2, ex), try arena.mul(ex, c2));
    try testing.expectEqual(try arena.min(ex, ey), try arena.min(ey, ex));
    try testing.expectEqual(try arena.eq(ex, ey), try arena.eq(ey, ex));

    // Sort mismatch rejected.
    try testing.expectError(error.SortMismatch, arena.declareBoolVar("x"));

    // Affine cancellation: (2*x + 3) + (y - 2*x + 1) -> y + 4
    const lhs = try arena.add(try arena.mul(c2, ex), c3);
    const rhs = try arena.add(try arena.sub(ey, try arena.mul(c2, ex)), c1);
    const sum = try arena.simplify(try arena.add(lhs, rhs));
    const expected = try arena.affine(&.{.{ .var_id = vy, .coeff = 1 }}, 4);
    try testing.expectEqual(expected, sum);

    // Exact affine floordiv & mod folding:
    // floordiv(64*x + 16, 64) == x
    const fdiv = try arena.simplify(try arena.floordiv(try arena.add(try arena.mul(c64, ex), c16), c64));
    try testing.expectEqual(ex, fdiv);

    // mod(64*x + 16*y, 16) == 0
    const mexpr = try arena.simplify(try arena.mod(
        try arena.add(try arena.mul(c64, ex), try arena.mul(c16, ey)),
        c16,
    ));
    try testing.expectEqual(try arena.intConst(0), mexpr);

    // Floor division / mod on negative numbers matches mathematical floor.
    try testing.expectEqual(@as(?i128, -3), expr.floorDiv(-7, 3));
    try testing.expectEqual(@as(?i128, 2), expr.floorMod(-7, 3));
    try testing.expectEqual(@as(?i128, -3), expr.floorDiv(7, -3));
    try testing.expectEqual(@as(?i128, -2), expr.floorMod(7, -3));
    try testing.expectEqual(@as(?i128, null), expr.floorDiv(5, 0));

    // Boolean canonicalization & select folding.
    const t_const = try arena.boolConst(true);
    const f_const = try arena.boolConst(false);
    const p = try arena.boolVar("p");
    try testing.expectEqual(p, try arena.simplify(try arena.boolNot(try arena.boolNot(p))));
    try testing.expectEqual(t_const, try arena.simplify(try arena.implies(f_const, p)));
    try testing.expectEqual(ex, try arena.simplify(try arena.select(t_const, ex, ey)));
    try testing.expectEqual(ex, try arena.simplify(try arena.select(p, ex, ex)));
    try testing.expectEqual(t_const, try arena.simplify(try arena.gt(try arena.add(ex, c3), ex)));
}

// ---------------------------------------------------------------------------
// 2. Analyzer: Interval + Modular + Scoped Assumptions + Zero-Alloc Hot Path
// ---------------------------------------------------------------------------

test "analyzer: interval and modular sound transfer functions and CRT meet" {
    // Interval infinity & overflow safety (never traps!).
    const huge = Interval.range(Interval.max_finite - 5, Interval.max_finite);
    const sum_huge = huge.add(Interval.point(100));
    try testing.expectEqual(Interval.pos_inf, sum_huge.hi);

    const zero_times_inf = Interval.point(0).mul(Interval.unbounded);
    try testing.expect(zero_times_inf.isPoint() and zero_times_inf.lo == 0);

    // Modular multiplication exactness: (4k+2)*(4m+2) ≡ 4 (mod 8)
    const m24 = Modular.make(2, 4);
    const prod = m24.mul(m24);
    try testing.expectEqual(@as(i128, 4), prod.rem);
    try testing.expectEqual(@as(i128, 8), prod.mod);

    // Modular exact constant when divisor divides modulus: (16k + 5) mod 8 == 5 (exact!)
    const m5_16 = Modular.make(5, 16);
    const mod8 = m5_16.floorMod(Modular.exact(8));
    try testing.expectEqual(@as(i128, 0), mod8.mod);
    try testing.expectEqual(@as(i128, 5), mod8.rem);

    // Chinese Remainder meet: x ≡ 1 (mod 4) and x ≡ 3 (mod 6) => x ≡ 9 (mod 12).
    const crt = Modular.make(1, 4).meet(Modular.make(3, 6)).?;
    try testing.expectEqual(@as(i128, 9), crt.rem);
    try testing.expectEqual(@as(i128, 12), crt.mod);

    // Contradictory congruences: x ≡ 0 (mod 4) and x ≡ 1 (mod 2) => null.
    try testing.expectEqual(@as(?Modular, null), Modular.make(0, 4).meet(Modular.make(1, 2)));
}

test "analyzer: scoped assumptions, symbolic tile proofs, and zero-allocation hot queries" {
    const gpa = testing.allocator;
    var arena = ExprArena.init(gpa);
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

    const e_k_tiles = try arena.floordiv(e_k, c64);
    const e_col = try arena.add(try arena.mul(e_kt, c64), e_in);
    const e_tail_safe = try arena.lt(e_col, e_k);
    const e_addr = try arena.add(e_base, try arena.mul(e_col, c2));
    const e_k_rem = try arena.mod(e_k, c64);

    var an = Analyzer.init(gpa, &arena);
    defer an.deinit();

    try an.assumeRange(v_k, 0, Interval.max_finite);
    try an.assumeDivisible(e_k, 64);
    try an.assumeRange(v_kt, 0, Interval.max_finite);
    try an.assumeLt(e_kt, e_k_tiles);
    try an.assumeRange(v_in, 0, 63);
    try an.assumeDivisible(e_base, 128);
    try an.assumeModular(v_in, 0, 8);
    try an.prepare();

    // Swap in a 0-budget failing allocator to PROVE hot queries allocate zero bytes!
    const saved_alloc = an.allocator;
    an.allocator = testing.failing_allocator;
    defer an.allocator = saved_alloc;

    try testing.expect(an.canProve(e_tail_safe));
    try testing.expect(an.canProveZero(e_k_rem));
    try testing.expect(an.canProveBounds(e_in, 0, 63));
    try testing.expect(an.canProveAligned(e_addr, 16));
    try testing.expect(!an.canProveAligned(e_addr, 128));

    // Restore allocator and test scoped push/pop!
    an.allocator = saved_alloc;
    try an.pushScope();
    try an.assumeRange(v_in, 0, 0); // inside scope, inner == 0 => 128B aligned!
    try testing.expect(an.canProveAligned(e_addr, 128));
    try testing.expect(an.canProveZero(e_in));
    an.popScope();

    // After popScope, inner returns to [0, 63] with mod 8.
    try testing.expect(!an.canProveAligned(e_addr, 128));
    try testing.expect(an.canProveAligned(e_addr, 16));

    // Transitive symbolic inequalities: a < b < c => a < c.
    const ea = try arena.intVar("a");
    const eb = try arena.intVar("b");
    const ec = try arena.intVar("c");
    const q_ac = try arena.lt(ea, ec);
    try an.pushScope();
    try an.assumeLt(ea, eb);
    try an.assumeLt(eb, ec);
    try an.prepare();
    try testing.expect(an.canProve(q_ac));
    an.popScope();
    try testing.expect(!an.canProve(q_ac));
}

// ---------------------------------------------------------------------------
// 3. Independent Trusted ProofChecker: Positive & Adversarial Rejection Tests
// ---------------------------------------------------------------------------

test "proof: verifies valid Farkas, Interval, and Congruence proofs and rejects tampered ones" {
    const gpa = testing.allocator;

    // Farkas: (0) x <= 2, (1) -x <= -5 => 1*(0) + 1*(1) gives 0 <= -3.
    const ineqs = [_]proof.LinearConstraint{
        .{ .terms = &.{.{ .var_id = 0, .coeff = 1 }}, .rhs = 2 },
        .{ .terms = &.{.{ .var_id = 0, .coeff = -1 }}, .rhs = -5 },
    };
    const prob: proof.Problem = .{ .inequalities = &ineqs };

    const valid_farkas: proof.ProofCertificate = .{
        .farkas = .{ .multipliers = &.{
            .{ .constraint_idx = 0, .weight = 1 },
            .{ .constraint_idx = 1, .weight = 1 },
        } },
    };
    try testing.expect(ProofChecker.verify(gpa, prob, valid_farkas));

    // Tampered: non-zero residual coefficient (2*(0) + 1*(1) => x <= -1, not 0 <= -1).
    const bad_residual: proof.ProofCertificate = .{
        .farkas = .{ .multipliers = &.{
            .{ .constraint_idx = 0, .weight = 2 },
            .{ .constraint_idx = 1, .weight = 1 },
        } },
    };
    try testing.expect(!ProofChecker.verify(gpa, prob, bad_residual));

    // Tampered: non-positive weight.
    const bad_weight: proof.ProofCertificate = .{
        .farkas = .{ .multipliers = &.{
            .{ .constraint_idx = 0, .weight = -1 },
            .{ .constraint_idx = 1, .weight = -1 },
        } },
    };
    try testing.expect(!ProofChecker.verify(gpa, prob, bad_weight));

    // Interval contradiction: empty bounds + bounds/mod conflict + mod/mod conflict.
    const divs = [_]proof.DivConstraint{
        .{ .terms = &.{.{ .var_id = 0, .coeff = 1 }}, .constant = 0, .divisor = 4 }, // x ≡ 0 (mod 4)
        .{ .terms = &.{.{ .var_id = 0, .coeff = 1 }}, .constant = -1, .divisor = 2 }, // x ≡ 1 (mod 2)
    };
    const iv_ineqs = [_]proof.LinearConstraint{
        .{ .terms = &.{.{ .var_id = 0, .coeff = -1 }}, .rhs = -1 }, // x >= 1
        .{ .terms = &.{.{ .var_id = 0, .coeff = 1 }}, .rhs = 3 }, // x <= 3
    };
    const iv_prob: proof.Problem = .{ .inequalities = &iv_ineqs, .divisibilities = &divs, .aux_var_base = 1 };

    try testing.expect(ProofChecker.verify(gpa, prob, .{
        .interval = .{ .empty_bounds = .{ .var_id = 0, .lo_constraint_idx = 1, .hi_constraint_idx = 0 } },
    }));
    try testing.expect(!ProofChecker.verify(gpa, iv_prob, .{
        .interval = .{ .empty_bounds = .{ .var_id = 0, .lo_constraint_idx = 0, .hi_constraint_idx = 1 } },
    }));
    // x in [1, 3] and 4 | x => impossible!
    try testing.expect(ProofChecker.verify(gpa, iv_prob, .{
        .interval = .{ .bounds_mod_conflict = .{ .var_id = 0, .lo_constraint_idx = 0, .hi_constraint_idx = 1, .div_idx = 0 } },
    }));
    // x ≡ 0 (mod 4) and x ≡ 1 (mod 2) => impossible!
    try testing.expect(ProofChecker.verify(gpa, iv_prob, .{
        .interval = .{ .mod_mod_conflict = .{ .var_id = 0, .div_a_idx = 0, .div_b_idx = 1 } },
    }));

    // Congruence closure: nodes 0=a, 1=b, 2=c, 3=f(a,c), 4=f(b,c); assume a==b, disprove f(a,c)!=f(b,c).
    const apps = [_]proof.AppNode{
        .{ .func_id = 0, .args = &.{} },
        .{ .func_id = 1, .args = &.{} },
        .{ .func_id = 2, .args = &.{} },
        .{ .func_id = 10, .args = &.{ 0, 2 } },
        .{ .func_id = 10, .args = &.{ 1, 2 } },
    };
    const cg_prob: proof.Problem = .{
        .equalities = &.{.{ .lhs = 0, .rhs = 1 }},
        .disequality = .{ .lhs = 3, .rhs = 4 },
        .app_nodes = &apps,
    };
    const valid_cg: proof.ProofCertificate = .{
        .congruence = .{
            .steps = &.{
                .{ .assume_eq = 0 }, // step 0: 0 == 1
                .{ .refl = 2 }, // step 1: 2 == 2
                .{ .cong = .{ .lhs_node = 3, .rhs_node = 4, .arg_steps = &.{ 0, 1 } } }, // step 2: 3 == 4
            },
        },
    };
    try testing.expect(ProofChecker.verify(gpa, cg_prob, valid_cg));

    // Tampered congruence: wrong argument step.
    const bad_cg: proof.ProofCertificate = .{
        .congruence = .{ .steps = &.{
            .{ .refl = 0 },
            .{ .refl = 2 },
            .{ .cong = .{ .lhs_node = 3, .rhs_node = 4, .arg_steps = &.{ 0, 1 } } },
        } },
    };
    try testing.expect(!ProofChecker.verify(gpa, cg_prob, bad_cg));
}

// ---------------------------------------------------------------------------
// 4. LiaSolver: Simplex + Gomory Cuts + Branch-and-Bound + Presburger Proofs
// ---------------------------------------------------------------------------

fn expectLiaUnsatVerified(gpa: Allocator, solver: *const LiaSolver) !void {
    var res = try solver.solve();
    defer res.deinit(gpa);
    try testing.expect(res == .unsat);
    var snap = try solver.snapshotProblem();
    defer snap.deinit();
    try testing.expect(try ProofChecker.verifyChecked(gpa, snap.asProblem(), res.unsat));
}

fn expectLiaSatValid(gpa: Allocator, solver: *const LiaSolver) !void {
    var res = try solver.solve();
    defer res.deinit(gpa);
    try testing.expect(res == .sat);
    const m = res.sat;
    for (solver.ineqs.items) |c| {
        var sum: i128 = 0;
        for (c.terms) |t| sum += t.coeff * m.get(t.var_id);
        try testing.expect(sum <= c.rhs);
    }
    for (solver.divs.items) |d| {
        var sum: i128 = d.constant;
        for (d.terms) |t| sum += t.coeff * m.get(t.var_id);
        try testing.expectEqual(@as(i128, 0), expr.floorMod(sum, d.divisor).?);
    }
}

test "lia: rational Farkas UNSAT, integer SAT, GCD/Gomory cuts, B&B, and divisibility" {
    const gpa = testing.allocator;

    // 1. Rational Farkas UNSAT: x + y <= 5, x >= 3, y >= 3
    {
        var s = LiaSolver.init(gpa);
        defer s.deinit();
        try s.addLe(&.{ .{ .var_id = 0, .coeff = 1 }, .{ .var_id = 1, .coeff = 1 } }, 5);
        try s.addGe(&.{.{ .var_id = 0, .coeff = 1 }}, 3);
        try s.addGe(&.{.{ .var_id = 1, .coeff = 1 }}, 3);
        try expectLiaUnsatVerified(gpa, &s);
    }

    // 2. Unbounded integer-infeasible strip via GCD CG cut: 2x - 2y == 1
    {
        var s = LiaSolver.init(gpa);
        defer s.deinit();
        try s.addEq(&.{ .{ .var_id = 0, .coeff = 2 }, .{ .var_id = 1, .coeff = -2 } }, 1);
        try expectLiaUnsatVerified(gpa, &s);
    }

    // 3. Non-GCD Gomory fractional cut UNSAT: 2x + y <= 2, -2x + y <= 0, y >= 1 (rational point x=1/2, y=1)
    {
        var s = LiaSolver.init(gpa);
        defer s.deinit();
        try s.addLe(&.{ .{ .var_id = 0, .coeff = 2 }, .{ .var_id = 1, .coeff = 1 } }, 2);
        try s.addLe(&.{ .{ .var_id = 0, .coeff = -2 }, .{ .var_id = 1, .coeff = 1 } }, 0);
        try s.addGe(&.{.{ .var_id = 1, .coeff = 1 }}, 1);
        try expectLiaUnsatVerified(gpa, &s);
    }

    // 4. Branch-and-Bound SAT requiring non-trivial negative integer witness:
    // 3x + 5y == 1, x <= -2, y >= 1  => e.g. x = -3, y = 2 (3*(-3)+5*2 = 1)
    {
        var s = LiaSolver.init(gpa);
        defer s.deinit();
        try s.addEq(&.{ .{ .var_id = 0, .coeff = 3 }, .{ .var_id = 1, .coeff = 5 } }, 1);
        try s.addLe(&.{.{ .var_id = 0, .coeff = 1 }}, -2);
        try s.addGe(&.{.{ .var_id = 1, .coeff = 1 }}, 1);
        try expectLiaSatValid(gpa, &s);
    }

    // 5. Divisibility SAT (CRT): 4 | (x + 1) and 6 | (x + 3) and 0 <= x <= 20 => x = 3 or 15
    {
        var s = LiaSolver.init(gpa);
        defer s.deinit();
        try s.addDivisible(&.{.{ .var_id = 0, .coeff = 1 }}, 1, 4);
        try s.addDivisible(&.{.{ .var_id = 0, .coeff = 1 }}, 3, 6);
        try s.addGe(&.{.{ .var_id = 0, .coeff = 1 }}, 0);
        try s.addLe(&.{.{ .var_id = 0, .coeff = 1 }}, 20);
        try expectLiaSatValid(gpa, &s);
    }

    // 6. Divisibility UNSAT (parity contradiction): 2 | x and 2 | (x + 1)
    {
        var s = LiaSolver.init(gpa);
        defer s.deinit();
        try s.addDivisible(&.{.{ .var_id = 0, .coeff = 1 }}, 0, 2);
        try s.addDivisible(&.{.{ .var_id = 0, .coeff = 1 }}, 1, 2);
        try expectLiaUnsatVerified(gpa, &s);
    }

    // 7. Direct divisibility GCD UNSAT: 6 | (2x + 4y + 1)
    {
        var s = LiaSolver.init(gpa);
        defer s.deinit();
        try s.addDivisible(&.{ .{ .var_id = 0, .coeff = 2 }, .{ .var_id = 1, .coeff = 4 } }, 1, 6);
        try expectLiaUnsatVerified(gpa, &s);
    }

    // 8. ExprArena bridge + implication check + Fourier-Motzkin elimination.
    {
        var arena = ExprArena.init(gpa);
        defer arena.deinit();
        const x = try arena.intVar("x");
        const y = try arena.intVar("y");
        const c10 = try arena.int64(10);
        const c2 = try arena.int64(2);
        const c0 = try arena.int64(0);
        const conj = try arena.boolAnd(
            try arena.le(try arena.add(x, y), c10),
            try arena.eq(try arena.mod(x, c2), c0),
        );

        var s = LiaSolver.init(gpa);
        defer s.deinit();
        try s.addExpr(&arena, conj);
        try s.addGe(&.{.{ .var_id = 1, .coeff = 1 }}, 3); // y >= 3 => x <= 7 and 2|x => x <= 6!

        // Implies x <= 6 (stronger than rational x <= 7!).
        var imp = try s.checkImpliesLe(&.{.{ .var_id = 0, .coeff = 1 }}, 6);
        defer imp.deinit(gpa);
        try testing.expect(imp == .unsat);

        // Does NOT imply x <= 5 (x=6, y=3 is counterexample!).
        var imp2 = try s.checkImpliesLe(&.{.{ .var_id = 0, .coeff = 1 }}, 5);
        defer imp2.deinit(gpa);
        try testing.expect(imp2 == .sat);
        try testing.expectEqual(@as(i128, 6), imp2.sat.get(0));
    }

    // Fourier-Motzkin: eliminate y from (x - y <= 1, y - z <= 2) => x - z <= 3.
    {
        const fm_in = [_]proof.LinearConstraint{
            .{ .terms = &.{ .{ .var_id = 0, .coeff = 1 }, .{ .var_id = 1, .coeff = -1 } }, .rhs = 1 },
            .{ .terms = &.{ .{ .var_id = 1, .coeff = 1 }, .{ .var_id = 2, .coeff = -1 } }, .rhs = 2 },
        };
        const elim = try lia.fourierMotzkinElim(gpa, &fm_in, 1);
        defer lia.freeEliminated(gpa, elim);
        try testing.expectEqual(@as(usize, 1), elim.len);
        try testing.expectEqual(@as(i128, 3), elim[0].rhs);
    }
}

// ---------------------------------------------------------------------------
// 5. IlpSolver: 0-1 ILP, Exact Multi-Root E-Graph DAG Extraction & SPMD Sharding
// ---------------------------------------------------------------------------

test "ilp: exact multi-root E-Graph DAG extraction pays shared subexpression once" {
    const gpa = testing.allocator;

    // Two roots: eclass 0 and eclass 1.
    // Shared expensive subexpression eclass 2 has cost 5.
    // Root 0 alternatives:
    //   enode 0: direct (no children), cost 7
    //   enode 1: uses eclass 2, extra cost 2  (tree cost 7, shared DAG cost 2 + 5/2!)
    // Root 1 alternatives:
    //   enode 2: direct (no children), cost 7
    //   enode 3: uses eclass 2, extra cost 2
    // Tree extraction picks direct (7+7=14) or duplicates eclass 2 (7+7=14).
    // Exact DAG extraction picks enode 1 + enode 3 + enode 4 (shared eclass 2) => total cost 2 + 2 + 5 = 9!
    const enodes = [_]ilp.ENodeSpec{
        .{ .eclass = 0, .cost = 7, .child_eclasses = &.{} }, // 0
        .{ .eclass = 0, .cost = 2, .child_eclasses = &.{2} }, // 1
        .{ .eclass = 1, .cost = 7, .child_eclasses = &.{} }, // 2
        .{ .eclass = 1, .cost = 2, .child_eclasses = &.{2} }, // 3
        .{ .eclass = 2, .cost = 5, .child_eclasses = &.{} }, // 4
    };

    var res = try ilp.solveEgraphDagExtraction(gpa, 3, &enodes, &.{ 0, 1 });
    defer res.deinit();
    try testing.expect(res == .optimal);
    try testing.expectEqual(@as(i128, 9), res.optimal.objective);
    try testing.expectEqual(@as(u1, 0), res.optimal.get(0));
    try testing.expectEqual(@as(u1, 1), res.optimal.get(1));
    try testing.expectEqual(@as(u1, 0), res.optimal.get(2));
    try testing.expectEqual(@as(u1, 1), res.optimal.get(3));
    try testing.expectEqual(@as(u1, 1), res.optimal.get(4));
}

test "ilp: multi-dimensional SPMD sharding matches brute-force global optimum" {
    const gpa = testing.allocator;

    // 4-op Transformer block (QKV -> Attn -> Proj -> MLP), 3 strategies each: [0: Replicated, 1: TP, 2: DPxTP]
    const ops = [_]ilp.SpmdOpSpec{
        .{ .strategy_costs = &.{ 10, 14, 18 }, .strategy_memory = &.{ 40, 20, 12 } },
        .{ .strategy_costs = &.{ 12, 11, 16 }, .strategy_memory = &.{ 36, 18, 10 } },
        .{ .strategy_costs = &.{ 9, 13, 15 }, .strategy_memory = &.{ 32, 16, 10 } },
        .{ .strategy_costs = &.{ 15, 16, 14 }, .strategy_memory = &.{ 48, 24, 14 } },
    };
    const reshard = [_]i64{
        0, 6, 8,
        6, 0, 4,
        8, 4, 0,
    };
    const edges = [_]ilp.SpmdEdgeSpec{
        .{ .src_op = 0, .dst_op = 1, .reshard_costs = &reshard },
        .{ .src_op = 1, .dst_op = 2, .reshard_costs = &reshard },
        .{ .src_op = 2, .dst_op = 3, .reshard_costs = &reshard },
    };
    const budget: i64 = 72; // Forces sharding; cannot stay all-Replicated (156 MiB > 72)!

    // Brute-force ground truth over all 3^4 = 81 assignments.
    var brute_best: i128 = std.math.maxInt(i128);
    for (0..3) |s0| {
        for (0..3) |s1| {
            for (0..3) |s2| {
                for (0..3) |s3| {
                    const mem = ops[0].strategy_memory[s0] + ops[1].strategy_memory[s1] +
                        ops[2].strategy_memory[s2] + ops[3].strategy_memory[s3];
                    if (mem > budget) continue;
                    const cost: i128 = ops[0].strategy_costs[s0] + ops[1].strategy_costs[s1] +
                        ops[2].strategy_costs[s2] + ops[3].strategy_costs[s3] +
                        reshard[s0 * 3 + s1] + reshard[s1 * 3 + s2] + reshard[s2 * 3 + s3];
                    if (cost < brute_best) brute_best = cost;
                }
            }
        }
    }

    var res = try ilp.solveSpmdSharding(gpa, &ops, &edges, budget);
    defer res.deinit();
    try testing.expect(res == .optimal);
    try testing.expectEqual(brute_best, res.optimal.objective);

    // Impossible memory budget => infeasible.
    var inf_res = try ilp.solveSpmdSharding(gpa, &ops, &edges, 20);
    defer inf_res.deinit();
    try testing.expect(inf_res == .infeasible);
}

// ---------------------------------------------------------------------------
// 6. Compiler Helpers: TMA Alignment, Blackwell mbarrier, View Injectivity
// ---------------------------------------------------------------------------

test "compiler: verifyTmaAndVectorAlignment proves symbolic alignment and catches bugs" {
    const gpa = testing.allocator;

    // Symbolic BF16 GEMM tile: BM=64, BK=64, CTA=128, elem_bytes=2, vec_elems=8 (16B vector load, 128B TMA box).
    const ok = try compiler.verifyTmaAndVectorAlignment(gpa, .{
        .bm = 64,
        .bk = 64,
        .cta_threads = 128,
        .elem_bytes = 2,
        .vec_elems = 8,
        .base_align_bytes = 128,
        .required_align_bytes = 16,
    });
    try testing.expect(ok.all_verified);
    try testing.expect(ok.aligned_16b);
    try testing.expect(ok.tma_box_aligned_128b);
    try testing.expect(ok.m_tail_eliminated);
    try testing.expect(ok.k_tail_eliminated);
    try testing.expect(ok.cta_fits_tile);

    // Concrete non-divisible K=100 fails K tail elimination!
    const bad_tail = try compiler.verifyTmaAndVectorAlignment(gpa, .{
        .bm = 64,
        .bk = 64,
        .cta_threads = 128,
        .elem_bytes = 2,
        .vec_elems = 8,
        .m_concrete = 256,
        .k_concrete = 100,
    });
    try testing.expect(!bad_tail.all_verified);
    try testing.expect(bad_tail.m_tail_eliminated);
    try testing.expect(!bad_tail.k_tail_eliminated);

    // Unaligned 8B load when 16B is required fails alignment!
    const bad_align = try compiler.verifyTmaAndVectorAlignment(gpa, .{
        .bm = 64,
        .bk = 64,
        .cta_threads = 128,
        .elem_bytes = 2,
        .vec_elems = 4, // 8 bytes
        .required_align_bytes = 16,
    });
    try testing.expect(!bad_align.all_verified);
    try testing.expect(!bad_align.aligned_16b);

    // Oversized CTA overflows BM tile!
    const bad_cta = try compiler.verifyTmaAndVectorAlignment(gpa, .{
        .bm = 64,
        .bk = 64,
        .cta_threads = 1024, // 1024 / 8 = 128 rows > BM=64!
        .elem_bytes = 2,
        .vec_elems = 8,
    });
    try testing.expect(!bad_cta.all_verified);
    try testing.expect(!bad_cta.cta_fits_tile);
}

test "compiler: verifyMbarrierProtocol catches G73 .noinc deadlock and verifies valid protocol" {
    const gpa = testing.allocator;

    const barriers = [_]compiler.BarrierDecl{
        .{ .id = 0, .init_arrive_count = 1, .initial_phase = 0 }, // full_mbar (1 TMA producer leader)
        .{ .id = 1, .init_arrive_count = 4, .initial_phase = 0 }, // empty_mbar (4 consumer warps)
    };

    // Valid 2-phase warp-specialized producer/consumer pipeline.
    const valid_ops = [_]compiler.MbarrierOp{
        // Phase 0
        .{ .arrive_expect_tx = .{ .barrier_id = 0, .phase = 0, .count = 1, .tx_bytes = 16384 } },
        .{ .tma_complete_tx = .{ .barrier_id = 0, .phase = 0, .tx_bytes = 16384 } },
        .{ .wait_parity = .{ .barrier_id = 0, .phase = 0, .expected_parity = 0 } },
        .{ .arrive = .{ .barrier_id = 1, .phase = 0, .count = 4 } },
        .{ .wait_parity = .{ .barrier_id = 1, .phase = 0, .expected_parity = 0 } },
        // Phase 1 (parity flips to 1!)
        .{ .arrive_expect_tx = .{ .barrier_id = 0, .phase = 1, .count = 1, .tx_bytes = 16384 } },
        .{ .tma_complete_tx = .{ .barrier_id = 0, .phase = 1, .tx_bytes = 16384 } },
        .{ .wait_parity = .{ .barrier_id = 0, .phase = 1, .expected_parity = 1 } },
        .{ .arrive = .{ .barrier_id = 1, .phase = 1, .count = 4 } },
        .{ .wait_parity = .{ .barrier_id = 1, .phase = 1, .expected_parity = 1 } },
    };
    const ok_rep = try compiler.verifyMbarrierProtocol(gpa, .{ .barriers = &barriers, .ops = &valid_ops });
    try testing.expect(ok_rep.ok);
    try testing.expectEqual(@as(usize, 4), ok_rep.phases_checked);

    // Exact G73 `.noinc` deadlock bug: producer issues `expect_tx_noinc` without arriving!
    const g73_noinc_ops = [_]compiler.MbarrierOp{
        .{ .expect_tx_noinc = .{ .barrier_id = 0, .phase = 0, .tx_bytes = 16384 } },
        .{ .tma_complete_tx = .{ .barrier_id = 0, .phase = 0, .tx_bytes = 16384 } },
        .{ .wait_parity = .{ .barrier_id = 0, .phase = 0, .expected_parity = 0 } },
    };
    const g73_rep = try compiler.verifyMbarrierProtocol(gpa, .{ .barriers = &barriers, .ops = &g73_noinc_ops });
    try testing.expect(!g73_rep.ok);
    try testing.expectEqual(compiler.MbarrierViolationKind.under_arrive_deadlock, g73_rep.violation.?.kind);
    try testing.expectEqual(@as(u64, 1), g73_rep.violation.?.expected);
    try testing.expectEqual(@as(u64, 0), g73_rep.violation.?.actual);

    // TMA tx_bytes underflow deadlock.
    const tx_under = [_]compiler.MbarrierOp{
        .{ .arrive_expect_tx = .{ .barrier_id = 0, .phase = 0, .count = 1, .tx_bytes = 16384 } },
        .{ .tma_complete_tx = .{ .barrier_id = 0, .phase = 0, .tx_bytes = 8192 } },
        .{ .wait_parity = .{ .barrier_id = 0, .phase = 0, .expected_parity = 0 } },
    };
    const tx_rep = try compiler.verifyMbarrierProtocol(gpa, .{ .barriers = &barriers, .ops = &tx_under });
    try testing.expect(!tx_rep.ok);
    try testing.expectEqual(compiler.MbarrierViolationKind.tx_bytes_underflow_deadlock, tx_rep.violation.?.kind);

    // Parity mismatch on phase 1 (waiting on parity 0 instead of 1).
    const bad_parity = [_]compiler.MbarrierOp{
        .{ .arrive_expect_tx = .{ .barrier_id = 0, .phase = 0, .count = 1, .tx_bytes = 4096 } },
        .{ .tma_complete_tx = .{ .barrier_id = 0, .phase = 0, .tx_bytes = 4096 } },
        .{ .arrive_expect_tx = .{ .barrier_id = 0, .phase = 1, .count = 1, .tx_bytes = 4096 } },
        .{ .tma_complete_tx = .{ .barrier_id = 0, .phase = 1, .tx_bytes = 4096 } },
        .{ .wait_parity = .{ .barrier_id = 0, .phase = 1, .expected_parity = 0 } },
    };
    const par_rep = try compiler.verifyMbarrierProtocol(gpa, .{ .barriers = &barriers, .ops = &bad_parity });
    try testing.expect(!par_rep.ok);
    try testing.expectEqual(compiler.MbarrierViolationKind.parity_mismatch, par_rep.violation.?.kind);
}

test "compiler: verifyViewInjectivity proves injective layouts and finds aliasing witnesses" {
    const gpa = testing.allocator;

    // 1. Standard contiguous 3D tensor [8, 16, 32] -> injective with verified proofs!
    {
        var res = try compiler.verifyViewInjectivity(gpa, .{
            .offset = 64,
            .shape = &.{ 8, 16, 32 },
            .strides = &.{ 512, 32, 1 },
        });
        defer res.deinit();
        try testing.expect(res == .injective);
        try testing.expectEqual(@as(usize, 3), res.injective.proofs_verified);
    }

    // 2. Transposed + padded + negative-stride view -> injective!
    {
        var res = try compiler.verifyViewInjectivity(gpa, .{
            .offset = 1024,
            .shape = &.{ 4, 8, 16 },
            .strides = &.{ -256, 1, -16 },
        });
        defer res.deinit();
        try testing.expect(res == .injective);
        try testing.expectEqual(@as(usize, 3), res.injective.proofs_verified);
    }

    // 3. Subtle coprime interleaved view: shape [4, 3], strides [3, 4] -> truly injective!
    {
        var res = try compiler.verifyViewInjectivity(gpa, .{
            .offset = 0,
            .shape = &.{ 4, 3 },
            .strides = &.{ 3, 4 },
        });
        defer res.deinit();
        try testing.expect(res == .injective);
        try testing.expectEqual(@as(usize, 2), res.injective.proofs_verified);
    }

    // 4. Subtle modular aliasing: shape [5, 4], strides [3, 4] => (4, 0) and (0, 3) collide at 12!
    {
        var res = try compiler.verifyViewInjectivity(gpa, .{
            .offset = 100,
            .shape = &.{ 5, 4 },
            .strides = &.{ 3, 4 },
        });
        defer res.deinit();
        try testing.expect(res == .non_injective);
        const w = res.non_injective;
        try testing.expect(!std.mem.eql(i128, w.point_a, w.point_b));
        const addr_a = 100 + w.point_a[0] * 3 + w.point_a[1] * 4;
        const addr_b = 100 + w.point_b[0] * 3 + w.point_b[1] * 4;
        try testing.expectEqual(addr_a, addr_b);
        try testing.expectEqual(w.common_addr, addr_a);
    }

    // 5. Broadcast view (zero stride on dim > 1) => non-injective!
    {
        var res = try compiler.verifyViewInjectivity(gpa, .{
            .offset = 0,
            .shape = &.{ 4, 8 },
            .strides = &.{ 0, 1 },
        });
        defer res.deinit();
        try testing.expect(res == .non_injective);
    }
}

test "analyzer: min, max, select, assumeEq modular propagation, and contradiction" {
    const gpa = testing.allocator;
    var arena = ExprArena.init(gpa);
    defer arena.deinit();

    const vx = try arena.declareIntVar("x");
    const vy = try arena.declareIntVar("y");
    const ex = try arena.varExpr(vx);
    const ey = try arena.varExpr(vy);
    const c16 = try arena.int64(16);
    const c4 = try arena.int64(4);

    const e_min = try arena.min(ex, ey);
    const e_max = try arena.max(ex, ey);
    const e_sel_known = try arena.select(try arena.lt(ex, ey), ex, ey);
    const e_div4 = try arena.floordiv(ex, c4);

    var an = Analyzer.init(gpa, &arena);
    defer an.deinit();

    try an.assumeRange(vx, 0, 16);
    try an.assumeDivisible(ex, 16); // x in {0, 16}
    try an.assumeRange(vy, 32, 64);
    try an.assumeDivisible(ey, 32); // y in {32, 64}
    try an.prepare();

    try testing.expect(an.canProveBounds(e_min, 0, 16));
    try testing.expect(an.canProveBounds(e_max, 32, 64));
    try testing.expect(an.canProveAligned(e_min, 16));
    try testing.expect(an.canProveBounds(e_sel_known, 0, 16));
    // floordiv(16*k, 4) == 4*k => divisible by 4!
    try testing.expect(an.canProveAligned(e_div4, 4));

    // Scoped contradiction on incompatible modular + interval bounds: x in [1, 15] and 16 | x
    try an.pushScope();
    try an.assumeRange(vx, 1, 15);
    try testing.expect(an.isContradicted());
    an.popScope();
    try testing.expect(!an.isContradicted());

    // assumeEq propagates divisibility to a fresh variable z == x + 16.
    const vz = try arena.declareIntVar("z");
    const ez = try arena.varExpr(vz);
    try an.assumeEq(ez, try arena.add(ex, c16));
    try testing.expect(an.canProveAligned(ez, 16));
    try testing.expect(an.canProveBounds(ez, 16, 32));
}

test "lia: branch-and-bound proof tree and 3D coprime system verified by ProofChecker" {
    const gpa = testing.allocator;

    // 3x + 4y + 5z == 1, 0 <= x <= 1, 0 <= y <= 1, 0 <= z <= 1 => NO integer solution!
    // (Possible sums are 0, 3, 4, 5, 7, 8, 9, 12 — never 1! Yet rationally x=1/3, y=0, z=0 is feasible!)
    var s = LiaSolver.init(gpa);
    defer s.deinit();
    for (0..3) |v| {
        const vid: u32 = @intCast(v);
        try s.addGe(&.{.{ .var_id = vid, .coeff = 1 }}, 0);
        try s.addLe(&.{.{ .var_id = vid, .coeff = 1 }}, 1);
    }
    try s.addEq(&.{
        .{ .var_id = 0, .coeff = 3 },
        .{ .var_id = 1, .coeff = 4 },
        .{ .var_id = 2, .coeff = 5 },
    }, 1);
    try expectLiaUnsatVerified(gpa, &s);
}

test "compiler: mbarrier over-arrive, tx overflow, missing phase, and unknown barrier" {
    const gpa = testing.allocator;
    const bars = [_]compiler.BarrierDecl{.{ .id = 0, .init_arrive_count = 2 }};

    // Over-arrive corruption.
    const over = [_]compiler.MbarrierOp{
        .{ .arrive = .{ .barrier_id = 0, .phase = 0, .count = 3 } },
    };
    const r1 = try compiler.verifyMbarrierProtocol(gpa, .{ .barriers = &bars, .ops = &over });
    try testing.expect(!r1.ok);
    try testing.expectEqual(compiler.MbarrierViolationKind.over_arrive_corruption, r1.violation.?.kind);

    // TX bytes overflow corruption.
    const tx_over = [_]compiler.MbarrierOp{
        .{ .arrive_expect_tx = .{ .barrier_id = 0, .phase = 0, .count = 2, .tx_bytes = 4096 } },
        .{ .tma_complete_tx = .{ .barrier_id = 0, .phase = 0, .tx_bytes = 8192 } },
    };
    const r2 = try compiler.verifyMbarrierProtocol(gpa, .{ .barriers = &bars, .ops = &tx_over });
    try testing.expect(!r2.ok);
    try testing.expectEqual(compiler.MbarrierViolationKind.tx_bytes_overflow_corruption, r2.violation.?.kind);

    // Missing prior phase (phase 1 used without phase 0).
    const skip = [_]compiler.MbarrierOp{
        .{ .arrive = .{ .barrier_id = 0, .phase = 1, .count = 2 } },
    };
    const r3 = try compiler.verifyMbarrierProtocol(gpa, .{ .barriers = &bars, .ops = &skip });
    try testing.expect(!r3.ok);
    try testing.expectEqual(compiler.MbarrierViolationKind.missing_prior_phase, r3.violation.?.kind);

    // Unknown barrier ID.
    const unk = [_]compiler.MbarrierOp{
        .{ .arrive = .{ .barrier_id = 99, .phase = 0, .count = 1 } },
    };
    const r4 = try compiler.verifyMbarrierProtocol(gpa, .{ .barriers = &bars, .ops = &unk });
    try testing.expect(!r4.ok);
    try testing.expectEqual(compiler.MbarrierViolationKind.unknown_barrier, r4.violation.?.kind);
}

test "ilp: 0-1 knapsack matches brute-force exact optimum" {
    const gpa = testing.allocator;

    // Maximize value <=> minimize negative value subject to weight <= 15.
    const weights = [_]i64{ 4, 5, 6, 3, 7, 2, 5, 4 };
    const values = [_]i64{ 10, 13, 18, 8, 22, 6, 15, 11 };
    const cap: i64 = 15;

    var brute_best: i128 = 0;
    for (0..256) |mask| {
        var w: i64 = 0;
        var v: i128 = 0;
        for (0..8) |bit| {
            if ((mask & (@as(usize, 1) << @intCast(bit))) != 0) {
                w += weights[bit];
                v -= values[bit];
            }
        }
        if (w <= cap and v < brute_best) brute_best = v;
    }

    var solver = IlpSolver.init(gpa);
    defer solver.deinit();
    var terms: [8]ilp.Term = undefined;
    for (0..8) |idx| {
        const vid = try solver.addVar(-values[idx]);
        terms[idx] = .{ .var_id = vid, .coeff = weights[idx] };
    }
    try solver.addLe(&terms, cap);

    var res = try solver.solve();
    defer res.deinit();
    try testing.expect(res == .optimal);
    try testing.expectEqual(brute_best, res.optimal.objective);
}

// ---------------------------------------------------------------------------
// 7. Exhaustive OOM Tests (`std.testing.checkAllAllocationFailures`)
// ---------------------------------------------------------------------------

test "oom: expr + analyzer exhaustive allocation failure safety" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            var arena = ExprArena.init(allocator);
            defer arena.deinit();
            const vx = try arena.declareIntVar("x");
            const vy = try arena.declareIntVar("y");
            const ex = try arena.varExpr(vx);
            const ey = try arena.varExpr(vy);
            const c16 = try arena.intConst(16);
            const sum = try arena.simplify(try arena.add(try arena.mul(c16, ex), ey));

            var an = Analyzer.init(allocator, &arena);
            defer an.deinit();
            try an.pushScope();
            try an.assumeRange(vx, 0, 7);
            try an.assumeDivisible(ey, 16);
            try an.assumeLt(ex, ey);
            try an.prepare();
            _ = an.canProveAligned(sum, 16);
            an.popScope();
        }
    }.run, .{});
}

test "oom: lia + proof checker exhaustive allocation failure safety" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            // Gomory cut + divisibility UNSAT path verified by ProofChecker.
            var s = LiaSolver.init(allocator);
            defer s.deinit();
            try s.addLe(&.{ .{ .var_id = 0, .coeff = 2 }, .{ .var_id = 1, .coeff = 1 } }, 2);
            try s.addLe(&.{ .{ .var_id = 0, .coeff = -2 }, .{ .var_id = 1, .coeff = 1 } }, 0);
            try s.addGe(&.{.{ .var_id = 1, .coeff = 1 }}, 1);
            var res = try s.solve();
            defer res.deinit(allocator);
            try testing.expect(res == .unsat);
            var snap = try s.snapshotProblem();
            defer snap.deinit();
            try testing.expect(try ProofChecker.verifyChecked(allocator, snap.asProblem(), res.unsat));
        }
    }.run, .{});
}

test "oom: ilp exhaustive allocation failure safety" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            const enodes = [_]ilp.ENodeSpec{
                .{ .eclass = 0, .cost = 7, .child_eclasses = &.{} },
                .{ .eclass = 0, .cost = 2, .child_eclasses = &.{2} },
                .{ .eclass = 1, .cost = 7, .child_eclasses = &.{} },
                .{ .eclass = 1, .cost = 2, .child_eclasses = &.{2} },
                .{ .eclass = 2, .cost = 5, .child_eclasses = &.{} },
            };
            var res = try ilp.solveEgraphDagExtraction(allocator, 3, &enodes, &.{ 0, 1 });
            defer res.deinit();
            try testing.expect(res == .optimal);
        }
    }.run, .{});
}

test "oom: compiler helpers exhaustive allocation failure safety" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            const rep = try compiler.verifyTmaAndVectorAlignment(allocator, .{
                .bm = 64,
                .bk = 64,
                .cta_threads = 128,
                .elem_bytes = 2,
                .vec_elems = 8,
            });
            try testing.expect(rep.all_verified);

            const bars = [_]compiler.BarrierDecl{.{ .id = 0, .init_arrive_count = 1 }};
            const ops = [_]compiler.MbarrierOp{
                .{ .arrive_expect_tx = .{ .barrier_id = 0, .phase = 0, .count = 1, .tx_bytes = 4096 } },
                .{ .tma_complete_tx = .{ .barrier_id = 0, .phase = 0, .tx_bytes = 4096 } },
                .{ .wait_parity = .{ .barrier_id = 0, .phase = 0, .expected_parity = 0 } },
            };
            const mb = try compiler.verifyMbarrierProtocol(allocator, .{ .barriers = &bars, .ops = &ops });
            try testing.expect(mb.ok);

            var inj = try compiler.verifyViewInjectivity(allocator, .{
                .shape = &.{ 4, 3 },
                .strides = &.{ 3, 4 },
            });
            defer inj.deinit();
            try testing.expect(inj == .injective);
        }
    }.run, .{});
}

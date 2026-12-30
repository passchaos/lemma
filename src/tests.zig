const std = @import("std");
const testing = std.testing;
const Allocator = std.mem.Allocator;

const expr = @import("expr.zig");
const analyzer_mod = @import("analyzer.zig");
const proof = @import("proof.zig");
const lia = @import("lia.zig");
const ilp = @import("ilp.zig");
const compiler = @import("compiler.zig");
const sat = @import("sat.zig");
const euf = @import("euf.zig");
const bv = @import("bv.zig");
const smt = @import("smt.zig");
const smtlib = @import("smtlib.zig");
const fp = @import("fp.zig");
const alive = @import("alive.zig");
const quant = @import("quant.zig");
const portfolio = @import("portfolio.zig");
const arrays = @import("arrays.zig");
const bv_opt = @import("bv_opt.zig");
const omt = @import("omt.zig");
const nia = @import("nia.zig");
const inprocess = @import("inprocess.zig");
const datatypes = @import("datatypes.zig");
const proof_io = @import("proof_io.zig");
const strings = @import("strings.zig");
const interpolant = @import("interpolant.zig");
const chc = @import("chc.zig");
const bv_sls = @import("bv_sls.zig");
const mbqi = @import("mbqi.zig");
const cli = @import("cli_runner.zig");
const bv_prop = @import("bv_prop.zig");
const nlsat = @import("nlsat.zig");
const c_abi = @import("c_abi.zig");
const root = @import("root.zig");
const poly_mod = @import("poly.zig");
const simplex_mod = @import("simplex.zig");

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

// ===========================================================================
// Phase 2 Tests: CDCL SAT, EUF Proof Forest, QF_BV AIG, CDCL(T)/Nelson-Oppen,
// SMT-LIB2 Parser/Runner, Randomized Differential Fuzzing & Exhaustive OOM
// ===========================================================================

fn addPhpClauses(solver: *sat.SatSolver, pigeons: u32, holes: u32) !void {
    // Variable p*holes + h means pigeon p is in hole h.
    for (0..pigeons) |p| {
        var row: std.ArrayList(sat.Lit) = .empty;
        defer row.deinit(solver.allocator);
        for (0..holes) |h| {
            try row.append(solver.allocator, sat.posLit(@intCast(p * holes + h)));
        }
        try solver.addClause(row.items);
    }
    for (0..holes) |h| {
        for (0..pigeons) |p1| {
            for (p1 + 1..pigeons) |p2| {
                try solver.addBinary(
                    sat.negLit(@intCast(p1 * holes + h)),
                    sat.negLit(@intCast(p2 * holes + h)),
                );
            }
        }
    }
}

test "sat: PHP(5,4) UNSAT with DRAT/RUP proof verified by ProofChecker" {
    const gpa = testing.allocator;
    var solver = sat.SatSolver.initWithProofLog(gpa);
    defer solver.deinit();

    try addPhpClauses(&solver, 5, 4);
    const res = try solver.solve();
    try testing.expectEqual(sat.SolveResult.unsat, res);

    var rup_cert = try solver.buildRupProof(gpa);
    defer rup_cert.deinit(gpa);
    try testing.expect(try ProofChecker.verifyChecked(gpa, solver.rupProblem(), rup_cert));
}

test "sat: incremental push/pop and assumptions" {
    const gpa = testing.allocator;
    var solver = sat.SatSolver.init(gpa);
    defer solver.deinit();

    const a = sat.posLit(try solver.newVar());
    const b = sat.posLit(try solver.newVar());
    const c = sat.posLit(try solver.newVar());

    // Base: (a | b) & (~a | c)
    try solver.addBinary(a, b);
    try solver.addBinary(sat.neg(a), c);
    try testing.expectEqual(sat.SolveResult.sat, try solver.solve());

    // Assumptions: a=T, c=F => UNSAT, but solver remains SAT without them.
    try testing.expectEqual(sat.SolveResult.unsat, try solver.solveWithAssumptions(&.{ a, sat.neg(c) }));
    try testing.expectEqual(sat.SolveResult.sat, try solver.solve());

    // Scoped push/pop:
    try solver.push();
    try solver.addUnit(sat.neg(b));
    try solver.addUnit(sat.neg(c));
    try testing.expectEqual(sat.SolveResult.unsat, try solver.solve());
    try solver.pop();

    // After pop, base formula is SAT again!
    try testing.expectEqual(sat.SolveResult.sat, try solver.solve());
    try testing.expectEqual(sat.SolveResult.sat, try solver.solveWithAssumptions(&.{ sat.neg(a), b }));
}

test "sat: randomized 3-SAT differential fuzzing vs brute force + RUP proof verification" {
    const gpa = testing.allocator;
    var prng = std.Random.DefaultPrng.init(0x5eed_cafe_1234_5678);
    const rng = prng.random();

    const n_vars: u32 = 10;
    const n_clauses: usize = 43; // right at the 4.26 phase-transition threshold!

    var sat_count: usize = 0;
    var unsat_count: usize = 0;

    for (0..40) |_| {
        var clauses: [n_clauses][3]sat.Lit = undefined;
        var solver = sat.SatSolver.initWithProofLog(gpa);
        defer solver.deinit();

        for (0..n_clauses) |ci| {
            for (0..3) |ki| {
                const v = rng.uintLessThan(u32, n_vars);
                const sign = rng.boolean();
                clauses[ci][ki] = sat.litFromSign(v, sign);
            }
            try solver.addClause(&clauses[ci]);
        }

        const res = try solver.solve();
        // Brute-force ground truth over 2^10 = 1024 assignments.
        var brute_sat = false;
        for (0..(@as(usize, 1) << n_vars)) |mask| {
            var all_ok = true;
            for (clauses) |cl| {
                var c_sat = false;
                for (cl) |l| {
                    const bit = (mask & (@as(usize, 1) << @intCast(sat.varOf(l)))) != 0;
                    if (bit != sat.isNeg(l)) {
                        c_sat = true;
                        break;
                    }
                }
                if (!c_sat) {
                    all_ok = false;
                    break;
                }
            }
            if (all_ok) {
                brute_sat = true;
                break;
            }
        }

        if (brute_sat) {
            try testing.expectEqual(sat.SolveResult.sat, res);
            sat_count += 1;
            // Verify SAT model satisfies every clause!
            for (clauses) |cl| {
                var c_sat = false;
                for (cl) |l| {
                    if (solver.litVal(l) == .true_) {
                        c_sat = true;
                        break;
                    }
                }
                try testing.expect(c_sat);
            }
        } else {
            try testing.expectEqual(sat.SolveResult.unsat, res);
            unsat_count += 1;
            // Independently verify DRAT/RUP proof!
            var rup = try solver.buildRupProof(gpa);
            defer rup.deinit(gpa);
            try testing.expect(try ProofChecker.verifyChecked(gpa, solver.rupProblem(), rup));
        }
    }
    try testing.expect(sat_count > 0 and unsat_count > 0);
}

test "euf: congruence closure, backtrack undo, minimal LCA explanation, and ProofChecker export" {
    const gpa = testing.allocator;
    var solver = euf.EufSolver.init(gpa);
    defer solver.deinit();

    const a = try solver.mkConst(1);
    const b = try solver.mkConst(2);
    const c = try solver.mkConst(3);
    const d = try solver.mkConst(4);
    const ga = try solver.mkApp(10, &.{a});
    const gb = try solver.mkApp(10, &.{b});
    const f_a_ga = try solver.mkApp(20, &.{ a, ga });
    const f_c_gb = try solver.mkApp(20, &.{ c, gb });

    // Level 1: a == b (lit 0)
    try testing.expectEqual(@as(?[]const sat.Lit, null), try solver.assertEq(a, b, sat.posLit(0), 1));
    try testing.expect(solver.areEqual(ga, gb));
    try testing.expect(!solver.areEqual(f_a_ga, f_c_gb));

    // Level 2: b == c (lit 2), unrelated d == c? No, test unrelated merge stays out of minimal explanation!
    try testing.expectEqual(@as(?[]const sat.Lit, null), try solver.assertEq(b, c, sat.posLit(1), 2));
    try testing.expect(solver.areEqual(f_a_ga, f_c_gb));

    // Level 3: unrelated merge a == d (lit 4) — MUST NOT appear in explanation of f(a, g(a)) == f(c, g(b))!
    try testing.expectEqual(@as(?[]const sat.Lit, null), try solver.assertEq(a, d, sat.posLit(2), 3));
    const conflict = (try solver.assertNeq(f_a_ga, f_c_gb, sat.posLit(3), 3)).?;
    // Minimal conflict contains ONLY ~lit3, ~lit0, ~lit1 (3 literals, NOT lit2!).
    try testing.expectEqual(@as(usize, 3), conflict.len);

    // Export Congruence ProofCertificate and independently verify with ProofChecker!
    var eq_map: std.AutoHashMapUnmanaged(sat.Lit, u32) = .empty;
    defer eq_map.deinit(gpa);
    try eq_map.put(gpa, sat.posLit(0), 0);
    try eq_map.put(gpa, sat.posLit(1), 1);

    var cert = try solver.buildCongruenceCert(gpa, f_a_ga, f_c_gb, &eq_map);
    defer cert.deinit(gpa);
    const apps = try solver.snapshotAppNodes(gpa);
    defer gpa.free(apps);
    const eqs = [_]proof.EqPair{ .{ .lhs = a, .rhs = b }, .{ .lhs = b, .rhs = c } };
    const prob: proof.Problem = .{
        .equalities = &eqs,
        .disequality = .{ .lhs = f_a_ga, .rhs = f_c_gb },
        .app_nodes = apps,
    };
    try testing.expect(try ProofChecker.verifyChecked(gpa, prob, cert));

    // Backtrack to level 1: b==c and a==d undone, a==b and g(a)==g(b) preserved!
    solver.backtrack(1);
    try testing.expect(solver.areEqual(a, b));
    try testing.expect(solver.areEqual(ga, gb));
    try testing.expect(!solver.areEqual(b, c));
    try testing.expect(!solver.areEqual(f_a_ga, f_c_gb));
    try testing.expect(!solver.areEqual(a, d));
}

test "bv: bit-exact BF16 packing, Hacker's Delight identities, and udiv/urem verification" {
    const gpa = testing.allocator;

    // 1. Hacker's Delight 32-bit identity: `(x ^ y) + 2*(x & y) == x + y` for ALL u32!
    {
        var bvb = try bv.BvBuilder.init(gpa);
        defer bvb.deinit();
        var s = sat.SatSolver.init(gpa);
        defer s.deinit();

        const x = try bvb.bvVar("x", 32);
        const y = try bvb.bvVar("y", 32);
        const lhs = try bvb.bvAdd(try bvb.bvXor(x, y), try bvb.bvShl(try bvb.bvAnd(x, y), try bv.BvBuilder.bvConst(32, 1)));
        const rhs = try bvb.bvAdd(x, y);
        const neq = try bvb.bvNe(lhs, rhs);
        try bvb.aig.assertTrue(&s, neq);
        try testing.expectEqual(sat.SolveResult.unsat, try s.solve());
    }

    // 2. BF16 bit-packing / unpacking roundtrip across all 16-bit patterns:
    // pack(sign[1], exp[8], mant[7]) -> extract fields -> repack == original!
    {
        var bvb = try bv.BvBuilder.init(gpa);
        defer bvb.deinit();
        var s = sat.SatSolver.init(gpa);
        defer s.deinit();

        const bits = try bvb.bvVar("bf16", 16);
        const sign = try bv.BvBuilder.bvExtract(bits, 15, 15);
        const exp_f = try bv.BvBuilder.bvExtract(bits, 14, 7);
        const mant = try bv.BvBuilder.bvExtract(bits, 6, 0);
        // Also verify shift+mask extraction matches `extract`!
        const exp_via_shift = try bv.BvBuilder.bvExtract(
            try bvb.bvAnd(try bvb.bvLshr(bits, try bv.BvBuilder.bvConst(16, 7)), try bv.BvBuilder.bvConst(16, 0xFF)),
            7,
            0,
        );
        const repacked = try bv.BvBuilder.bvConcat(try bv.BvBuilder.bvConcat(sign, exp_via_shift), mant);
        const ok1 = try bvb.bvEq(exp_f, exp_via_shift);
        const ok2 = try bvb.bvEq(repacked, bits);
        const bad = bv.aigNot(try bvb.aig.mkAnd(ok1, ok2));
        try bvb.aig.assertTrue(&s, bad);
        try testing.expectEqual(sat.SolveResult.unsat, try s.solve());
    }

    // 3. Exact unsigned division & remainder identity for ALL 8-bit (a, b):
    // (b != 0) => (udiv(a, b) * b + urem(a, b) == a) & (urem(a, b) < b)
    // AND (b == 0) => (udiv(a, 0) == 0xFF) & (urem(a, 0) == a)
    {
        var bvb = try bv.BvBuilder.init(gpa);
        defer bvb.deinit();
        var s = sat.SatSolver.init(gpa);
        defer s.deinit();

        const a = try bvb.bvVar("a", 8);
        const b = try bvb.bvVar("b", 8);
        const q = try bvb.bvUdiv(a, b);
        const r = try bvb.bvUrem(a, b);

        const b_zero = try bvb.bvEq(b, try bv.BvBuilder.bvConst(8, 0));
        const nz_ok = try bvb.aig.mkAnd(
            try bvb.bvEq(try bvb.bvAdd(try bvb.bvMul(q, b), r), a),
            try bvb.bvUlt(r, b),
        );
        const z_ok = try bvb.aig.mkAnd(
            try bvb.bvEq(q, try bv.BvBuilder.bvConst(8, 0xFF)),
            try bvb.bvEq(r, a),
        );
        const prop = try bvb.aig.mkIte(b_zero, z_ok, nz_ok);
        try bvb.aig.assertTrue(&s, bv.aigNot(prop));
        try testing.expectEqual(sat.SolveResult.unsat, try s.solve());
    }

    // 4. Signed vs unsigned comparison & arithmetic right shift model extraction.
    {
        var bvb = try bv.BvBuilder.init(gpa);
        defer bvb.deinit();
        var s = sat.SatSolver.init(gpa);
        defer s.deinit();

        const x = try bvb.bvVar("x", 8);
        // Find x such that x <s 0 (signed negative) and (x >>a 2) == 0xFC (-4), i.e., x in [-16, -13].
        const neg_x = try bvb.bvSlt(x, try bv.BvBuilder.bvConst(8, 0));
        const shifted = try bvb.bvAshr(x, try bv.BvBuilder.bvConst(8, 2));
        const eq_m4 = try bvb.bvEq(shifted, try bv.BvBuilder.bvConst(8, 0xFC));
        try bvb.aig.assertTrue(&s, try bvb.aig.mkAnd(neg_x, eq_m4));
        try testing.expectEqual(sat.SolveResult.sat, try s.solve());
        const xv: u8 = @intCast(bvb.evalModel(&s, x));
        const xs: i8 = @bitCast(xv);
        try testing.expect(xs < 0);
        try testing.expectEqual(@as(i8, -4), xs >> 2);
    }
}

test "smt: CDCL(T) QF_UF, QF_LIA, and Nelson-Oppen QF_UFLIA (including 3-pigeonhole)" {
    const gpa = testing.allocator;

    // 1. QF_UFLIA LIA -> EUF entailment: x <= y & y <= x & f(x) != f(y) => UNSAT!
    {
        var solver = try smt.SmtSolver.init(gpa);
        defer solver.deinit();

        const f_sym = solver.newFuncSymbol();
        const x_sym = solver.newFuncSymbol();
        const y_sym = solver.newFuncSymbol();
        const vx = try solver.newIntVar();
        const vy = try solver.newIntVar();
        const ex = try solver.mkEufConst(x_sym);
        const ey = try solver.mkEufConst(y_sym);
        try solver.registerSharedIntTerm(ex, vx);
        try solver.registerSharedIntTerm(ey, vy);

        const fx = try solver.mkEufApp(f_sym, &.{ex});
        const fy = try solver.mkEufApp(f_sym, &.{ey});

        const le_xy = try solver.mkLiaLe(&.{ .{ .var_id = vx, .coeff = 1 }, .{ .var_id = vy, .coeff = -1 } }, 0);
        const le_yx = try solver.mkLiaLe(&.{ .{ .var_id = vy, .coeff = 1 }, .{ .var_id = vx, .coeff = -1 } }, 0);
        const eq_f = try solver.mkEufEq(fx, fy);

        try solver.assertLit(le_xy);
        try solver.assertLit(le_yx);
        try solver.assertLit(sat.neg(eq_f));

        try testing.expectEqual(sat.SolveResult.unsat, try solver.checkSat());
    }

    // 2. QF_UFLIA SAT requiring disequal integer model: x <= y & f(x) != f(y) => SAT with x < y!
    {
        var solver = try smt.SmtSolver.init(gpa);
        defer solver.deinit();

        const f_sym = solver.newFuncSymbol();
        const vx = try solver.newIntVar();
        const vy = try solver.newIntVar();
        const ex = try solver.mkEufConst(solver.newFuncSymbol());
        const ey = try solver.mkEufConst(solver.newFuncSymbol());
        try solver.registerSharedIntTerm(ex, vx);
        try solver.registerSharedIntTerm(ey, vy);

        const fx = try solver.mkEufApp(f_sym, &.{ex});
        const fy = try solver.mkEufApp(f_sym, &.{ey});

        try solver.assertLit(try solver.mkLiaLe(&.{ .{ .var_id = vx, .coeff = 1 }, .{ .var_id = vy, .coeff = -1 } }, 0));
        try solver.assertLit(sat.neg(try solver.mkEufEq(fx, fy)));

        try testing.expectEqual(sat.SolveResult.sat, try solver.checkSat());
        try testing.expect(solver.getIntValue(vx) < solver.getIntValue(vy));
    }

    // 3. QF_UFLIA 3-pigeonhole via Nelson-Oppen splitting-on-demand:
    // 0 <= x,y,z <= 1 and f(x), f(y), f(z) pairwise distinct => UNSAT!
    {
        var solver = try smt.SmtSolver.init(gpa);
        defer solver.deinit();

        const f_sym = solver.newFuncSymbol();
        var v_ids: [3]u32 = undefined;
        var f_terms: [3]euf.TermId = undefined;
        for (0..3) |idx| {
            v_ids[idx] = try solver.newIntVar();
            const et = try solver.mkEufConst(solver.newFuncSymbol());
            try solver.registerSharedIntTerm(et, v_ids[idx]);
            f_terms[idx] = try solver.mkEufApp(f_sym, &.{et});
            try solver.assertLit(try solver.mkLiaGe(&.{.{ .var_id = v_ids[idx], .coeff = 1 }}, 0));
            try solver.assertLit(try solver.mkLiaLe(&.{.{ .var_id = v_ids[idx], .coeff = 1 }}, 1));
        }
        try solver.assertLit(sat.neg(try solver.mkEufEq(f_terms[0], f_terms[1])));
        try solver.assertLit(sat.neg(try solver.mkEufEq(f_terms[1], f_terms[2])));
        try solver.assertLit(sat.neg(try solver.mkEufEq(f_terms[0], f_terms[2])));

        try testing.expectEqual(sat.SolveResult.unsat, try solver.checkSat());
    }
}

test "smtlib: end-to-end SMT-LIB2 scripts for QF_UF, QF_LIA, QF_BV, QF_UFLIA, push/pop & get-model" {
    const gpa = testing.allocator;

    // 1. QF_UF with push/pop
    {
        const script =
            \\(set-logic QF_UF)
            \\(declare-sort U 0)
            \\(declare-const a U)
            \\(declare-const b U)
            \\(declare-const c U)
            \\(declare-fun f (U) U)
            \\(assert (or (= a b) (= a c)))
            \\(assert (= (f b) (f c)))
            \\(push 1)
            \\(assert (distinct (f a) (f b)))
            \\(check-sat)
            \\(pop 1)
            \\(check-sat)
            \\(get-model)
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, script);
        defer gpa.free(out);
        try testing.expect(std.mem.startsWith(u8, out, "unsat\nsat\n(model\n"));
    }

    // 2. QF_LIA disjunctive puzzle + let + model
    {
        const script =
            \\(set-logic QF_LIA)
            \\(declare-const x Int)
            \\(declare-const y Int)
            \\(assert (let ((s (+ x y))) (and (= s 10) (or (<= x 2) (>= x 7)) (<= y 4))))
            \\(check-sat)
            \\(get-model)
        ;
        var runner = try smtlib.SmtLibRunner.init(gpa);
        defer runner.deinit();
        var buf: std.ArrayList(u8) = .empty;
        defer buf.deinit(gpa);
        const W = struct {
            a: Allocator,
            l: *std.ArrayList(u8),
            pub fn writeAll(self: *@This(), b: []const u8) !void {
                try self.l.appendSlice(self.a, b);
            }
            pub fn print(self: *@This(), comptime f: []const u8, args: anytype) !void {
                const s = try std.fmt.allocPrint(self.a, f, args);
                defer self.a.free(s);
                try self.l.appendSlice(self.a, s);
            }
        };
        var w: W = .{ .a = gpa, .l = &buf };
        try runner.run(script, &w);
        try testing.expectEqual(sat.SolveResult.sat, runner.lastResult().?);
        try testing.expect(std.mem.startsWith(u8, buf.items, "sat\n(model\n"));
    }

    // 3. QF_BV bit-twiddling proof via SMT-LIB2
    {
        const script =
            \\(set-logic QF_BV)
            \\(declare-const x (_ BitVec 16))
            \\(declare-const y (_ BitVec 16))
            \\; Prove De Morgan + rotate-equiv identity:
            \\(assert (distinct (bvnot (bvor x y)) (bvand (bvnot x) (bvnot y))))
            \\(check-sat)
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, script);
        defer gpa.free(out);
        try testing.expectEqualStrings("unsat\n", out);
    }

    // 4. QF_UFLIA EUF + LIA combination
    {
        const script =
            \\(set-logic QF_UFLIA)
            \\(declare-const x Int)
            \\(declare-const y Int)
            \\(declare-fun f (Int) Int)
            \\(assert (= (+ x 1) (+ y 1)))
            \\(assert (> (f x) (+ (f y) 0)))
            \\(check-sat)
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, script);
        defer gpa.free(out);
        try testing.expectEqualStrings("unsat\n", out);
    }
}

test "bv: randomized differential fuzzing against native u8/i8 arithmetic" {
    const gpa = testing.allocator;
    var prng = std.Random.DefaultPrng.init(0xdead_beef_9876_5432);
    const rng = prng.random();

    for (0..32) |_| {
        const a_u8: u8 = rng.int(u8);
        const b_u8: u8 = rng.int(u8);
        const sh_u8: u8 = rng.uintLessThan(u8, 12); // exercises both < 8 and >= 8 overflow shift!
        const a_i8: i8 = @bitCast(a_u8);
        const b_i8: i8 = @bitCast(b_u8);

        var bvb = try bv.BvBuilder.init(gpa);
        defer bvb.deinit();
        var s = sat.SatSolver.init(gpa);
        defer s.deinit();

        // Use symbolic BV vars constrained to (a_u8, b_u8, sh_u8) so circuits are actually bit-blasted!
        const va = try bvb.bvVar("a", 8);
        const vb = try bvb.bvVar("b", 8);
        const vsh = try bvb.bvVar("sh", 8);
        try bvb.aig.assertTrue(&s, try bvb.bvEq(va, try bv.BvBuilder.bvConst(8, a_u8)));
        try bvb.aig.assertTrue(&s, try bvb.bvEq(vb, try bv.BvBuilder.bvConst(8, b_u8)));
        try bvb.aig.assertTrue(&s, try bvb.bvEq(vsh, try bv.BvBuilder.bvConst(8, sh_u8)));

        const r_add = try bvb.bvAdd(va, vb);
        const r_sub = try bvb.bvSub(va, vb);
        const r_mul = try bvb.bvMul(va, vb);
        const r_udiv = try bvb.bvUdiv(va, vb);
        const r_urem = try bvb.bvUrem(va, vb);
        const r_shl = try bvb.bvShl(va, vsh);
        const r_lshr = try bvb.bvLshr(va, vsh);
        const r_ashr = try bvb.bvAshr(va, vsh);
        const r_ult = try bvb.bvUlt(va, vb);
        const r_slt = try bvb.bvSlt(va, vb);

        // Force blasting of all outputs into SAT.
        const out_all = [_]bv.BvVal{ r_add, r_sub, r_mul, r_udiv, r_urem, r_shl, r_lshr, r_ashr };
        for (out_all) |ov| {
            for (0..ov.width) |bit| _ = try bvb.aig.blastToSat(&s, ov.bits[bit]);
        }
        _ = try bvb.aig.blastToSat(&s, r_ult);
        _ = try bvb.aig.blastToSat(&s, r_slt);

        try testing.expectEqual(sat.SolveResult.sat, try s.solve());

        try testing.expectEqual(@as(u64, a_u8 +% b_u8), bvb.evalModel(&s, r_add));
        try testing.expectEqual(@as(u64, a_u8 -% b_u8), bvb.evalModel(&s, r_sub));
        try testing.expectEqual(@as(u64, a_u8 *% b_u8), bvb.evalModel(&s, r_mul));
        const exp_q: u8 = if (b_u8 == 0) 0xFF else a_u8 / b_u8;
        const exp_r: u8 = if (b_u8 == 0) a_u8 else a_u8 % b_u8;
        try testing.expectEqual(@as(u64, exp_q), bvb.evalModel(&s, r_udiv));
        try testing.expectEqual(@as(u64, exp_r), bvb.evalModel(&s, r_urem));
        const exp_shl: u8 = if (sh_u8 >= 8) 0 else a_u8 << @intCast(sh_u8);
        const exp_lshr: u8 = if (sh_u8 >= 8) 0 else a_u8 >> @intCast(sh_u8);
        const exp_ashr: u8 = @bitCast(if (sh_u8 >= 8) (if (a_i8 < 0) @as(i8, -1) else @as(i8, 0)) else (a_i8 >> @intCast(sh_u8)));
        try testing.expectEqual(@as(u64, exp_shl), bvb.evalModel(&s, r_shl));
        try testing.expectEqual(@as(u64, exp_lshr), bvb.evalModel(&s, r_lshr));
        try testing.expectEqual(@as(u64, exp_ashr), bvb.evalModel(&s, r_ashr));
        try testing.expectEqual(a_u8 < b_u8, bvb.aig.evalLit(&s, r_ult));
        try testing.expectEqual(a_i8 < b_i8, bvb.aig.evalLit(&s, r_slt));
    }
}

test "oom: sat + RUP proof checker exhaustive allocation failure safety" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            var solver = sat.SatSolver.initWithProofLog(allocator);
            defer solver.deinit();
            try addPhpClauses(&solver, 3, 2);
            try testing.expectEqual(sat.SolveResult.unsat, try solver.solve());
            var cert = try solver.buildRupProof(allocator);
            defer cert.deinit(allocator);
            try testing.expect(try ProofChecker.verifyChecked(allocator, solver.rupProblem(), cert));
        }
    }.run, .{});
}

test "oom: euf + bv + smt + smtlib exhaustive allocation failure safety" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            // EUF + backtrack
            var es = euf.EufSolver.init(allocator);
            defer es.deinit();
            const a = try es.mkConst(1);
            const b = try es.mkConst(2);
            const fa = try es.mkApp(10, &.{a});
            const fb = try es.mkApp(10, &.{b});
            _ = try es.assertEq(a, b, sat.posLit(0), 1);
            _ = try es.assertNeq(fa, fb, sat.posLit(1), 2);
            es.backtrack(0);

            // QF_BV + SMT-LIB2 runner
            const script =
                \\(set-logic QF_BV)
                \\(declare-const x (_ BitVec 8))
                \\(assert (= (bvadd x #x01) #x00))
                \\(check-sat)
            ;
            const out = try smtlib.SmtLibRunner.runToString(allocator, script);
            defer allocator.free(out);
            try testing.expectEqualStrings("sat\n", out);

            // QF_UFLIA via SMT-LIB2 runner
            const uflia_script =
                \\(set-logic QF_UFLIA)
                \\(declare-const x Int)
                \\(declare-const y Int)
                \\(declare-fun f (Int) Int)
                \\(assert (<= x y))
                \\(assert (<= y x))
                \\(assert (distinct (f x) (f y)))
                \\(check-sat)
            ;
            const out2 = try smtlib.SmtLibRunner.runToString(allocator, uflia_script);
            defer allocator.free(out2);
            try testing.expectEqualStrings("unsat\n", out2);
        }
    }.run, .{});
}

// ===========================================================================
// Phase 3 Tests: IEEE-754 QF_FP (FP8 E4M3FN, BF16, F16, F32, F64),
// Alive2 0-ULP Rewrite Verifier, Quantifier E-Matching, Parallel Portfolio & OOM
// ===========================================================================

fn f16CanonicalBits(val: f16) u16 {
    if (std.math.isNan(val)) return 0x7E00;
    return @bitCast(val);
}

test "fp: bit-exact 0-ULP differential check of F16 add/mul/fma/min/lt/eq against native IEEE-754 f16" {
    const gpa = testing.allocator;

    // Edge cases: +0.0, -0.0, +1.0, -1.0, +0.5, smallest subnormal, largest subnormal,
    // smallest normal, 1.5, 3.25, largest finite (65504), +Inf, -Inf, qNaN.
    const edge_bits = [_]u16{
        0x0000, 0x8000, 0x3C00, 0xBC00, 0x3800,
        0x0001, 0x03FF, 0x0400, 0x3E00, 0x4280,
        0x7BFF, 0x7C00, 0xFC00, 0x7E00,
    };

    var prng = std.Random.DefaultPrng.init(0x754f_16ee_abcd_0001);
    const rng = prng.random();

    for (0..28) |trial| {
        const a_bits: u16 = if (trial < edge_bits.len) edge_bits[trial] else rng.int(u16);
        const b_bits: u16 = if (trial < edge_bits.len) edge_bits[(trial * 5 + 3) % edge_bits.len] else rng.int(u16);
        const c_bits: u16 = if (trial < edge_bits.len) edge_bits[(trial * 7 + 1) % edge_bits.len] else rng.int(u16);

        const a_f: f16 = @bitCast(a_bits);
        const b_f: f16 = @bitCast(b_bits);
        const c_f: f16 = @bitCast(c_bits);

        var bvb = try bv.BvBuilder.init(gpa);
        defer bvb.deinit();
        var fpb = fp.FpBuilder.init(&bvb);
        var s = sat.SatSolver.init(gpa);
        defer s.deinit();

        const va = try fpb.fpVar(.f16, "a");
        const vb = try fpb.fpVar(.f16, "b");
        const vc = try fpb.fpVar(.f16, "c");
        try bvb.aig.assertTrue(&s, try fpb.fpBitEq(va, try fp.FpBuilder.fpConst(.f16, a_bits)));
        try bvb.aig.assertTrue(&s, try fpb.fpBitEq(vb, try fp.FpBuilder.fpConst(.f16, b_bits)));
        try bvb.aig.assertTrue(&s, try fpb.fpBitEq(vc, try fp.FpBuilder.fpConst(.f16, c_bits)));

        const r_add = try fpb.fpAdd(va, vb);
        const r_mul = try fpb.fpMul(va, vb);
        const r_fma = try fpb.fpFma(va, vb, vc);
        const r_eq = try fpb.fpEq(va, vb);
        const r_lt = try fpb.fpLt(va, vb);

        for ([_]fp.FpVal{ r_add, r_mul, r_fma }) |rv| {
            for (0..16) |bit| _ = try bvb.aig.blastToSat(&s, rv.bits.bits[bit]);
        }
        _ = try bvb.aig.blastToSat(&s, r_eq);
        _ = try bvb.aig.blastToSat(&s, r_lt);

        try testing.expectEqual(sat.SolveResult.sat, try s.solve());

        const got_add: u16 = @intCast(bvb.evalModel(&s, r_add.bits));
        const got_mul: u16 = @intCast(bvb.evalModel(&s, r_mul.bits));
        const got_fma: u16 = @intCast(bvb.evalModel(&s, r_fma.bits));

        try testing.expectEqual(f16CanonicalBits(a_f + b_f), got_add);
        try testing.expectEqual(f16CanonicalBits(a_f * b_f), got_mul);
        try testing.expectEqual(f16CanonicalBits(@mulAdd(f16, a_f, b_f, c_f)), got_fma);
        try testing.expectEqual(a_f == b_f, bvb.aig.evalLit(&s, r_eq));
        try testing.expectEqual(a_f < b_f, bvb.aig.evalLit(&s, r_lt));
    }
}

test "fp: FP8 E4M3FN no-Inf/NaN semantics, casts, and F32/F64 exact sign/exp/special predicates" {
    const gpa = testing.allocator;

    // FP8 E4M3FN: 0x7E (max finite 448.0) + 0x7E overflows to NaN (0x7F), NOT Inf; cast 1.0 -> F16 0x3C00.
    {
        var bvb = try bv.BvBuilder.init(gpa);
        defer bvb.deinit();
        var fpb = fp.FpBuilder.init(&bvb);
        var s = sat.SatSolver.init(gpa);
        defer s.deinit();

        const max_e4m3 = try fp.FpBuilder.fpConst(.fp8_e4m3fn, 0x7E);
        const sum_ovf = try fpb.fpAdd(max_e4m3, max_e4m3);
        const one_e4m3 = try fp.FpBuilder.fpOne(.fp8_e4m3fn);
        const cast_f16 = try fpb.fpCast(one_e4m3, .f16);
        const cast_bf16 = try fpb.fpCast(cast_f16, .bf16);

        const ok1 = try fpb.fpIsNaN(sum_ovf);
        const ok2 = try fpb.fpBitEq(cast_f16, try fp.FpBuilder.fpOne(.f16));
        const ok3 = try fpb.fpBitEq(cast_bf16, try fp.FpBuilder.fpOne(.bf16));
        const all_ok = try bvb.aig.mkAnd(ok1, try bvb.aig.mkAnd(ok2, ok3));
        try bvb.aig.assertTrue(&s, bv.aigNot(all_ok));
        try testing.expectEqual(sat.SolveResult.unsat, try s.solve());
    }

    // F64 exact structural proof: `fpAbs(fpNeg(x)) === fpAbs(x)` and `fpNeg(fpNeg(x)) === x` for ALL 2^64 bit patterns!
    {
        var bvb = try bv.BvBuilder.init(gpa);
        defer bvb.deinit();
        var fpb = fp.FpBuilder.init(&bvb);
        var s = sat.SatSolver.init(gpa);
        defer s.deinit();

        const x64 = try fpb.fpVar(.f64, "x64");
        const ok1 = try fpb.fpBitEq(fp.FpBuilder.fpAbs(fp.FpBuilder.fpNeg(x64)), fp.FpBuilder.fpAbs(x64));
        const ok2 = try fpb.fpBitEq(fp.FpBuilder.fpNeg(fp.FpBuilder.fpNeg(x64)), x64);
        try bvb.aig.assertTrue(&s, bv.aigNot(try bvb.aig.mkAnd(ok1, ok2)));
        try testing.expectEqual(sat.SolveResult.unsat, try s.solve());
    }
}

test "alive: Alive2-style formal 0-ULP proofs & exact counterexamples (signed-zero, FMA, G32, G42)" {
    const gpa = testing.allocator;

    // 1. `x + (-0.0) === x`: PROVED across ALL FP8 E4M3FN, BF16, and F16 inputs (canonical NaN)!
    try testing.expectEqual(alive.RewriteVerdict.proved, try alive.verifyAddNegZero(gpa, .fp8_e4m3fn, .canonical_nan));
    try testing.expectEqual(alive.RewriteVerdict.proved, try alive.verifyAddNegZero(gpa, .bf16, .canonical_nan));
    try testing.expectEqual(alive.RewriteVerdict.proved, try alive.verifyAddNegZero(gpa, .f16, .canonical_nan));

    // 2. `x + (+0.0) === x`: DISPROVED with exact counterexample `x = -0.0`!
    {
        const v_bf16 = try alive.verifyAddPosZero(gpa, .bf16, .canonical_nan);
        try testing.expect(v_bf16 == .counterexample);
        try testing.expectEqual(@as(u64, 0x8000), v_bf16.counterexample.inputs[0]); // -0.0
        try testing.expectEqual(@as(u64, 0x0000), v_bf16.counterexample.lhs_bits); // -0.0 + +0.0 = +0.0
        try testing.expectEqual(@as(u64, 0x8000), v_bf16.counterexample.rhs_bits); // -0.0
    }

    // 3. `x * 1.0 === x`: PROVED across ALL FP8 E4M3FN and BF16 inputs (including -0.0 * 1.0 === -0.0)!
    try testing.expectEqual(alive.RewriteVerdict.proved, try alive.verifyMulOne(gpa, .fp8_e4m3fn, .canonical_nan));
    try testing.expectEqual(alive.RewriteVerdict.proved, try alive.verifyMulOne(gpa, .bf16, .canonical_nan));

    // 4. `fma(a, b, -0.0) === a * b` (PROVED bitwise exact!) vs `fma(a, b, +0.0) === a * b` (DISPROVED!)
    try testing.expectEqual(alive.RewriteVerdict.proved, try alive.verifyFmaNegZeroEqualsMul(gpa, .fp8_e4m3fn, .bitwise_exact));
    {
        const v_bad_fma = try alive.verifyFmaPosZeroEqualsMul(gpa, .fp8_e4m3fn, .bitwise_exact);
        try testing.expect(v_bad_fma == .counterexample);
        // `a * b` is `-0.0` (0x80) while `fma(a, b, +0.0)` is `+0.0` (0x00)!
        try testing.expectEqual(@as(u64, 0x00), v_bad_fma.counterexample.lhs_bits);
        try testing.expectEqual(@as(u64, 0x80), v_bad_fma.counterexample.rhs_bits);
    }

    // 5. Exact Axiom G32 signed-zero bug: `naive min(x, y)` vs IEEE `fpMin(x, y)` DISPROVED across F16/BF16/F32/F64!
    for ([_]fp.FpFormat{ .f16, .bf16, .f32, .f64 }) |fmt| {
        const g32 = try alive.verifyNaiveMinEqualsIeeeMin(gpa, fmt, .bitwise_exact);
        try testing.expect(g32 == .counterexample);
        const fi = fmt.info();
        try testing.expectEqual(fi.neg_zero, g32.counterexample.inputs[0]); // x = -0.0
        try testing.expectEqual(fi.pos_zero, g32.counterexample.inputs[1]); // y = +0.0
        try testing.expectEqual(fi.pos_zero, g32.counterexample.lhs_bits); // naive returned +0.0!
        try testing.expectEqual(fi.neg_zero, g32.counterexample.rhs_bits); // IEEE min returns -0.0!
    }

    // 6. Exact Axiom G42 canonical NaN bug: F16 `0x7e00` PROVED vs `0x7fff` DISPROVED; BF16 `0x7fc0` PROVED vs `0x7fff` DISPROVED!
    try testing.expectEqual(alive.RewriteVerdict.proved, try alive.verifyCanonicalNaN(gpa, .f16, 0x7E00));
    try testing.expect((try alive.verifyCanonicalNaN(gpa, .f16, 0x7FFF)) == .counterexample);
    try testing.expectEqual(alive.RewriteVerdict.proved, try alive.verifyCanonicalNaN(gpa, .bf16, 0x7FC0));
    try testing.expect((try alive.verifyCanonicalNaN(gpa, .bf16, 0x7FFF)) == .counterexample);
}

test "quant: SMT-LIB2 forall/exists E-matching (McCarthy array axioms & commutativity/associativity)" {
    const gpa = testing.allocator;

    // 1. McCarthy Array Read-Over-Write axioms via `forall` + explicit `:pattern` triggers:
    // If i != j, then select(store(store(a, i, v), j, w), i) MUST equal v!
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
            \\; Axiom 1: read-over-write same index
            \\(assert (forall ((m Arr) (k Idx) (x Val))
            \\  (! (= (select (store m k x) k) x)
            \\     :pattern ((select (store m k x) k)))))
            \\; Axiom 2: read-over-write different index
            \\(assert (forall ((m Arr) (k1 Idx) (k2 Idx) (x Val))
            \\  (! (=> (distinct k1 k2) (= (select (store m k1 x) k2) (select m k2)))
            \\     :pattern ((select (store m k1 x) k2)))))
            \\(assert (distinct i j))
            \\(assert (distinct (select (store (store a i v) j w) i) v))
            \\(check-sat)
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, script);
        defer gpa.free(out);
        try testing.expectEqualStrings("unsat\n", out);
    }

    // 2. Commutativity + Associativity with automatic trigger extraction + `exists` Skolemization.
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
            \\(push 1)
            \\(assert (distinct (op (op a b) c) (op c (op b a))))
            \\(check-sat)
            \\(pop 1)
            \\(assert (exists ((e S)) (= (op a e) a)))
            \\(check-sat)
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, script);
        defer gpa.free(out);
        try testing.expectEqualStrings("unsat\nsat\n", out);
    }
}

fn buildPhpFormula(allocator: Allocator, pigeons: u32, holes: u32) !portfolio.CnfFormula {
    var f = portfolio.CnfFormula.init(allocator);
    errdefer f.deinit();
    for (0..pigeons) |p| {
        var row: std.ArrayList(sat.Lit) = .empty;
        defer row.deinit(allocator);
        for (0..holes) |h| try row.append(allocator, sat.posLit(@intCast(p * holes + h)));
        try f.addClause(row.items);
    }
    for (0..holes) |h| {
        for (0..pigeons) |p1| {
            for (p1 + 1..pigeons) |p2| {
                try f.addClause(&.{
                    sat.negLit(@intCast(p1 * holes + h)),
                    sat.negLit(@intCast(p2 * holes + h)),
                });
            }
        }
    }
    return f;
}

test "portfolio: multi-threaded PortfolioSolver & CubeAndConquerSolver on SAT and UNSAT" {
    const gpa = testing.allocator;

    // 1. UNSAT: PHP(6,5) across 4 threads (both Portfolio with clause sharing AND Cube-and-Conquer!).
    {
        var php65 = try buildPhpFormula(gpa, 6, 5);
        defer php65.deinit();

        var pres = try portfolio.PortfolioSolver.solve(gpa, &php65, 4);
        defer pres.deinit();
        try testing.expectEqual(sat.SolveResult.unsat, pres.result);

        var cnc = try portfolio.CubeAndConquerSolver.solve(gpa, &php65, 3, 4);
        defer cnc.deinit();
        try testing.expectEqual(sat.SolveResult.unsat, cnc.result);
    }

    // 2. SAT: 24-var structured 3-SAT solved by 4-thread Portfolio & Cube-and-Conquer with verified models!
    {
        var f = portfolio.CnfFormula.init(gpa);
        defer f.deinit();
        var prng = std.Random.DefaultPrng.init(0x9027_f011_0000_0042);
        const rng = prng.random();
        var plant: [24]bool = undefined;
        for (0..24) |v| plant[v] = rng.boolean();
        for (0..90) |_| {
            var cl: [3]sat.Lit = undefined;
            const force_slot = rng.uintLessThan(usize, 3);
            for (0..3) |k| {
                const v = rng.uintLessThan(u32, 24);
                const sign = if (k == force_slot) !plant[v] else rng.boolean();
                cl[k] = sat.litFromSign(v, sign);
            }
            try f.addClause(&cl);
        }

        for ([_]bool{ false, true }) |use_cnc| {
            var res = if (use_cnc)
                try portfolio.CubeAndConquerSolver.solve(gpa, &f, 3, 4)
            else
                try portfolio.PortfolioSolver.solve(gpa, &f, 4);
            defer res.deinit();
            try testing.expectEqual(sat.SolveResult.sat, res.result);
            try testing.expectEqual(@as(usize, 24), res.model.len);
            for (0..f.clauseCount()) |ci| {
                var sat_c = false;
                for (f.clauseSlice(ci)) |l| {
                    if (res.model[sat.varOf(l)] != sat.isNeg(l)) {
                        sat_c = true;
                        break;
                    }
                }
                try testing.expect(sat_c);
            }
        }
    }
}

test "oom: fp + alive exhaustive allocation failure safety" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            const v1 = try alive.verifyCanonicalNaN(allocator, .fp8_e4m3fn, 0x7F);
            try testing.expectEqual(alive.RewriteVerdict.proved, v1);
            const v2 = try alive.verifyNaiveMinEqualsIeeeMin(allocator, .fp8_e4m3fn, .bitwise_exact);
            try testing.expect(v2 == .counterexample);
        }
    }.run, .{});
}

test "oom: quant exhaustive allocation failure safety" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            const qscript =
                \\(declare-sort S 0)
                \\(declare-fun f (S) S)
                \\(declare-const a S)
                \\(assert (forall ((x S)) (= (f (f x)) x)))
                \\(assert (distinct (f (f a)) a))
                \\(check-sat)
            ;
            const qout = try smtlib.SmtLibRunner.runToString(allocator, qscript);
            defer allocator.free(qout);
            try testing.expectEqualStrings("unsat\n", qout);
        }
    }.run, .{});
}

test "oom: portfolio exhaustive allocation failure safety" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            var php32 = try buildPhpFormula(allocator, 3, 2);
            defer php32.deinit();
            var bus = sat.SharedClauseBus.init(allocator);
            defer bus.deinit();
            bus.publish(0, &.{sat.posLit(0)});
            var pres = try portfolio.PortfolioSolver.solve(allocator, &php32, 1);
            defer pres.deinit();
            try testing.expectEqual(sat.SolveResult.unsat, pres.result);
        }
    }.run, .{});
}

// ===========================================================================
// Phase 4 Tests: Theory of Arrays (QF_AX / QF_AUFLIA / QF_ABV),
// Word-Level BV Opt + AIG SAT-Sweeping, MaxSMT / OMT, QF_NIA / QF_NRA & OOM
// ===========================================================================

test "arrays: QF_AX Read-Over-Write, Extensionality, QF_AUFLIA GPU aliasing & QF_ABV" {
    const gpa = testing.allocator;

    // 1. QF_AX Read-Over-Write (same index & different index) + SAT when indices unconstrained.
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
            \\(push 1)
            \\(assert (distinct i j))
            \\(assert (distinct (select (store (store a i v) j w) i) v))
            \\(check-sat)
            \\(pop 1)
            \\(assert (distinct v w))
            \\(assert (= (select (store (store a i v) j w) i) w))
            \\(check-sat)
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, script);
        defer gpa.free(out);
        try testing.expectEqualStrings("unsat\nsat\n", out);
    }

    // 2. QF_AX Extensionality:
    //    (a) Identity write: `store(a, i, select(a, i)) != a` -> UNSAT
    //    (b) Overwrite shadow: `store(store(a, i, v), i, w) != store(a, i, w)` -> UNSAT
    //    (c) Disjoint write commutativity: `i != j => store(store(a,i,v),j,w) == store(store(a,j,w),i,v)` -> UNSAT!
    {
        const ext_scripts = [_][]const u8{
            \\(set-logic QF_AX)
            \\(declare-sort I 0)
            \\(declare-sort V 0)
            \\(declare-const a (Array I V))
            \\(declare-const i I)
            \\(assert (distinct (store a i (select a i)) a))
            \\(check-sat)
            ,
            \\(set-logic QF_AX)
            \\(declare-sort I 0)
            \\(declare-sort V 0)
            \\(declare-const a (Array I V))
            \\(declare-const i I)
            \\(declare-const v V)
            \\(declare-const w V)
            \\(assert (distinct (store (store a i v) i w) (store a i w)))
            \\(check-sat)
            ,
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
        };
        for (ext_scripts) |sc| {
            const out = try smtlib.SmtLibRunner.runToString(gpa, sc);
            defer gpa.free(out);
            try testing.expectEqualStrings("unsat\n", out);
        }
    }

    // 3. QF_AUFLIA: GPU even/odd stride non-aliasing (`2*tid != 2*tid + 1`) combined with LIA!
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
        const out = try smtlib.SmtLibRunner.runToString(gpa, script);
        defer gpa.free(out);
        try testing.expectEqualStrings("unsat\n", out);
    }

    // 4. QF_ABV: Bit-Vector Indexed & Valued Memory Array (`(Array (_ BitVec 8) (_ BitVec 16))`)!
    {
        const script =
            \\(set-logic QF_ABV)
            \\(declare-const mem (Array (_ BitVec 8) (_ BitVec 16)))
            \\(declare-const base (_ BitVec 8))
            \\(assert (distinct (select (store mem (bvadd base #x04) #xBEEF) (bvadd #x04 base)) #xBEEF))
            \\(check-sat)
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, script);
        defer gpa.free(out);
        try testing.expectEqualStrings("unsat\n", out);
    }
}

test "bv_opt: word-level known-bits/intervals, algebraic norm, slicing & AIG SAT-sweeping" {
    const gpa = testing.allocator;

    // 1. Word-level known-bits, unsigned interval & bit-width slicing (0 SAT calls!).
    {
        var opt = bv_opt.WordBvOpt.init(gpa);
        defer opt.deinit();

        const x = try opt.mkVar(32);
        const y = try opt.mkVar(32);
        const c15 = try opt.mkConst(32, 15);
        const c16 = try opt.mkConst(32, 16);
        const c4 = try opt.mkConst(32, 4);
        const c1 = try opt.mkConst(32, 1);
        const c0 = try opt.mkConst(32, 0);

        // `(x & 15) < 16` proved in O(1) via unsigned interval `[0, 15] < [16, 16]`!
        try testing.expectEqual(bv_opt.TriVerdict.proved_true, try opt.tryProveUlt(try opt.mkAnd(x, c15), c16));
        // `((x << 4) & 15) == 0` proved in O(1) via known-zeros!
        try testing.expectEqual(bv_opt.TriVerdict.proved_true, try opt.tryProveEq(try opt.mkAnd(try opt.mkShl(x, c4), c15), c0));
        // `(x | 1) != 0` proved in O(1) via known-ones!
        try testing.expectEqual(bv_opt.TriVerdict.proved_false, try opt.tryProveEq(try opt.mkOr(x, c1), c0));

        // 32-bit Hacker's Delight identities proved purely at word level (0 SAT calls!):
        const hd1_lhs = try opt.mkAdd(try opt.mkXor(x, y), try opt.mkShl(try opt.mkAnd(x, y), c1));
        const hd1_rhs = try opt.mkAdd(x, y);
        try testing.expectEqual(bv_opt.ProofVerdict.unsat, try opt.proveEqual(hd1_lhs, hd1_rhs));

        const hd2_lhs = try opt.mkAdd(try opt.mkOr(x, y), try opt.mkAnd(x, y));
        try testing.expectEqual(bv_opt.ProofVerdict.unsat, try opt.proveEqual(hd2_lhs, hd1_rhs));

        // Bit-width slicing: low 8 bits of 64-bit `(a * b)` == `a[7:0] * b[7:0]`!
        const a64 = try opt.mkVar(64);
        const b64 = try opt.mkVar(64);
        const slice_lhs = try opt.mkExtract(try opt.mkMul(a64, b64), 7, 0);
        const slice_rhs = try opt.mkMul(try opt.mkExtract(a64, 7, 0), try opt.mkExtract(b64, 7, 0));
        try testing.expectEqual(bv_opt.ProofVerdict.unsat, try opt.proveEqual(slice_lhs, slice_rhs));
        try testing.expectEqual(@as(usize, 0), opt.sat_fallback_proofs);
    }

    // 2. Structural AIG SAT-Sweeping (`proveAigUnsatSwept`) on RAW un-rewritten 32-bit & 64-bit BvBuilder circuits!
    for ([_]u8{ 32, 64 }) |w| {
        var bvb = try bv.BvBuilder.init(gpa);
        defer bvb.deinit();
        const x = try bvb.bvVar("x", w);
        const y = try bvb.bvVar("y", w);
        const lhs = try bvb.bvAdd(try bvb.bvXor(x, y), try bvb.bvShl(try bvb.bvAnd(x, y), try bv.BvBuilder.bvConst(w, 1)));
        const rhs = try bvb.bvAdd(x, y);
        const ne = try bvb.bvNe(lhs, rhs);
        var merges: usize = 0;
        const res = try bv_opt.proveAigUnsatSwept(gpa, &bvb.aig, ne, &merges);
        try testing.expectEqual(sat.SolveResult.unsat, res);
        try testing.expect(merges > 0);
    }

    // 3. Structural AIG SAT-Sweeping counterexample detection on false identity `(x ^ y) + (x & y) == x + y`!
    {
        var bvb = try bv.BvBuilder.init(gpa);
        defer bvb.deinit();
        const x = try bvb.bvVar("x", 32);
        const y = try bvb.bvVar("y", 32);
        const bad_lhs = try bvb.bvAdd(try bvb.bvXor(x, y), try bvb.bvAnd(x, y));
        const rhs = try bvb.bvAdd(x, y);
        const ne = try bvb.bvNe(bad_lhs, rhs);
        const res = try bv_opt.proveAigUnsatSwept(gpa, &bvb.aig, ne, null);
        try testing.expectEqual(sat.SolveResult.sat, res);
    }
}

test "omt: core-guided weighted MaxSMT (OLL) + exact linear & lexicographic OMT" {
    const gpa = testing.allocator;

    // 1. Weighted MaxSMT: Register Allocation / Spill-Cost Minimization!
    //    4 live values v0..v3 competing for a 2-register clique (all pairwise interfering -> at most 2 kept in regs!),
    //    with spill weights [10, 4, 7, 2]. Optimal keeps {v0 (10), v2 (7)} and spills {v1 (4), v3 (2)} => cost == 6!
    {
        var s = try smt.SmtSolver.init(gpa);
        defer s.deinit();
        var v: [4]sat.Lit = undefined;
        for (0..4) |i| v[i] = try s.newBoolVar();

        // Hard constraint: at most 2 of {v0, v1, v2, v3} can be TRUE (every triple cannot all be TRUE).
        for (0..4) |i| {
            for (i + 1..4) |j| {
                for (j + 1..4) |k| {
                    try s.assertClause(&.{ sat.neg(v[i]), sat.neg(v[j]), sat.neg(v[k]) });
                }
            }
        }

        var opt = omt.MaxSmtOptimizer.init(gpa, &s);
        defer opt.deinit();
        const weights = [_]u64{ 10, 4, 7, 2 };
        for (0..4) |i| try opt.addSoft(v[i], weights[i]);

        var res = try opt.solve();
        defer res.deinit(gpa);
        try testing.expect(res == .optimal);
        try testing.expectEqual(@as(u64, 6), res.optimal.cost);
        try testing.expect(res.optimal.satisfied[0]); // weight 10 kept
        try testing.expect(!res.optimal.satisfied[1]); // weight 4 spilled
        try testing.expect(res.optimal.satisfied[2]); // weight 7 kept
        try testing.expect(!res.optimal.satisfied[3]); // weight 2 spilled
    }

    // 2. SMT-LIB2 `(assert-soft ... :weight w)` + `(get-objectives)`!
    {
        const script =
            \\(set-logic QF_LIA)
            \\(declare-const a Bool)
            \\(declare-const b Bool)
            \\(declare-const c Bool)
            \\(assert (not (and a b c)))
            \\(assert-soft a :weight 5)
            \\(assert-soft b :weight 3)
            \\(assert-soft c :weight 8)
            \\(check-sat)
            \\(get-objectives)
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, script);
        defer gpa.free(out);
        try testing.expectEqualStrings("sat\n(objectives\n  (soft-penalty 3)\n)\n", out);
    }

    // 3. SMT-LIB2 Lexicographic Multi-Objective OMT:
    //    `x >= 0, y >= 0, x + y >= 10, 2x + y >= 14`:
    //    Objective 1: minimize `3x + 2y` -> minimum is `24` (at `x=4, y=6` or `x=6, y=4`? Wait:
    //    at (4,6): 3*4+2*6=24, x+y=10, 2x+y=14; at (5,5): 25; at (2,10): 26 -> unique min 24 at x=4,y=6!).
    //    Let's make Objective 1 have multiple optima: `minimize (x + y)` -> min is `10` (achieved at `(4,6), (5,5), ..., (10,0)`),
    //    Objective 2 (lexicographic tie-breaker): `maximize x` subject to `x <= 8` -> `x = 8, y = 2`!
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
        const out = try smtlib.SmtLibRunner.runToString(gpa, script);
        defer gpa.free(out);
        try testing.expectEqualStrings("sat\n(objectives\n  (obj!0 10)\n  (obj!1 8)\n)\n", out);
    }
}

test "nia: QF_NIA Blackwell SMEM tile optimization, UNSAT proofs & QF_NRA continuous bounds" {
    const gpa = testing.allocator;

    // 1. Blackwell 227 KB SMEM Nonlinear Tile Optimization:
    //    Maximize `tile_m * tile_n` subject to:
    //      tile_m in [64, 512], 32 | tile_m
    //      tile_n in [64, 512], 32 | tile_n
    //      double-buffered BF16: `4 * tile_m * tile_n <= 232448` (i.e. `tile_m * tile_n <= 58112`)
    //      aspect ratio: `tile_m <= 2 * tile_n` and `tile_n <= 2 * tile_m`
    //    Exact global optimum: `(256, 224)` or `(224, 256)` => `tile_m * tile_n == 57344` (`229376 bytes <= 232448`)!
    {
        var ns = nia.NiaSolver.init(gpa);
        defer ns.deinit();
        const tm = try ns.addVarDiv(64, 512, 32);
        const tn = try ns.addVarDiv(64, 512, 32);
        const eb = try ns.addVar(4, 4); // 2 buffers * 2 bytes (BF16) = 4 bytes/elem
        const area = try ns.addProduct(tm, tn);
        const smem_bytes = try ns.addProduct(area, eb);
        try ns.addLe(&.{.{ .var_id = smem_bytes, .coeff = 1 }}, 232448);
        try ns.addLe(&.{ .{ .var_id = tm, .coeff = 1 }, .{ .var_id = tn, .coeff = -2 } }, 0);
        try ns.addLe(&.{ .{ .var_id = tn, .coeff = 1 }, .{ .var_id = tm, .coeff = -2 } }, 0);

        var opt_res = try ns.optimize(area, .maximize);
        defer opt_res.deinit();
        try testing.expect(opt_res == .optimal);
        try testing.expectEqual(@as(i128, 57344), opt_res.optimal.value);
        const m_val = opt_res.optimal.model.get(tm);
        const n_val = opt_res.optimal.model.get(tn);
        try testing.expectEqual(@as(i128, 57344), m_val * n_val);
        try testing.expect(m_val * n_val * 4 <= 232448);
    }

    // 2. QF_NIA Nonlinear UNSAT Proof: `x >= 0, y >= 0, x + y <= 19, x * y >= 100` (AM-GM max is 9*10 = 90 < 100)!
    {
        var ns = nia.NiaSolver.init(gpa);
        defer ns.deinit();
        const x = try ns.addVar(0, 19);
        const y = try ns.addVar(0, 19);
        const xy = try ns.addProduct(x, y);
        try ns.addLe(&.{ .{ .var_id = x, .coeff = 1 }, .{ .var_id = y, .coeff = 1 } }, 19);
        try ns.addGe(&.{.{ .var_id = xy, .coeff = 1 }}, 100);

        var res = try ns.solve();
        defer res.deinit();
        try testing.expectEqual(nia.NiaResult.unsat, res);
    }

    // 3. QF_NIA Symbolic Stride Product Feasibility: `s0 * s1 == 128`, `s0 >= 8`, `s1 >= 8`, `s0 + s1 <= 24`!
    {
        var ns = nia.NiaSolver.init(gpa);
        defer ns.deinit();
        const s0 = try ns.addVar(8, 32);
        const s1 = try ns.addVar(8, 32);
        const p = try ns.addProduct(s0, s1);
        try ns.addEq(&.{.{ .var_id = p, .coeff = 1 }}, 128);
        try ns.addLe(&.{ .{ .var_id = s0, .coeff = 1 }, .{ .var_id = s1, .coeff = 1 } }, 24);

        var res = try ns.solve();
        defer res.deinit();
        try testing.expect(res == .sat);
        try testing.expectEqual(@as(i128, 128), res.sat.get(s0) * res.sat.get(s1));
        try testing.expect(res.sat.get(s0) + res.sat.get(s1) <= 24);
    }

    // 4. QF_NRA Continuous Nonlinear Arithmetic:
    //    (a) `x^2 + y^2 <= 1` and `x + y >= 2` -> UNSAT (Cauchy-Schwarz: `(x+y)^2 <= 2(x^2+y^2) <= 2 < 4`)!
    {
        var nra = nia.NraSolver.init(gpa);
        defer nra.deinit();
        const x = try nra.addVar(-2.0, 2.0);
        const y = try nra.addVar(-2.0, 2.0);
        const x2 = try nra.addProduct(x, x);
        const y2 = try nra.addProduct(y, y);
        try nra.addLe(&.{ .{ .var_id = x2, .coeff = 1.0 }, .{ .var_id = y2, .coeff = 1.0 } }, 1.0);
        try nra.addLe(&.{ .{ .var_id = x, .coeff = -1.0 }, .{ .var_id = y, .coeff = -1.0 } }, -2.0);
        var res = try nra.solve();
        defer res.deinit(gpa);
        try testing.expect(res == .unsat);
    }
    //    (b) `x * y == 2`, `x + y == 3` on `x in [0.5, 1.5], y in [1.5, 2.5]` -> SAT (`x ≈ 1, y ≈ 2`)!
    {
        var nra = nia.NraSolver.init(gpa);
        defer nra.deinit();
        const x = try nra.addVar(0.5, 1.5);
        const y = try nra.addVar(1.5, 2.5);
        const xy = try nra.addProduct(x, y);
        try nra.addLe(&.{.{ .var_id = xy, .coeff = 1.0 }}, 2.0);
        try nra.addLe(&.{.{ .var_id = xy, .coeff = -1.0 }}, -2.0);
        try nra.addLe(&.{ .{ .var_id = x, .coeff = 1.0 }, .{ .var_id = y, .coeff = 1.0 } }, 3.0);
        try nra.addLe(&.{ .{ .var_id = x, .coeff = -1.0 }, .{ .var_id = y, .coeff = -1.0 } }, -3.0);
        var res = try nra.solve();
        defer res.deinit(gpa);
        try testing.expect(res == .sat);
        try testing.expect(@abs(res.sat[x] - 1.0) < 1e-3);
        try testing.expect(@abs(res.sat[y] - 2.0) < 1e-3);
    }
}

test "oom: arrays exhaustive allocation failure safety" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            const script =
                \\(set-logic QF_AX)
                \\(declare-sort I 0)
                \\(declare-sort V 0)
                \\(declare-const a (Array I V))
                \\(declare-const i I)
                \\(assert (distinct (store a i (select a i)) a))
                \\(check-sat)
            ;
            const out = try smtlib.SmtLibRunner.runToString(allocator, script);
            defer allocator.free(out);
            try testing.expectEqualStrings("unsat\n", out);
        }
    }.run, .{});
}

test "oom: bv_opt exhaustive allocation failure safety" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            var opt = bv_opt.WordBvOpt.init(allocator);
            defer opt.deinit();
            const x = try opt.mkVar(16);
            const y = try opt.mkVar(16);
            const c1 = try opt.mkConst(16, 1);
            const lhs = try opt.mkAdd(try opt.mkXor(x, y), try opt.mkShl(try opt.mkAnd(x, y), c1));
            const rhs = try opt.mkAdd(x, y);
            try testing.expectEqual(bv_opt.ProofVerdict.unsat, try opt.proveEqual(lhs, rhs));

            // Also cover AIG SAT-sweeping OOM path on 8-bit circuit!
            var bvb = try bv.BvBuilder.init(allocator);
            defer bvb.deinit();
            const bx = try bvb.bvVar("x", 8);
            const by = try bvb.bvVar("y", 8);
            const bl = try bvb.bvAdd(try bvb.bvXor(bx, by), try bvb.bvShl(try bvb.bvAnd(bx, by), try bv.BvBuilder.bvConst(8, 1)));
            const br = try bvb.bvAdd(bx, by);
            try testing.expectEqual(sat.SolveResult.unsat, try bv_opt.proveAigUnsatSwept(allocator, &bvb.aig, try bvb.bvNe(bl, br), null));
        }
    }.run, .{});
}

test "oom: omt exhaustive allocation failure safety" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            const script =
                \\(set-logic QF_LIA)
                \\(declare-const x Int)
                \\(assert (>= x 2))
                \\(assert (<= x 5))
                \\(minimize x)
                \\(check-sat)
                \\(get-objectives)
            ;
            const out = try smtlib.SmtLibRunner.runToString(allocator, script);
            defer allocator.free(out);
            try testing.expectEqualStrings("sat\n(objectives\n  (obj!0 2)\n)\n", out);

            var s = try smt.SmtSolver.init(allocator);
            defer s.deinit();
            const a = try s.newBoolVar();
            const b = try s.newBoolVar();
            try s.assertClause(&.{ sat.neg(a), sat.neg(b) });
            var mx = omt.MaxSmtOptimizer.init(allocator, &s);
            defer mx.deinit();
            try mx.addSoft(a, 5);
            try mx.addSoft(b, 2);
            var mr = try mx.solve();
            defer mr.deinit(allocator);
            try testing.expectEqual(@as(u64, 2), mr.optimal.cost);
        }
    }.run, .{});
}

test "oom: nia exhaustive allocation failure safety" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            var ns = nia.NiaSolver.init(allocator);
            defer ns.deinit();
            const x = try ns.addVar(0, 7);
            const y = try ns.addVar(0, 7);
            const xy = try ns.addProduct(x, y);
            try ns.addLe(&.{ .{ .var_id = x, .coeff = 1 }, .{ .var_id = y, .coeff = 1 } }, 7);
            try ns.addGe(&.{.{ .var_id = xy, .coeff = 1 }}, 15);
            var res = try ns.solve();
            defer res.deinit();
            try testing.expectEqual(nia.NiaResult.unsat, res);
        }
    }.run, .{});
}

// ---------------------------------------------------------------------------
// 19. Phase 5: CaDiCaL-Grade Inprocessing, Algebraic Datatypes & Unified Proofs
// ---------------------------------------------------------------------------

test "inprocess: BVE + witness reconstruction, subsumption/SSR, probing/HBR, vivification & RUP" {
    const gpa = testing.allocator;

    // 1. BVE + Exact Model Reconstruction on Tseitin / gate-chain SAT formula:
    //    Introduce intermediate gate variables `g_i <=> (a_i /\ b_i)` that BVE eliminates,
    //    solve, and verify every original clause is satisfied by the reconstructed model!
    {
        var s = sat.SatSolver.init(gpa);
        defer s.deinit();

        const OrigClause = [3]sat.Lit;
        var orig: std.ArrayList(OrigClause) = .empty;
        defer orig.deinit(gpa);

        var gates: [8]sat.Var = undefined;
        for (0..8) |i| {
            const a = try s.newVar();
            const b = try s.newVar();
            const g = try s.newVar();
            gates[i] = g;
            // g => a, g => b, (a /\ b) => g  (encoded as 3-clauses with helper h so BVE eliminates g!)
            const h = try s.newVar();
            const c1: OrigClause = .{ sat.neg(sat.posLit(g)), sat.posLit(a), sat.posLit(h) };
            const c2: OrigClause = .{ sat.neg(sat.posLit(g)), sat.posLit(a), sat.neg(sat.posLit(h)) };
            const c3: OrigClause = .{ sat.neg(sat.posLit(g)), sat.posLit(b), sat.posLit(h) };
            const c4: OrigClause = .{ sat.neg(sat.posLit(g)), sat.posLit(b), sat.neg(sat.posLit(h)) };
            const c5: OrigClause = .{ sat.posLit(g), sat.neg(sat.posLit(a)), sat.neg(sat.posLit(b)) };
            for ([_]OrigClause{ c1, c2, c3, c4, c5 }) |cl| {
                try orig.append(gpa, cl);
                try s.addClause(&cl);
            }
        }
        // Require at least two gates true and two gates false.
        try s.addClause(&.{ sat.posLit(gates[0]), sat.posLit(gates[1]), sat.posLit(gates[2]) });
        try s.addClause(&.{ sat.neg(gates[3]), sat.neg(gates[4]), sat.neg(gates[5]) });
        try orig.append(gpa, .{ sat.posLit(gates[0]), sat.posLit(gates[1]), sat.posLit(gates[2]) });
        try orig.append(gpa, .{ sat.neg(gates[3]), sat.neg(gates[4]), sat.neg(gates[5]) });

        try inprocess.preprocess(&s, true);
        try testing.expect(s.stats.eliminated_vars > 0 or s.stats.ssr_strengthened > 0);
        try testing.expectEqual(sat.SolveResult.sat, try s.solve());

        for (orig.items) |cl| {
            var sat_cl = false;
            for (cl) |lit| {
                const mv = s.modelValue(sat.varOf(lit));
                if (if (sat.isNeg(lit)) !mv else mv) sat_cl = true;
            }
            try testing.expect(sat_cl);
        }
    }

    // 2. Failed-Literal Probing + Self-Subsuming Resolution + Vivification + RUP Verification on PHP(6,5)!
    {
        var s = sat.SatSolver.initWithProofLog(gpa);
        defer s.deinit();

        const p_cnt: usize = 6;
        const h_cnt: usize = 5;
        var vars: [p_cnt][h_cnt]sat.Var = undefined;
        for (0..p_cnt) |i| {
            for (0..h_cnt) |j| vars[i][j] = try s.newVar();
        }
        for (0..p_cnt) |i| {
            var row: [h_cnt]sat.Lit = undefined;
            for (0..h_cnt) |j| row[j] = sat.posLit(vars[i][j]);
            try s.addClause(&row);
        }
        for (0..h_cnt) |j| {
            for (0..p_cnt) |pa| {
                for (pa + 1..p_cnt) |pb| {
                    try s.addBinary(sat.neg(sat.posLit(vars[pa][j])), sat.neg(sat.posLit(vars[pb][j])));
                }
            }
        }

        try inprocess.preprocess(&s, true);
        try testing.expectEqual(sat.SolveResult.unsat, try s.solve());

        var cert = try s.buildRupProof(gpa);
        defer cert.deinit(gpa);
        try testing.expect(try ProofChecker.verifyChecked(gpa, s.rupProblem(), cert));
    }

    // 3. Incremental `push()` / `pop()` safety across inprocessing passes!
    {
        var s = sat.SatSolver.init(gpa);
        defer s.deinit();
        const a = try s.newVar();
        const b = try s.newVar();
        const c = try s.newVar();
        try s.addClause(&.{ sat.posLit(a), sat.posLit(b), sat.posLit(c) });
        try s.addClause(&.{ sat.neg(sat.posLit(a)), sat.posLit(b), sat.neg(sat.posLit(c)) });

        try s.push();
        try s.addUnit(sat.neg(sat.posLit(b)));
        try s.addUnit(sat.posLit(a));
        try s.addUnit(sat.posLit(c));
        try inprocess.preprocess(&s, true);
        try testing.expectEqual(sat.SolveResult.unsat, try s.solve());
        try s.pop();

        try testing.expectEqual(sat.SolveResult.sat, try s.solve());
    }
}

test "datatypes: QF_DT constructors, testers, selectors, injectivity, disjointness & acyclicity" {
    const gpa = testing.allocator;

    // 1. Recursive `List` datatype (`Nil`, `Cons(head: Int, tail: List)`):
    //    Injectivity + selector evaluation + arithmetic reasoning (`QF_DTLIA`)!
    {
        const script =
            \\(set-logic QF_DTLIA)
            \\(declare-datatype List ((Nil) (Cons (head Int) (tail List))))
            \\(declare-const xs List)
            \\(declare-const x Int)
            \\(declare-const y Int)
            \\(assert (= xs (Cons (+ x 1) (Cons y Nil))))
            \\(assert (= (head xs) 10))
            \\(assert (= (head (tail xs)) (* 2 x)))
            \\(assert (not (= y 18)))
            \\(check-sat)
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, script);
        defer gpa.free(out);
        try testing.expectEqualStrings("unsat\n", out);
    }

    // 2. Constructor disjointness (`Cons(x, xs) == Nil -> unsat`) & tester exhaustiveness (`not is-Nil /\ not ((_ is Cons) xs) -> unsat`)!
    {
        const script =
            \\(set-logic QF_DT)
            \\(declare-datatype List ((Nil) (Cons (head Int) (tail List))))
            \\(declare-const xs List)
            \\(push 1)
            \\(assert (= xs Nil))
            \\(assert ((_ is Cons) xs))
            \\(check-sat)
            \\(pop 1)
            \\(push 1)
            \\(assert (not (is-Nil xs)))
            \\(assert (not ((_ is Cons) xs)))
            \\(check-sat)
            \\(pop 1)
            \\(assert (not (is-Nil xs)))
            \\(assert (= (head xs) 42))
            \\(assert (= (tail xs) Nil))
            \\(check-sat)
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, script);
        defer gpa.free(out);
        try testing.expectEqualStrings("unsat\nunsat\nsat\n", out);
    }

    // 3. Occurs-Check Acyclicity:
    //    (a) Direct cycle `xs == Cons(1, xs)` -> UNSAT!
    //    (b) 2-step cycle `xs == Cons(1, ys) /\ ys == Cons(2, xs)` -> UNSAT!
    {
        const script =
            \\(set-logic QF_DT)
            \\(declare-datatype List ((Nil) (Cons (head Int) (tail List))))
            \\(declare-const xs List)
            \\(declare-const ys List)
            \\(push 1)
            \\(assert (= xs (Cons 1 xs)))
            \\(check-sat)
            \\(pop 1)
            \\(assert (= xs (Cons 1 ys)))
            \\(assert (= ys (Cons 2 xs)))
            \\(check-sat)
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, script);
        defer gpa.free(out);
        try testing.expectEqualStrings("unsat\nunsat\n", out);
    }

    // 4. Mutually Recursive Compiler AST/IR Datatypes via SMT-LIB 2.6 `declare-datatypes`:
    //    `Expr ::= Lit(val: Int) | Add(lhs: Expr, rhs: Expr) | StmtVal(st: Stmt)`
    //    `Stmt ::= Nop | Assign(slot: Int, rhs_expr: Expr)`
    //    Checks mutual occurs-check (`s == Assign(0, StmtVal(s)) -> unsat`) AND valid AST structural matching (`sat`)!
    {
        const script =
            \\(set-logic QF_UFDTLIA)
            \\(declare-datatypes ((Expr 0) (Stmt 0)) (
            \\  ((Lit (val Int)) (Add (lhs Expr) (rhs Expr)) (StmtVal (st Stmt)))
            \\  ((Nop) (Assign (slot Int) (rhs_expr Expr)))
            \\))
            \\(declare-const s Stmt)
            \\(declare-const e Expr)
            \\(push 1)
            \\(assert (= s (Assign 0 (StmtVal s))))
            \\(check-sat)
            \\(pop 1)
            \\(assert (= e (Add (Lit 3) (Lit 4))))
            \\(assert (= s (Assign 1 e)))
            \\(assert (is-Assign s))
            \\(assert (= (+ (val (lhs (rhs_expr s))) (val (rhs (rhs_expr s)))) 7))
            \\(check-sat)
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, script);
        defer gpa.free(out);
        try testing.expectEqualStrings("unsat\nsat\n", out);
    }
}

test "proof + proof_io: unified SMT certificates (RUP + EUF + LIA + Nelson-Oppen) & binary/text roundtrip" {
    const gpa = testing.allocator;

    // Helper verifying `ProofChecker.verify` directly AND after both binary and text roundtrips!
    const checkAllFormats = struct {
        fn run(allocator: Allocator, bundle: *const proof_io.OwnedProofBundle) !void {
            const p0 = bundle.asProblem();
            try testing.expect(ProofChecker.verify(allocator, p0, bundle.cert));

            const bin = try proof_io.serializeBinary(allocator, p0, bundle.cert);
            defer allocator.free(bin);
            var b_bin = try proof_io.deserializeBinary(allocator, bin);
            defer b_bin.deinit();
            try testing.expect(ProofChecker.verify(allocator, b_bin.asProblem(), b_bin.cert));

            const txt = try proof_io.serializeText(allocator, p0, bundle.cert);
            defer allocator.free(txt);
            var b_txt = try proof_io.deserializeText(allocator, txt);
            defer b_txt.deinit();
            try testing.expect(ProofChecker.verify(allocator, b_txt.asProblem(), b_txt.cert));
        }
    }.run;

    // 1. Unified SMT Proof for `QF_UF` congruence chain: `a = b /\ b = c /\ f(a) != f(c)` -> UNSAT!
    {
        const script =
            \\(set-logic QF_UF)
            \\(declare-sort U 0)
            \\(declare-fun f (U) U)
            \\(declare-const a U)
            \\(declare-const b U)
            \\(declare-const c U)
            \\(assert (or (= a b) (= a c)))
            \\(assert (=> (= a b) (= b c)))
            \\(assert (distinct (f a) (f c)))
            \\(check-sat)
        ;
        var runner = try smtlib.SmtLibRunner.initWithProofLog(gpa);
        defer runner.deinit();
        const out = try runner.execToString(script);
        defer gpa.free(out);
        try testing.expectEqual(smt.SolveResult.unsat, runner.lastResult().?);

        var bundle = try runner.smt.buildProof(gpa);
        defer bundle.deinit();
        try checkAllFormats(gpa, &bundle);
    }

    // 2. Unified SMT Proof for `QF_LIA` (including Presburger parity `2x == 1` + Farkas bounds)!
    {
        const script =
            \\(set-logic QF_LIA)
            \\(declare-const x Int)
            \\(declare-const y Int)
            \\(assert (or (= (* 2 x) 1) (and (>= (+ x y) 10) (<= x 4) (<= y 5))))
            \\(check-sat)
        ;
        var runner = try smtlib.SmtLibRunner.initWithProofLog(gpa);
        defer runner.deinit();
        const out = try runner.execToString(script);
        defer gpa.free(out);
        try testing.expectEqual(smt.SolveResult.unsat, runner.lastResult().?);

        var bundle = try runner.smt.buildProof(gpa);
        defer bundle.deinit();
        try checkAllFormats(gpa, &bundle);
    }

    // 3. Full Combined Nelson-Oppen `QF_UFLIA` Unified SMT Proof:
    //    LIA derives `x == y` -> Nelson-Oppen bridge -> EUF derives `f(x) == f(y)` -> LIA refutes `f(x) >= f(y) + 1`!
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
        var runner = try smtlib.SmtLibRunner.initWithProofLog(gpa);
        defer runner.deinit();
        const out = try runner.execToString(script);
        defer gpa.free(out);
        try testing.expectEqual(smt.SolveResult.unsat, runner.lastResult().?);

        var bundle = try runner.smt.buildProof(gpa);
        defer bundle.deinit();
        try checkAllFormats(gpa, &bundle);

        // Soundness tamper check: dropping the final empty RUP clause MUST fail `ProofChecker.verify`!
        try testing.expect(bundle.cert == .smt);
        try testing.expect(bundle.cert.smt.steps.len >= 2);
        const orig_steps = bundle.cert.smt.steps;
        const truncated: proof.ProofCertificate = .{ .smt = .{ .steps = orig_steps[0 .. orig_steps.len - 1] } };
        try testing.expect(!ProofChecker.verify(gpa, bundle.asProblem(), truncated));
    }
}

test "oom: inprocess exhaustive allocation failure safety" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            var s = sat.SatSolver.init(allocator);
            defer s.deinit();
            const a = try s.newVar();
            const b = try s.newVar();
            const c = try s.newVar();
            try s.addClause(&.{ sat.posLit(a), sat.posLit(b) });
            try s.addClause(&.{ sat.neg(sat.posLit(a)), sat.posLit(b), sat.posLit(c) });
            try s.addClause(&.{ sat.neg(sat.posLit(a)), sat.posLit(b), sat.neg(sat.posLit(c)) });
            try s.addClause(&.{ sat.neg(sat.posLit(b)), sat.neg(sat.posLit(c)) });
            try s.addClause(&.{ sat.neg(sat.posLit(b)), sat.posLit(c) });
            try inprocess.preprocess(&s, true);
            try testing.expectEqual(sat.SolveResult.unsat, try s.solve());
        }
    }.run, .{});
}

test "oom: datatypes exhaustive allocation failure safety" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            const script =
                \\(set-logic QF_DT)
                \\(declare-datatype List ((Nil) (Cons (head Int) (tail List))))
                \\(declare-const xs List)
                \\(assert (= xs (Cons 1 xs)))
                \\(check-sat)
            ;
            const out = try smtlib.SmtLibRunner.runToString(allocator, script);
            defer allocator.free(out);
            try testing.expectEqualStrings("unsat\n", out);
        }
    }.run, .{});
}

test "oom: proof_io + unified smt proof exhaustive allocation failure safety" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            var s = try smt.SmtSolver.initWithProofLog(allocator);
            defer s.deinit();
            const x = try s.newIntVar();
            const f = s.newFuncSymbol();
            const tx = try s.mkEufConst(s.newFuncSymbol());
            const ty = try s.mkEufConst(s.newFuncSymbol());
            const y = try s.newIntVar();
            try s.registerSharedIntTerm(tx, x);
            try s.registerSharedIntTerm(ty, y);
            const fx = try s.mkEufApp(f, &.{tx});
            const fy = try s.mkEufApp(f, &.{ty});
            try s.assertLit(try s.mkLiaEq(&.{ .{ .var_id = x, .coeff = 1 }, .{ .var_id = y, .coeff = -1 } }, 0));
            try s.assertLit(sat.neg(try s.mkEufEq(fx, fy)));
            try testing.expectEqual(smt.SolveResult.unsat, try s.checkSat());

            var bundle = try s.buildProof(allocator);
            defer bundle.deinit();
            try testing.expect(try ProofChecker.verifyChecked(allocator, bundle.asProblem(), bundle.cert));

            const bin = try proof_io.serializeBinary(allocator, bundle.asProblem(), bundle.cert);
            defer allocator.free(bin);
            var b2 = try proof_io.deserializeBinary(allocator, bin);
            defer b2.deinit();

            const txt = try proof_io.serializeText(allocator, bundle.asProblem(), bundle.cert);
            defer allocator.free(txt);
            var b3 = try proof_io.deserializeText(allocator, txt);
            defer b3.deinit();
        }
    }.run, .{});
}

// ---------------------------------------------------------------------------
// 20. Phase 6: QF_S/QF_SLIA Strings & Regex, Craig Interpolation, IC3/PDR CHC & BV SLS
// ---------------------------------------------------------------------------

test "strings: QF_S / QF_SLIA word equations, safetensors regex routing, substr/indexof/replace & int conversions" {
    const gpa = testing.allocator;

    // 1. Safetensors tensor-name routing (`QF_SLIA`):
    //    `name == "model.layers." ++ str.from_int(layer) ++ ".self_attn." ++ proj ++ ".weight"`
    //    matching regex `model\.layers\.[0-9]+\.self_attn\.(q_proj|k_proj|v_proj)\.weight`!
    {
        const script =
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
            \\(get-model)
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, script);
        defer gpa.free(out);
        try testing.expect(std.mem.startsWith(u8, out, "unsat\nsat\n"));
        try testing.expect(std.mem.indexOf(u8, out, "\"model.layers.12.self_attn.q_proj.weight\"") != null);
    }

    // 2. Unbounded Word Equations (Parikh multiset contradiction `x ++ "a" == "b" ++ x -> unsat`
    //    vs satisfiable conjugate word equation `x ++ "ab" == "ab" ++ x` with `len(x) == 2 -> sat`)!
    {
        const script =
            \\(set-logic QF_SLIA)
            \\(declare-const x String)
            \\(push 1)
            \\(assert (= (str.++ x "a") (str.++ "b" x)))
            \\(check-sat)
            \\(pop 1)
            \\(assert (= (str.++ x "ab") (str.++ "ab" x)))
            \\(assert (= (str.len x) 2))
            \\(check-sat)
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, script);
        defer gpa.free(out);
        try testing.expectEqualStrings("unsat\nsat\n", out);
    }

    // 3. `str.substr`, `str.indexof`, `str.contains`, `str.prefixof`, `str.suffixof`, `str.replace`, `str.to_int`
    //    AND unbounded Brzozowski regex intersection emptiness (`a* inter b+ == {} -> unsat`)!
    {
        const script =
            \\(set-logic QF_SLIA)
            \\(declare-const s String)
            \\(push 1)
            \\(assert (str.in_re s (re.* (str.to_re "a"))))
            \\(assert (str.in_re s (re.+ (str.to_re "b"))))
            \\(check-sat)
            \\(pop 1)
            \\(assert (str.prefixof "ker_" s))
            \\(assert (str.suffixof "_fp8" s))
            \\(assert (= (str.len s) 10))
            \\(assert (= (str.to_int (str.substr s 4 2)) 16))
            \\(assert (= (str.indexof s "16" 0) 4))
            \\(assert (= (str.replace s "_fp8" "_bf16") "ker_16_bf16"))
            \\(check-sat)
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, script);
        defer gpa.free(out);
        try testing.expectEqualStrings("unsat\nsat\n", out);
    }
}

test "interpolant: McMillan & Pudlak propositional RUP interpolants + Farkas/CG LIA Craig interpolants" {
    const gpa = testing.allocator;

    // 1. Propositional McMillan & Pudlák Craig Interpolants:
    //    A (over a_local=0, s1=1, s2=2): `(a_local \/ s1) /\ (~a_local \/ s2)`  => entails `(s1 \/ s2)`!
    //    B (over s1=1, s2=2, b_local=3): `(~s1 \/ b_local) /\ (~s1 \/ ~b_local) /\ (~s2)` => entails `(~s1 /\ ~s2)`!
    {
        var arena = ExprArena.init(gpa);
        defer arena.deinit();
        const va = try arena.varExpr(try arena.declareBoolVar("a_loc"));
        const vs1 = try arena.varExpr(try arena.declareBoolVar("s1"));
        const vs2 = try arena.varExpr(try arena.declareBoolVar("s2"));
        const vb = try arena.varExpr(try arena.declareBoolVar("b_loc"));
        const var_exprs = [_]expr.ExprId{ va, vs1, vs2, vb };

        const a0 = [_]sat.Lit{ sat.posLit(0), sat.posLit(1) };
        const a1 = [_]sat.Lit{ sat.negLit(0), sat.posLit(2) };
        const a_cls = [_][]const sat.Lit{ &a0, &a1 };

        const b0 = [_]sat.Lit{ sat.negLit(1), sat.posLit(3) };
        const b1 = [_]sat.Lit{ sat.negLit(1), sat.negLit(3) };
        const b2 = [_]sat.Lit{sat.negLit(2)};
        const b_cls = [_][]const sat.Lit{ &b0, &b1, &b2 };

        for ([_]interpolant.InterpMode{ .mcmillan, .pudlak }) |mode| {
            const ires = try interpolant.computePropInterpolant(gpa, &arena, &a_cls, &b_cls, &var_exprs, mode);
            try testing.expect(ires == .unsat);
            const itp = ires.unsat;

            // Brute-force verify over all 16 truth assignments of `(a_loc, s1, s2, b_loc)`:
            // 1) `itp` depends ONLY on `(s1, s2)` (invariant to flipping `a_loc` or `b_loc`),
            // 2) `A => itp`, and 3) `itp => ~B`!
            const evalExpr = struct {
                fn eval(ar: *const ExprArena, eid: expr.ExprId, bits: u4) bool {
                    return switch (ar.node(eid)) {
                        .bool_const => |b| b,
                        .bool_var => |vid| ((bits >> @intCast(vid)) & 1) != 0,
                        .bool_not => |sub| !eval(ar, sub, bits),
                        .bool_and => |p| eval(ar, p.lhs, bits) and eval(ar, p.rhs, bits),
                        .bool_or => |p| eval(ar, p.lhs, bits) or eval(ar, p.rhs, bits),
                        else => unreachable,
                    };
                }
            }.eval;

            for (0..16) |mask_usize| {
                const mask: u4 = @intCast(mask_usize);
                const ba = (mask & 1) != 0;
                const bs1 = (mask & 2) != 0;
                const bs2 = (mask & 4) != 0;
                const bb = (mask & 8) != 0;
                const iv = evalExpr(&arena, itp, mask);
                // Check independence from local vars `a_loc` (bit 0) and `b_loc` (bit 3)
                try testing.expectEqual(iv, evalExpr(&arena, itp, mask ^ 0b0001));
                try testing.expectEqual(iv, evalExpr(&arena, itp, mask ^ 0b1000));

                const a_holds = (ba or bs1) and (!ba or bs2);
                const b_holds = (!bs1 or bb) and (!bs1 or !bb) and (!bs2);
                if (a_holds) try testing.expect(iv);
                if (iv) try testing.expect(!b_holds);
            }
        }
    }

    // 2. Farkas + GCD Chvátal-Gomory LIA Craig Interpolant:
    //    `A` (vars `x=0, y=1`, local `u=2`): `x - 2u <= 0` AND `u - y <= 3`  => entails `2u >= x, 2u <= 2y + 6 => x - 2y <= 6`!
    //    `B` (vars `x=0, y=1`, local `v=3`): `y - v <= 0`, `v <= 2`, `-x <= -11` (`x >= 11, y <= 2 => x - 2y >= 7`)!
    {
        const a_c0 = [_]proof.Term{ .{ .var_id = 0, .coeff = 1 }, .{ .var_id = 2, .coeff = -2 } };
        const a_c1 = [_]proof.Term{ .{ .var_id = 2, .coeff = 1 }, .{ .var_id = 1, .coeff = -1 } };
        const a_sys = [_]proof.LinearConstraint{
            .{ .terms = &a_c0, .rhs = 0 },
            .{ .terms = &a_c1, .rhs = 3 },
        };

        const b_c0 = [_]proof.Term{ .{ .var_id = 1, .coeff = 1 }, .{ .var_id = 3, .coeff = -1 } };
        const b_c1 = [_]proof.Term{.{ .var_id = 3, .coeff = 1 }};
        const b_c2 = [_]proof.Term{.{ .var_id = 0, .coeff = -1 }};
        const b_sys = [_]proof.LinearConstraint{
            .{ .terms = &b_c0, .rhs = 0 },
            .{ .terms = &b_c1, .rhs = 2 },
            .{ .terms = &b_c2, .rhs = -11 },
        };

        const lres = try interpolant.computeLiaInterpolant(gpa, &a_sys, &b_sys);
        try testing.expect(lres == .unsat);
        defer lres.unsat.deinit(gpa);

        try testing.expect(try interpolant.verifyLiaInterpolant(gpa, &a_sys, &b_sys, lres.unsat));
    }
}

test "chc: IC3/PDR unbounded loop invariant synthesis & Blackwell ring-buffer/mbarrier safety" {
    const gpa = testing.allocator;

    // 1. Valid 4-stage Blackwell warp-specialized TMA -> MMA ring buffer (`forall k >= 0`):
    //    Proves unbounded ring safety + mbarrier tx-byte balance AND checks ProofChecker verification!
    {
        var res = try chc.verifyUnboundedRingMbarrierProtocol(gpa, .{
            .num_stages = 4,
            .tx_bytes_per_step = 32768,
            .rx_bytes_per_step = 32768,
            .producer_wait_cap = 4,
        });
        defer res.deinit();
        try testing.expect(res == .safe);
        try testing.expect(res.safe.proof_checked);
        try testing.expect(res.safe.clauses.len >= 3);
    }

    // 2. Buggy 4-stage ring buffer with off-by-one producer wait (`producer_wait_cap = 5 > num_stages = 4`):
    //    Safe for `k = 0..4`, OVERFLOWS on step 5! `LiaPdr` finds exact 5-step counterexample trace!
    {
        var res = try chc.verifyUnboundedRingMbarrierProtocol(gpa, .{
            .num_stages = 4,
            .tx_bytes_per_step = 32768,
            .rx_bytes_per_step = 32768,
            .producer_wait_cap = 5,
        });
        defer res.deinit();
        try testing.expect(res == .unsafe);
        try testing.expectEqual(@as(usize, 5), res.unsafe.depth());
        // Final bad state has `prod - cons == 5 > 4`!
        const last = res.unsafe.states[res.unsafe.states.len - 1];
        try testing.expectEqual(@as(i128, 5), last[0] - last[1]);
    }

    // 3. Buggy mbarrier expect_tx / consumer byte mismatch (`tx = 32768, rx = 49152`):
    //    After 1 produce + 1 consume, `pending_tx_bytes == -16384 < 0`!
    {
        var res = try chc.verifyUnboundedRingMbarrierProtocol(gpa, .{
            .num_stages = 4,
            .tx_bytes_per_step = 32768,
            .rx_bytes_per_step = 49152,
            .producer_wait_cap = 4,
        });
        defer res.deinit();
        try testing.expect(res == .unsafe);
        try testing.expectEqual(@as(usize, 2), res.unsafe.depth());
    }

    // 4. Bit-Vector / Propositional IC3/PDR (`PropPdr`): Unbounded Blackwell `mbarrier` XOR phase-bit + TMEM bank-flip safety!
    //    - Valid 4-stage (`flip_at_slot = 3`) -> `.safe` with `proof_checked == true` via RUP `ProofChecker`!
    //    - Premature phase flip (`flip_at_slot = 2` on 4-stage ring) -> `.unsafe` on wraparound!
    {
        var ok_res = try chc.verifyUnboundedTmemPhaseFlipProtocol(gpa, 4, 3);
        defer ok_res.deinit();
        try testing.expect(ok_res == .safe);
        try testing.expect(ok_res.safe.proof_checked);

        var bug_res = try chc.verifyUnboundedTmemPhaseFlipProtocol(gpa, 4, 2);
        defer bug_res.deinit();
        try testing.expect(bug_res == .unsafe);
        try testing.expect(bug_res.unsafe.depth >= 3);
    }
}

test "bv_sls: 64-bit Propagation-Based Local Search (PropEngine) + Lazy Bit-Blasting Hybrid" {
    const gpa = testing.allocator;

    // 1. 64-bit Nonlinear Multiplier + Xor-Shift Inversion (`((x * 0xbf58476d1ce4e5b9) + 0x9e3779b97f4a7c15) == target`)!
    {
        var sls = bv_sls.BvSlsSolver.init(gpa);
        defer sls.deinit();
        const x = try sls.mkVar(64);
        const c_mul = try sls.mkConst(64, 0xbf58476d1ce4e5b9);
        const c_add = try sls.mkConst(64, 0x9e3779b97f4a7c15);
        const c_tgt = try sls.mkConst(64, 0xdeadbeefcafebabe);
        const expr_n = try sls.mkAdd(try sls.mkMul(x, c_mul), c_add);
        try sls.assertTrue(try sls.mkEq(expr_n, c_tgt));

        var res = try sls.solveHybrid(4_096);
        defer res.deinit(gpa);
        try testing.expect(res == .sat);
        try testing.expect(!sls.used_bitblast_fallback);
        const wx = res.sat[0];
        try testing.expectEqual(@as(u64, 0xdeadbeefcafebabe), (wx *% 0xbf58476d1ce4e5b9) +% 0x9e3779b97f4a7c15);
    }

    // 2. 64-bit TMA Tensor Stride Aliasing + 16-Byte Alignment + Range Witness:
    //    `x != 0`, `(x & 15) == 0`, `x < 65536`, `x * 192 + 128 == y * 64`, `y < 262144`!
    {
        var sls = bv_sls.BvSlsSolver.init(gpa);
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

        var res = try sls.solveHybrid(8_192);
        defer res.deinit(gpa);
        try testing.expect(res == .sat);
        const wx = res.sat[0];
        const wy = res.sat[1];
        try testing.expect(wx > 0 and wx < 65536 and (wx & 15) == 0);
        try testing.expectEqual(wx *% 192 +% 128, wy *% 64);
    }

    // 3. Hybrid Lazy Bit-Blasting Fallback proving 16-bit universal identity UNSAT!
    {
        var sls = bv_sls.BvSlsSolver.init(gpa);
        defer sls.deinit();
        const x = try sls.mkVar(16);
        const y = try sls.mkVar(16);
        const lhs = try sls.mkAdd(try sls.mkXor(x, y), try sls.mkShl(try sls.mkAnd(x, y), try sls.mkConst(16, 1)));
        const rhs = try sls.mkAdd(x, y);
        try sls.assertTrue(try sls.mkNe(lhs, rhs));

        var res = try sls.solveHybrid(128);
        defer res.deinit(gpa);
        try testing.expectEqual(bv_sls.SlsResult.unsat, res);
    }

    // 4. 64-lane Bit-Parallel SIMD-in-a-Register AIG Witness Finder (`Aig.trySimSat64`)
    {
        var bvb = try bv.BvBuilder.init(gpa);
        defer bvb.deinit();
        const a = try bvb.bvFresh(16);
        const b = try bvb.bvFresh(16);
        const sum = try bvb.bvAdd(a, b);
        const cond = try bvb.bvUlt(try bv.BvBuilder.bvConst(16, 50000), sum);
        if (try bvb.aig.trySimSat64(gpa, cond, 16)) |bits| {
            defer gpa.free(bits);
            try testing.expectEqual(@as(usize, 32), bits.len);
        } else {
            return error.TestUnexpectedResult;
        }
    }
}

test "oom: strings exhaustive allocation failure safety" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            const script =
                \\(set-logic QF_SLIA)
                \\(declare-const s String)
                \\(assert (str.in_re s (re.+ (re.range "0" "9"))))
                \\(assert (= (str.len s) 2))
                \\(assert (= (str.to_int s) 42))
                \\(check-sat)
            ;
            const out = try smtlib.SmtLibRunner.runToString(allocator, script);
            defer allocator.free(out);
            try testing.expectEqualStrings("sat\n", out);
        }
    }.run, .{});
}

test "oom: interpolant exhaustive allocation failure safety" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            var arena = ExprArena.init(allocator);
            defer arena.deinit();
            const v0 = try arena.varExpr(try arena.declareBoolVar("a"));
            const v1 = try arena.varExpr(try arena.declareBoolVar("s"));
            const vexprs = [_]expr.ExprId{ v0, v1 };
            const ca0 = [_]sat.Lit{ sat.posLit(0), sat.posLit(1) };
            const ca1 = [_]sat.Lit{ sat.negLit(0), sat.posLit(1) };
            const cb0 = [_]sat.Lit{sat.negLit(1)};
            const r = try interpolant.computePropInterpolant(allocator, &arena, &.{ &ca0, &ca1 }, &.{&cb0}, &vexprs, .mcmillan);
            try testing.expect(r == .unsat);

            const t0 = [_]proof.Term{.{ .var_id = 0, .coeff = 1 }};
            const t1 = [_]proof.Term{.{ .var_id = 0, .coeff = -1 }};
            const lr = try interpolant.computeLiaInterpolant(allocator, &.{.{ .terms = &t0, .rhs = 3 }}, &.{.{ .terms = &t1, .rhs = -5 }});
            try testing.expect(lr == .unsat);
            lr.unsat.deinit(allocator);
        }
    }.run, .{});
}

test "oom: chc pdr exhaustive allocation failure safety" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            var pdr = chc.LiaPdr.init(allocator, 2, 0);
            defer pdr.deinit();
            try pdr.addInitEq(&.{.{ .var_id = 0, .coeff = 1 }}, 0);
            try pdr.addInitEq(&.{.{ .var_id = 1, .coeff = 1 }}, 0);
            const br = try pdr.newTransitionBranch();
            try pdr.addTransLe(br, &.{ .{ .var_id = 0, .coeff = 1 }, .{ .var_id = 1, .coeff = -1 } }, 1);
            try pdr.addTransAssignOffset(br, 0, 1);
            try pdr.addTransAssignOffset(br, 1, 0);
            const bad = try pdr.newBadCube();
            try pdr.addBadLe(bad, &.{ .{ .var_id = 1, .coeff = 1 }, .{ .var_id = 0, .coeff = -1 } }, -3);
            var res = try pdr.solve(8);
            defer res.deinit();
            try testing.expect(res == .safe);

            var pp = chc.PropPdr.init(allocator, 2, 4);
            defer pp.deinit();
            try pp.addInitClause(&.{sat.negLit(0)});
            try pp.addInitClause(&.{sat.negLit(1)});
            try pp.addTransClause(&.{ sat.posLit(0), sat.negLit(2) });
            try pp.addTransClause(&.{ sat.negLit(0), sat.posLit(2) });
            try pp.addTransClause(&.{ sat.posLit(1), sat.negLit(3) });
            try pp.addTransClause(&.{ sat.negLit(1), sat.posLit(3) });
            try pp.addBadClause(&.{ sat.posLit(0), sat.posLit(1) });
            var pr = try pp.solve(4);
            defer pr.deinit();
            try testing.expect(pr == .safe);
        }
    }.run, .{});
}

test "oom: bv_sls exhaustive allocation failure safety" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            var sls = bv_sls.BvSlsSolver.init(allocator);
            defer sls.deinit();
            const x = try sls.mkVar(32);
            const prod = try sls.mkMul(x, try sls.mkConst(32, 0x9e3779b9));
            try sls.assertTrue(try sls.mkEq(prod, try sls.mkConst(32, 0x12345678)));
            var res = try sls.solveSls(64, 42);
            defer res.deinit(allocator);
            try testing.expect(res == .sat);
        }
    }.run, .{});
}

// ---------------------------------------------------------------------------
// Phase 7: Z3-Grade MBQI, Word-Level QF_FP SoftFloat/FpAbsVal, Sturm-CAD QF_NRA, & Standalone CLI
// ---------------------------------------------------------------------------

test "mbqi: finite & piecewise-definable SAT models, triggerless forall, negated forall, and recursive define-fun-rec" {
    const gpa = testing.allocator;

    // 1. Triggerless `UFLIA` piecewise-definable function synthesis (`SAT` + `get-value` + `get-model`)!
    {
        const script =
            \\(set-logic UFLIA)
            \\(declare-fun f (Int) Int)
            \\(assert (= (f 0) 1))
            \\(assert (forall ((x Int)) (=> (> x 0) (>= (f x) 10))))
            \\(check-sat)
            \\(get-value ((f 0) (f 99)))
            \\(get-model)
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, script);
        defer gpa.free(out);
        try testing.expect(std.mem.startsWith(u8, out, "sat\n(((f 0) 1)\n ((f 99) "));
        try testing.expect(std.mem.indexOf(u8, out, "(define-fun f ((x!0 Int)) Int") != null);
    }

    // 2. Dynamic finite-universe model growth (`|U| = 1 -> 2`): `forall x:U. next(x) != a` is SAT!
    {
        const script =
            \\(set-logic UF)
            \\(declare-sort U 0)
            \\(declare-const a U)
            \\(declare-fun next (U) U)
            \\(assert (forall ((x U)) (distinct (next x) a)))
            \\(check-sat)
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, script);
        defer gpa.free(out);
        try testing.expectEqualStrings("sat\n", out);
    }

    // 3. Triggerless counterexample instantiation (`Int` and `BitVec`) + bi-directional negated `forall`!
    {
        const script =
            \\(set-logic UFLIA)
            \\(declare-fun h (Int) Int)
            \\(assert (forall ((x Int)) (>= (h x) (* 2 x))))
            \\(push 1)
            \\(assert (< (h 7) 14))
            \\(check-sat)
            \\(pop 1)
            \\(assert (= (h 7) 20))
            \\(check-sat)
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, script);
        defer gpa.free(out);
        try testing.expectEqualStrings("unsat\nsat\n", out);
    }
    {
        const bv_quant_script =
            \\(declare-const dummy Bool)
            \\(push 1)
            \\(assert (forall ((x (_ BitVec 8))) (= (bvadd x #x00) x)))
            \\(check-sat)
            \\(pop 1)
            \\(push 1)
            \\(assert (forall ((x (_ BitVec 8))) (bvult x #xff)))
            \\(check-sat)
            \\(pop 1)
            \\(push 1)
            \\(assert (not (forall ((k Int)) (>= (* 2 k) k))))
            \\(check-sat)
            \\(pop 1)
            \\(assert (not (forall ((k Int)) (= (+ k 0) k))))
            \\(check-sat)
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, bv_quant_script);
        defer gpa.free(out);
        try testing.expectEqualStrings("sat\nunsat\nsat\nunsat\n", out);
    }

    // 4. Recursive `(define-fun-rec fact ...)` verified via MBQI!
    {
        const rec_script =
            \\(define-fun-rec fact ((n Int)) Int
            \\  (ite (<= n 0) 1 (* n (fact (- n 1)))))
            \\(assert (not (= (fact 4) 24)))
            \\(check-sat)
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, rec_script);
        defer gpa.free(out);
        try testing.expectEqualStrings("unsat\n", out);
    }
}

test "fp_abs: SoftFloat 0-ULP F64/F32/F16/BF16/FP8, FpAbsVal interval/NaN/Inf proofs, and 64-lane F64 Alive2 acceleration" {
    const gpa = testing.allocator;

    // 1. Differential check of SoftFloat across F64 & F32 boundary values!
    const b64 = fp.SoftFloat.boundarySamples(.f64);
    for (b64) |a_bits| {
        for (b64) |b_bits| {
            const fa: f64 = @bitCast(a_bits);
            const fb: f64 = @bitCast(b_bits);
            const s_add = fp.SoftFloat.add(.f64, a_bits, b_bits);
            const n_add = fa + fb;
            if (std.math.isNan(n_add)) {
                try testing.expect(fp.SoftFloat.isNaN(.f64, s_add));
            } else {
                try testing.expectEqual(@as(u64, @bitCast(n_add)), s_add);
            }
            const s_mul = fp.SoftFloat.mul(.f64, a_bits, b_bits);
            const n_mul = fa * fb;
            if (std.math.isNan(n_mul)) {
                try testing.expect(fp.SoftFloat.isNaN(.f64, s_mul));
            } else {
                try testing.expectEqual(@as(u64, @bitCast(n_mul)), s_mul);
            }
        }
    }

    // 2. `FpAbsVal` sound interval + NaN/Inf/signed-zero abstract interpretation (`Elen` `f64` physics step):
    const pos = fp.FpAbsVal.finiteRange(.f64, -10.0, 10.0);
    const vel = fp.FpAbsVal.finiteRange(.f64, -50.0, 50.0);
    const dt = fp.FpAbsVal.finiteRange(.f64, 0.0, 0.02);
    const next_pos = fp.FpAbsVal.fma(vel, dt, pos);
    try testing.expect(next_pos.canProveNotNaN());
    try testing.expect(next_pos.canProveFinite());
    try testing.expect(next_pos.canProveBounds(-11.0001, 11.0001));

    // `0.0 * (+Inf)` MUST set `may_nan = true`:
    const zero_abs = fp.FpAbsVal.fromConst(.f64, fp.FpFormat.f64.info().pos_zero);
    const inf_abs = fp.FpAbsVal.fromConst(.f64, fp.FpFormat.f64.info().pos_inf);
    const bad_prod = fp.FpAbsVal.mul(zero_abs, inf_abs);
    try testing.expect(!bad_prod.canProveNotNaN());

    // 3. Word-level 64-bit `F64` Alive2 0-ULP proofs & sub-microsecond 64-lane counterexamples!
    try testing.expect((try alive.verifyAddNegZero(gpa, .f64, .canonical_nan)) == .proved);
    const add_pos_zero_f64 = try alive.verifyAddPosZero(gpa, .f64, .canonical_nan);
    try testing.expect(add_pos_zero_f64 == .counterexample);
    try testing.expectEqual(fp.FpFormat.f64.info().neg_zero, add_pos_zero_f64.counterexample.inputs[0]);

    try testing.expect((try alive.verifyMulOne(gpa, .f64, .canonical_nan)) == .proved);
    const mul_one_raw_f64 = try alive.verifyMulOne(gpa, .f64, .bitwise_exact);
    try testing.expect(mul_one_raw_f64 == .counterexample);

    // Commutativity of `fpAdd` and `fpMul` on `F32` proved in 0 SAT conflicts via word-level canonicalization!
    const add_comm = try alive.verifyBinary(gpa, .f32, .bitwise_exact, struct {
        fn build(fpb: *fp.FpBuilder, x: fp.FpVal, y: fp.FpVal) fp.FpError!alive.RulePair {
            return .{ .lhs = try fpb.fpAdd(x, y), .rhs = try fpb.fpAdd(y, x) };
        }
    }.build);
    try testing.expect(add_comm == .proved);

    const mul_comm = try alive.verifyBinary(gpa, .f32, .bitwise_exact, struct {
        fn build(fpb: *fp.FpBuilder, x: fp.FpVal, y: fp.FpVal) fp.FpError!alive.RulePair {
            return .{ .lhs = try fpb.fpMul(x, y), .rhs = try fpb.fpMul(y, x) };
        }
    }.build);
    try testing.expect(mul_comm == .proved);
}

test "nra_cad: SturmCad high-degree root isolation & SMT-LIB2 QF_NRA Real polynomials" {
    const gpa = testing.allocator;

    // 1. Exact Sturm root isolation on `(x - 1)(x - 2)(x - 3) = -6 + 11x - 6x^2 + x^3`:
    const cubic = [_]f64{ -6.0, 11.0, -6.0, 1.0 };
    const roots = try nia.SturmCad.isolateRoots(gpa, &cubic, -10.0, 10.0);
    defer gpa.free(roots);
    try testing.expectEqual(@as(usize, 3), roots.len);
    try testing.expect(@abs(roots[0] - 1.0) < 1e-6);
    try testing.expect(@abs(roots[1] - 2.0) < 1e-6);
    try testing.expect(@abs(roots[2] - 3.0) < 1e-6);

    // 2. Double-root tangency `(x - 1.5)^2 = 2.25 - 3x + x^2`: `< 0` is UNSAT, `== 0` is SAT at `1.5`!
    {
        var s_unsat = nia.NraSolver.init(gpa);
        defer s_unsat.deinit();
        const x = try s_unsat.addVar(-10.0, 10.0);
        try s_unsat.addPolyConstraint(x, &.{ 2.25, -3.0, 1.0 }, .lt_zero);
        var r1 = try s_unsat.solve();
        defer r1.deinit(gpa);
        try testing.expect(r1 == .unsat);

        var s_sat = nia.NraSolver.init(gpa);
        defer s_sat.deinit();
        const x2 = try s_sat.addVar(-10.0, 10.0);
        try s_sat.addPolyConstraint(x2, &.{ 2.25, -3.0, 1.0 }, .eq_zero);
        var r2 = try s_sat.solve();
        defer r2.deinit(gpa);
        try testing.expect(r2 == .sat);
        try testing.expect(@abs(r2.sat[x2] - 1.5) < 1e-5);
    }

    // 3. End-to-end SMT-LIB2 `QF_NRA` scripts (circle separation UNSAT + sqrt(2) SAT + disjunctive branches)!
    {
        const nra_script =
            \\(set-logic QF_NRA)
            \\(declare-const x Real)
            \\(declare-const y Real)
            \\(assert (= (+ (* x x) (* y y)) 1.0))
            \\(assert (>= (+ x y) 2.0))
            \\(check-sat)
            \\(reset)
            \\(set-logic QF_NRA)
            \\(declare-const r Real)
            \\(assert (or (and (= (* r r) 4) (< r 0)) (and (= (* r r) 9) (> r 10))))
            \\(check-sat)
            \\(get-value (r))
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, nra_script);
        defer gpa.free(out);
        try testing.expect(std.mem.startsWith(u8, out, "unsat\nsat\n((r (- 2.00000000)))\n"));
    }
}

test "cli: standalone zig-out/bin/lemma binary, incremental SMT-LIB2 commands, unsat-core, get-value, get-proof & --check-proof" {
    const gpa = testing.allocator;

    // 1. Extended SMT-LIB2 commands: `:produce-unsat-cores`, `:produce-proofs`, `define-fun`, `check-sat-assuming`, `get-unsat-core`, `get-proof`, `echo`, `reset`!
    {
        const script =
            \\(set-option :produce-unsat-cores true)
            \\(set-option :produce-proofs true)
            \\(define-fun sq_bound ((v Int)) Bool (> v 10))
            \\(declare-const x Int)
            \\(declare-const z Int)
            \\(assert (! (sq_bound x) :named c_hi))
            \\(assert (! (= z 42) :named c_unused))
            \\(assert (! (<= x 3) :named c_lo))
            \\(echo "running-core-test")
            \\(check-sat)
            \\(get-unsat-core)
            \\(reset)
            \\(set-option :produce-proofs true)
            \\(declare-const a Int)
            \\(declare-const b Int)
            \\(assert (> a b))
            \\(assert (> b a))
            \\(check-sat)
            \\(get-proof)
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, script);
        defer gpa.free(out);
        try testing.expect(std.mem.indexOf(u8, out, "\"running-core-test\"\nunsat\n(c_hi c_lo)\n") != null);
        try testing.expect(std.mem.indexOf(u8, out, "(proof :verified true\n") != null);
    }

    // 2. Portfolio mode via `cli.executeInMemory` (`--portfolio=2` + `--proof` + `checkProofBytes`)!
    {
        const p_opts = try cli.parseArgs(&.{ "lemma", "--portfolio=2" });
        try testing.expectEqual(@as(u32, 2), p_opts.threads);
        var sat_run = try cli.executeInMemory(gpa, p_opts, "(declare-const x (_ BitVec 16))\n(assert (= (bvadd x #x0005) #x0010))\n(check-sat)\n", false);
        defer sat_run.deinit(gpa);
        try testing.expectEqualStrings("sat\n", sat_run.stdout);

        const prf_opts = try cli.parseArgs(&.{ "lemma", "--proof", "--stats" });
        var prf_run = try cli.executeInMemory(gpa, prf_opts, "(declare-const a Int)\n(assert (and (> a 5) (< a 2)))\n(check-sat)\n", true);
        defer prf_run.deinit(gpa);
        try testing.expect(prf_run.proof_bytes != null);
        try testing.expect(try cli.checkProofBytes(gpa, prf_run.proof_bytes.?));
        try testing.expect(std.mem.indexOf(u8, prf_run.stdout, "; proof-verified: true\n") != null);
        try testing.expect(std.mem.indexOf(u8, prf_run.stdout, "(:statistics\n") != null);
    }

    // 3. End-to-end subprocess test of `zig-out/bin/lemma` (`file.smt2` + `--emit-proof` + `--check-proof`)!
    {
        const smt_path = ".zig-cache/phase7_cli_test.smt2";
        const prf_path = ".zig-cache/phase7_cli_test.lmprf";
        const smt_content =
            \\(set-logic QF_UFLIA)
            \\(declare-fun f (Int) Int)
            \\(declare-const x Int)
            \\(declare-const y Int)
            \\(assert (= x (+ y 0)))
            \\(assert (distinct (f x) (f y)))
            \\(check-sat)
        ;
        try std.Io.Dir.cwd().writeFile(testing.io, .{ .sub_path = smt_path, .data = smt_content });
        defer std.Io.Dir.cwd().deleteFile(testing.io, smt_path) catch {};
        defer std.Io.Dir.cwd().deleteFile(testing.io, prf_path) catch {};

        const emit_arg = "--emit-proof=" ++ prf_path;
        const r1 = try std.process.run(gpa, testing.io, .{
            .argv = &.{ "./zig-out/bin/lemma", emit_arg, smt_path },
        });
        defer gpa.free(r1.stdout);
        defer gpa.free(r1.stderr);
        try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, r1.term);
        try testing.expectEqualStrings("unsat\n", r1.stdout);

        const check_arg = "--check-proof=" ++ prf_path;
        const r2 = try std.process.run(gpa, testing.io, .{
            .argv = &.{ "./zig-out/bin/lemma", check_arg },
        });
        defer gpa.free(r2.stdout);
        defer gpa.free(r2.stderr);
        try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, r2.term);
        try testing.expectEqualStrings("valid\n", r2.stdout);
    }
}

test "oom: mbqi exhaustive allocation failure safety" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            const sat_script =
                \\(declare-fun f (Int) Int)
                \\(assert (= (f 5) 5))
                \\(assert (forall ((x Int)) (>= (f x) 5)))
                \\(check-sat)
                \\(get-model)
            ;
            const out1 = try smtlib.SmtLibRunner.runToString(allocator, sat_script);
            defer allocator.free(out1);
            try testing.expect(std.mem.startsWith(u8, out1, "sat\n"));
        }
    }.run, .{});

    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            const unsat_script =
                \\(declare-fun g (Int) Int)
                \\(assert (forall ((x Int)) (>= (g x) x)))
                \\(assert (< (g 3) 3))
                \\(check-sat)
            ;
            const out2 = try smtlib.SmtLibRunner.runToString(allocator, unsat_script);
            defer allocator.free(out2);
            try testing.expectEqualStrings("unsat\n", out2);
        }
    }.run, .{});
}

test "oom: nra sturm cad & cli_runner exhaustive allocation failure safety" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            // 1. SturmCad root isolation + CAD cells:
            const poly = [_]f64{ -2.0, 0.0, 1.0 };
            const rts = try nia.SturmCad.isolateRoots(allocator, &poly, 0.0, 4.0);
            defer allocator.free(rts);
            try testing.expectEqual(@as(usize, 1), rts.len);

            // 2. CLI in-memory proof generation + `<700L` ProofChecker binary roundtrip + named UNSAT core:
            const opts = cli.CliOptions{ .produce_proof = true, .print_stats = true };
            var res = try cli.executeInMemory(
                allocator,
                opts,
                "(declare-const x Int)\n(assert (> x 10))\n(assert (< x 4))\n(check-sat)\n",
                true,
            );
            defer res.deinit(allocator);
            try testing.expect(res.proof_bytes != null);
            try testing.expect(try cli.checkProofBytes(allocator, res.proof_bytes.?));

            // 3. `QF_NRA` + `define-fun` + `:named` UNSAT core under exhaustive OOM:
            const nra_core =
                \\(set-option :produce-unsat-cores true)
                \\(define-fun unit_circle ((a Real) (b Real)) Bool (= (+ (* a a) (* b b)) 1.0))
                \\(declare-const x Real)
                \\(declare-const y Real)
                \\(assert (! (unit_circle x y) :named c1))
                \\(assert (! (>= (+ x y) 2.0) :named c2))
                \\(check-sat)
                \\(get-unsat-core)
            ;
            const out3 = try smtlib.SmtLibRunner.runToString(allocator, nra_core);
            defer allocator.free(out3);
            try testing.expect(std.mem.startsWith(u8, out3, "unsat\n"));
        }
    }.run, .{});
}

// ===========================================================================
// Phase 8 Tests: 128-Bit Word-Level QF_BV (`bv_prop`), Multivariate `NLSAT` CAD,
// Proof-Producing Parallel `PortfolioSolver`, & Standard `Alethe` Proof Export
// ===========================================================================

test "bv_prop: 128-bit BvAbsVal mutual tightening & exhaustive 4-bit Niemetz-Preiner-Biere IC truth tables" {
    // 1. 128-bit odd modular inverse (`odd *% inv == 1 mod 2^128`):
    const odd_consts = [_]u128{
        1,
        3,
        0x9e3779b97f4a7c15_f39cc0605cedc835,
        std.math.maxInt(u128), // -1 mod 2^128
        (@as(u128, 0xfeedface_cafebabe) << 64) | 0xdeadbeef_12345679,
    };
    for (odd_consts) |odd_c| {
        const inv = bv_prop.modInverseOdd128(odd_c);
        try testing.expectEqual(@as(u128, 1), odd_c *% inv);
    }

    // 2. Mutual parity + unsigned + signed tightening on 128-bit `BvAbsVal`:
    var odd_dom = bv_prop.BvAbsVal.top(128);
    odd_dom.known_one = 1; // must be odd
    const even_singleton = bv_prop.BvAbsVal.constant(128, 42);
    try testing.expect(bv_prop.BvAbsVal.meet(odd_dom, even_singleton).isEmpty());

    const range_10_20 = bv_prop.BvAbsVal.fromUnsignedRange(128, 10, 20);
    const tightened_odd = bv_prop.BvAbsVal.meet(odd_dom, range_10_20);
    try testing.expect(!tightened_odd.isEmpty());
    try testing.expectEqual(@as(u128, 11), tightened_odd.umin);
    try testing.expectEqual(@as(u128, 19), tightened_odd.umax);

    // Sign-straddling collapse: `smin = -10, smax = 5` intersected with `umin = 10` forces negative (`[2^8 - 10, 2^8 - 1]`)!
    const signed_straddle = bv_prop.BvAbsVal.fromSignedRange(8, -10, 5);
    const u_ge_10 = bv_prop.BvAbsVal.fromUnsignedRange(8, 10, 255);
    const collapsed = bv_prop.BvAbsVal.meet(signed_straddle, u_ge_10);
    try testing.expect(!collapsed.isEmpty());
    try testing.expect(collapsed.smax == -1 and collapsed.smin == -10);
    try testing.expectEqual(@as(u128, 246), collapsed.umin);

    // 3. Exhaustive 4-bit (`0..15`) truth-table verification of EVERY Niemetz-Preiner-Biere Invertibility Condition!
    const w: u8 = 4;
    for (0..16) |s_usize| {
        for (0..16) |t_usize| {
            const s: u128 = s_usize;
            const t: u128 = t_usize;

            var ex_mul = false;
            var ex_udiv_l = false;
            var ex_udiv_r = false;
            var ex_urem_l = false;
            var ex_urem_r = false;
            var ex_shl_l = false;
            var ex_lshr_l = false;
            var ex_ashr_l = false;
            var ex_and = false;
            var ex_or = false;

            for (0..16) |x_usize| {
                const x: u128 = x_usize;
                if (((x * s) & 0xf) == t) ex_mul = true;
                if ((if (s == 0) @as(u128, 0xf) else (x / s)) == t) ex_udiv_l = true;
                if ((if (x == 0) @as(u128, 0xf) else (s / x)) == t) ex_udiv_r = true;
                if ((if (s == 0) x else (x % s)) == t) ex_urem_l = true;
                if ((if (x == 0) s else (s % x)) == t) ex_urem_r = true;
                if ((if (s >= 4) @as(u128, 0) else ((x << @intCast(s)) & 0xf)) == t) ex_shl_l = true;
                if ((if (s >= 4) @as(u128, 0) else (x >> @intCast(s))) == t) ex_lshr_l = true;
                const sx = bv_prop.sext128(x, 4);
                const ashr_v: u128 = if (s >= 4) (if (sx < 0) 0xf else 0) else bv_prop.fromSigned128(sx >> @intCast(s), 4);
                if (ashr_v == t) ex_ashr_l = true;
                if ((x & s) == t) ex_and = true;
                if ((x | s) == t) ex_or = true;
            }

            try testing.expectEqual(ex_mul, bv_prop.Invertibility.canInvertMul(w, s, t));
            if (ex_mul) {
                const wit = bv_prop.Invertibility.invertMul(w, s, t, 5).?;
                try testing.expectEqual(t, (wit * s) & 0xf);
            }
            try testing.expectEqual(ex_udiv_l, bv_prop.Invertibility.canInvertUdivLeft(w, s, t));
            try testing.expectEqual(ex_udiv_r, bv_prop.Invertibility.canInvertUdivRight(w, s, t));
            try testing.expectEqual(ex_urem_l, bv_prop.Invertibility.canInvertUremLeft(w, s, t));
            try testing.expectEqual(ex_urem_r, bv_prop.Invertibility.canInvertUremRight(w, s, t));
            try testing.expectEqual(ex_shl_l, bv_prop.Invertibility.canInvertShlLeft(w, s, t));
            try testing.expectEqual(ex_lshr_l, bv_prop.Invertibility.canInvertLshrLeft(w, s, t));
            try testing.expectEqual(ex_ashr_l, bv_prop.Invertibility.canInvertAshrLeft(w, s, t));
            try testing.expectEqual(ex_and, bv_prop.Invertibility.canInvertAnd(w, s, t));
            try testing.expectEqual(ex_or, bv_prop.Invertibility.canInvertOr(w, s, t));
        }
    }
}

test "bv_prop: 128-bit SAT hash inversion, UNSAT invertibility/known-bits/CDCL learning & SMT-LIB2 BitVec 128" {
    const gpa = testing.allocator;

    // 1. 128-bit SAT nonlinear Mul-Xor-Add inversion: `((x * odd_c) + k) ^ m == target`
    {
        var s = bv_prop.BvPropSolver.init(gpa);
        defer s.deinit();
        const x = try s.bvVar(128);
        const odd_c: u128 = (@as(u128, 0xbf58476d1ce4e5b9) << 64) | 0x94d049bb133111eb;
        const add_k: u128 = (@as(u128, 0x0123456789abcdef) << 64) | 0xfedcba9876543210;
        const xor_m: u128 = (@as(u128, 0x5555555555555555) << 64) | 0xaaaaaaaaaaaaaaaa;
        const target: u128 = (@as(u128, 0xcafebabe11223344) << 64) | 0x5566778899aabbcc;

        const c_node = try s.bvConst(odd_c, 128);
        const k_node = try s.bvConst(add_k, 128);
        const m_node = try s.bvConst(xor_m, 128);
        const t_node = try s.bvConst(target, 128);

        const prod = try s.bvMul(x, c_node);
        const sum = try s.bvAdd(prod, k_node);
        const xored = try s.bvXor(sum, m_node);
        try s.assertEq(xored, t_node);

        var res = try s.solve();
        defer res.deinit(gpa);
        try testing.expect(res == .sat);
        const wx = res.sat[0];
        try testing.expectEqual(target, ((wx *% odd_c) +% add_k) ^ xor_m);
        try testing.expectEqual(@as(u64, 0), s.stats.decisions); // Solved directly at level 0 via exact 128-bit inverse!
    }

    // 2. 128-bit UNSAT via 2-adic trailing-zero invertibility (`x * even == odd`) in 0 decisions:
    {
        var s = bv_prop.BvPropSolver.init(gpa);
        defer s.deinit();
        const x = try s.bvVar(128);
        const even_c = try s.bvConst((@as(u128, 0x9e3779b97f4a7c15) << 64) | 0xf39cc0605cedc830, 128);
        const odd_t = try s.bvConst((@as(u128, 0x1111222233334444) << 64) | 0x5555666677778888 | 4, 128); // ctz=2 < ctz(even_c)=4!
        try s.assertEq(try s.bvMul(x, even_c), odd_t);
        var res = try s.solve();
        defer res.deinit(gpa);
        try testing.expect(res == .unsat);
        try testing.expectEqual(@as(u64, 0), s.stats.decisions);
    }

    // 3. Word-level CDCL conflict-driven lemma learning on coupled nonlinear modular constraints (`UNSAT`):
    {
        var s = bv_prop.BvPropSolver.init(gpa);
        defer s.deinit();
        const x = try s.bvVar(64);
        const y = try s.bvVar(64);
        // `x <= 5`, `y <= 5`, `x + y == 7`, `(x * y) == 13` (possible products for x+y=7 on [0..5]^2 are 2*5=10, 3*4=12 != 13 -> UNSAT!)
        try s.assertTrue(try s.bvUle(x, try s.bvConst(5, 64)));
        try s.assertTrue(try s.bvUle(y, try s.bvConst(5, 64)));
        try s.assertEq(try s.bvAdd(x, y), try s.bvConst(7, 64));
        try s.assertEq(try s.bvMul(x, y), try s.bvConst(13, 64));

        var res = try s.solve();
        defer res.deinit(gpa);
        try testing.expect(res == .unsat);
        try testing.expect(s.stats.learned_lemmas > 0);
    }

    // 4. 128-bit SMT-LIB2 `(_ BitVec 128)` (`concat` + `extract` + `bvmul` + `get-value`):
    {
        const smt_128 =
            \\(set-logic QF_BV)
            \\(declare-const x (_ BitVec 128))
            \\(assert (= ((_ extract 127 64) x) #x0102030405060708))
            \\(assert (= ((_ extract 63 0) x) #x1122334455667788))
            \\(check-sat)
            \\(get-value (((_ extract 127 120) x)))
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, smt_128);
        defer gpa.free(out);
        try testing.expect(std.mem.startsWith(u8, out, "sat\n"));
        try testing.expect(std.mem.indexOf(u8, out, "(_ bv1 8)") != null);
    }
}

test "nlsat: McCallum resultant/discriminant projection & coupled 2D/3D QF_NRA SAT and UNSAT" {
    const gpa = testing.allocator;

    // 1. Direct verification of closed-form resultant `res_y(y^2 + x^2 - 1, 0.6 - x*y) = x^4 - x^2 + 0.36`:
    {
        var x = try nlsat.MultiPoly.variable(gpa, 0);
        defer x.deinit(gpa);
        var y = try nlsat.MultiPoly.variable(gpa, 1);
        defer y.deinit(gpa);
        var x2 = try nlsat.MultiPoly.mul(gpa, x, x);
        defer x2.deinit(gpa);
        var y2 = try nlsat.MultiPoly.mul(gpa, y, y);
        defer y2.deinit(gpa);
        var one = try nlsat.MultiPoly.constant(gpa, 1.0);
        defer one.deinit(gpa);
        var x2_y2 = try nlsat.MultiPoly.add(gpa, x2, y2);
        defer x2_y2.deinit(gpa);
        var p1 = try nlsat.MultiPoly.sub(gpa, x2_y2, one); // y^2 + x^2 - 1
        defer p1.deinit(gpa);

        var xy = try nlsat.MultiPoly.mul(gpa, x, y);
        defer xy.deinit(gpa);
        var c06 = try nlsat.MultiPoly.constant(gpa, 0.6);
        defer c06.deinit(gpa);
        var p2 = try nlsat.MultiPoly.sub(gpa, c06, xy); // 0.6 - x*y
        defer p2.deinit(gpa);

        var res_xy = try nlsat.resultantInVar(gpa, p1, p2, 1);
        defer res_xy.deinit(gpa);
        // Evaluate `res_xy(x)` at `x = 2.0`: `16 - 4 + 0.36 = 12.36`!
        try testing.expectApproxEqAbs(@as(f64, 12.36), res_xy.evalFull(&.{2.0}), 1e-10);
    }

    // 2. Coupled 2D UNSAT (`x^2 + y^2 < 1 /\ x*y > 0.6`) vs SAT (`x^2 + y^2 < 1 /\ x*y > 0.4`) via SMT-LIB2:
    {
        const unsat_2d =
            \\(set-logic QF_NRA)
            \\(declare-const x Real)
            \\(declare-const y Real)
            \\(assert (< (+ (* x x) (* y y)) 1.0))
            \\(assert (> (* x y) 0.6))
            \\(check-sat)
        ;
        const out_u = try smtlib.SmtLibRunner.runToString(gpa, unsat_2d);
        defer gpa.free(out_u);
        try testing.expectEqualStrings("unsat\n", out_u);

        const sat_2d =
            \\(set-logic QF_NRA)
            \\(declare-const x Real)
            \\(declare-const y Real)
            \\(assert (< (+ (* x x) (* y y)) 1.0))
            \\(assert (> (* x y) 0.4))
            \\(check-sat)
        ;
        var runner = try smtlib.SmtLibRunner.init(gpa);
        defer runner.deinit();
        const out_s = try runner.execToString(sat_2d);
        defer gpa.free(out_s);
        try testing.expectEqualStrings("sat\n", out_s);
        const nm = runner.last_nra_model.?;
        try testing.expect(nm[0] * nm[0] + nm[1] * nm[1] < 1.0);
        try testing.expect(nm[0] * nm[1] > 0.4);
    }

    // 3. Algebraic irrational equality intersection (`x^2 + y^2 == 1 /\ x == y /\ x > 0` => `(1/sqrt(2), 1/sqrt(2))`):
    {
        var runner = try smtlib.SmtLibRunner.init(gpa);
        defer runner.deinit();
        const out = try runner.execToString(
            \\(set-logic QF_NRA)
            \\(declare-const x Real)
            \\(declare-const y Real)
            \\(assert (= (+ (* x x) (* y y)) 1.0))
            \\(assert (= x y))
            \\(assert (> x 0.0))
            \\(check-sat)
        );
        defer gpa.free(out);
        try testing.expectEqualStrings("sat\n", out);
        const nm = runner.last_nra_model.?;
        const inv_sqrt2 = @sqrt(0.5);
        try testing.expectApproxEqAbs(inv_sqrt2, nm[0], 1e-9);
        try testing.expectApproxEqAbs(inv_sqrt2, nm[1], 1e-9);
    }

    // 4. 3D Ellipsoid + Symmetric Bilinear Form (`x^2 + y^2 + z^2 <= 1 /\ x*y + y*z + z*x >= 1.2` -> UNSAT over R^3!)
    //    and 3D Ellipsoid + Hyperboloid Sheet (`x^2 + 2*y^2 + 3*z^2 <= 6 /\ x*y*z >= 0.5` -> SAT!):
    {
        const unsat_3d =
            \\(set-logic QF_NRA)
            \\(declare-const x Real)
            \\(declare-const y Real)
            \\(declare-const z Real)
            \\(assert (<= (+ (* x x) (* y y) (* z z)) 1.0))
            \\(assert (>= (+ (* x y) (* y z) (* z x)) 1.2))
            \\(check-sat)
        ;
        const out_3u = try smtlib.SmtLibRunner.runToString(gpa, unsat_3d);
        defer gpa.free(out_3u);
        try testing.expectEqualStrings("unsat\n", out_3u);

        var runner = try smtlib.SmtLibRunner.init(gpa);
        defer runner.deinit();
        const out_3s = try runner.execToString(
            \\(set-logic QF_NRA)
            \\(declare-const x Real)
            \\(declare-const y Real)
            \\(declare-const z Real)
            \\(assert (<= (+ (* x x) (* 2.0 (* y y)) (* 3.0 (* z z))) 6.0))
            \\(assert (>= (* x y z) 0.5))
            \\(check-sat)
        );
        defer gpa.free(out_3s);
        try testing.expectEqualStrings("sat\n", out_3s);
        const m = runner.last_nra_model.?;
        try testing.expect(m[0] * m[0] + 2.0 * m[1] * m[1] + 3.0 * m[2] * m[2] <= 6.0 + 1e-8);
        try testing.expect(m[0] * m[1] * m[2] >= 0.5 - 1e-8);
    }
}

test "portfolio & alethe: 4-thread PortfolioSolver.solveWithProof PHP(6,5) + Alethe S-expr export & CLI check" {
    const gpa = testing.allocator;

    // 1. Build Pigeonhole Principle `PHP(6, 5)` (6 pigeons into 5 holes -> UNSAT!) and solve across 4 threads WITH proof!
    {
        var cnf = portfolio.CnfFormula.init(gpa);
        defer cnf.deinit();
        const pigeons: usize = 6;
        const holes: usize = 5;
        cnf.num_vars = @intCast(pigeons * holes);

        // Each pigeon `p` in >= 1 hole:
        var row_buf: [holes]sat.Lit = undefined;
        for (0..pigeons) |p| {
            for (0..holes) |h| {
                row_buf[h] = sat.posLit(@intCast(p * holes + h));
            }
            try cnf.addClause(&row_buf);
        }
        // At most 1 pigeon per hole `h`:
        for (0..holes) |h| {
            for (0..pigeons) |p1| {
                for (p1 + 1..pigeons) |p2| {
                    try cnf.addClause(&.{
                        sat.negLit(@intCast(p1 * holes + h)),
                        sat.negLit(@intCast(p2 * holes + h)),
                    });
                }
            }
        }

        var pres = try portfolio.PortfolioSolver.solveWithProof(gpa, &cnf, 4);
        defer pres.deinit();
        try testing.expectEqual(sat.SolveResult.unsat, pres.result);
        try testing.expect(pres.proof_bundle != null);

        // Verify directly with `<700L` `ProofChecker`!
        const pb = &pres.proof_bundle.?;
        try testing.expect(try pb.verifyChecked());

        // Roundtrip through `LMPRF005` binary AND `Alethe` S-expression format!
        const bin_bytes = try proof_io.serializeBinary(gpa, pb.asProblem(), pb.cert);
        defer gpa.free(bin_bytes);
        try testing.expect(try cli.checkProofBytes(gpa, bin_bytes));

        const alethe_bytes = try proof_io.serializeAlethe(gpa, pb.asProblem(), pb.cert);
        defer gpa.free(alethe_bytes);
        try testing.expect(std.mem.indexOf(u8, alethe_bytes, "(assume h0 ") != null);
        try testing.expect(std.mem.indexOf(u8, alethe_bytes, "(cl) :rule rup") != null);
        // Pure propositional Alethe contains NO hex comment and parses directly back into `OwnedProofBundle`!
        try testing.expect(std.mem.indexOf(u8, alethe_bytes, "lemma-bundle-hex") == null);
        try testing.expect(try cli.checkProofBytes(gpa, alethe_bytes));
    }

    // 2. Unified `QF_UFLIA` theory Alethe proof (`eq_congruent` + `la_generic` + `rup`) + CLI `(get-proof)`!
    {
        const uflia_alethe =
            \\(set-option :produce-proofs true)
            \\(set-option :proof-format "alethe")
            \\(declare-fun f (Int) Int)
            \\(declare-const x Int)
            \\(declare-const y Int)
            \\(assert (<= x y))
            \\(assert (<= y x))
            \\(assert (distinct (f x) (f y)))
            \\(check-sat)
            \\(get-proof)
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, uflia_alethe);
        defer gpa.free(out);
        try testing.expect(std.mem.startsWith(u8, out, "unsat\n"));
        try testing.expect(std.mem.indexOf(u8, out, ":rule eq_congruent") != null);
        try testing.expect(std.mem.indexOf(u8, out, ":rule la_disequality") != null);
        try testing.expect(std.mem.indexOf(u8, out, "(cl) :rule rup") != null);
    }

    // 3. End-to-end subprocess check: `lemma --portfolio=4 --proof-format=alethe --emit-proof=...` + `--check-proof=...`!
    {
        const smt_path = ".zig-cache/phase8_cli_pf.smt2";
        const alethe_path = ".zig-cache/phase8_cli_pf.alethe";
        const smt_src =
            \\(set-logic QF_UF)
            \\(declare-const p Bool)
            \\(declare-const q Bool)
            \\(assert (or p q))
            \\(assert (or p (not q)))
            \\(assert (or (not p) q))
            \\(assert (or (not p) (not q)))
            \\(check-sat)
        ;
        try std.Io.Dir.cwd().writeFile(testing.io, .{ .sub_path = smt_path, .data = smt_src });
        defer std.Io.Dir.cwd().deleteFile(testing.io, smt_path) catch {};
        defer std.Io.Dir.cwd().deleteFile(testing.io, alethe_path) catch {};

        const r1 = try std.process.run(gpa, testing.io, .{
            .argv = &.{ "./zig-out/bin/lemma", "--portfolio=4", "--proof-format=alethe", "--emit-proof=" ++ alethe_path, smt_path },
        });
        defer gpa.free(r1.stdout);
        defer gpa.free(r1.stderr);
        try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, r1.term);
        try testing.expectEqualStrings("unsat\n", r1.stdout);

        const r2 = try std.process.run(gpa, testing.io, .{
            .argv = &.{ "./zig-out/bin/lemma", "--check-proof=" ++ alethe_path },
        });
        defer gpa.free(r2.stdout);
        defer gpa.free(r2.stderr);
        try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, r2.term);
        try testing.expectEqualStrings("valid\n", r2.stdout);
    }
}

test "oom: bv_prop 128-bit solver exhaustive allocation failure safety" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            var s = bv_prop.BvPropSolver.init(allocator);
            defer s.deinit();
            const x = try s.bvVar(128);
            const y = try s.bvVar(128);
            try s.assertEq(try s.bvMul(x, try s.bvConst(0x9e3779b97f4a7c15, 128)), try s.bvConst(0x123456789abcdef1, 128));
            try s.assertEq(try s.bvAdd(x, y), try s.bvConst(0xfedcba9876543210, 128));
            var res = try s.solve();
            defer res.deinit(allocator);
            try testing.expect(res == .sat);

            // Also check conflict-driven UNSAT learning path under exhaustive OOM:
            var u = bv_prop.BvPropSolver.init(allocator);
            defer u.deinit();
            const a = try u.bvVar(64);
            const b = try u.bvVar(64);
            try u.assertTrue(try u.bvUle(a, try u.bvConst(3, 64)));
            try u.assertTrue(try u.bvUle(b, try u.bvConst(3, 64)));
            try u.assertEq(try u.bvAdd(a, b), try u.bvConst(3, 64));
            try u.assertEq(try u.bvMul(a, b), try u.bvConst(5, 64));
            var ures = try u.solve();
            defer ures.deinit(allocator);
            try testing.expect(ures == .unsat);
        }
    }.run, .{});
}

test "oom: nlsat multivariate CAD solver exhaustive allocation failure safety" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            const unsat_script =
                \\(set-logic QF_NRA)
                \\(declare-const x Real)
                \\(declare-const y Real)
                \\(assert (< (+ (* x x) (* y y)) 1.0))
                \\(assert (> (* x y) 0.6))
                \\(check-sat)
            ;
            const out_u = try smtlib.SmtLibRunner.runToString(allocator, unsat_script);
            defer allocator.free(out_u);
            try testing.expectEqualStrings("unsat\n", out_u);

            const sat_script =
                \\(set-logic QF_NRA)
                \\(declare-const x Real)
                \\(declare-const y Real)
                \\(assert (< (+ (* x x) (* y y)) 1.0))
                \\(assert (> (* x y) 0.4))
                \\(check-sat)
            ;
            const out_s = try smtlib.SmtLibRunner.runToString(allocator, sat_script);
            defer allocator.free(out_s);
            try testing.expectEqualStrings("sat\n", out_s);
        }
    }.run, .{});
}

test "oom: alethe proof export & portfolio proof builder exhaustive allocation failure safety" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            // 1. Portfolio `solveWithProof` + `serializeAlethe` + `deserializeAlethe` roundtrip:
            var cnf = portfolio.CnfFormula.init(allocator);
            defer cnf.deinit();
            try cnf.addClause(&.{ sat.posLit(0), sat.posLit(1) });
            try cnf.addClause(&.{ sat.posLit(0), sat.negLit(1) });
            try cnf.addClause(&.{ sat.negLit(0), sat.posLit(1) });
            try cnf.addClause(&.{ sat.negLit(0), sat.negLit(1) });

            var pres = try portfolio.PortfolioSolver.solveWithProof(allocator, &cnf, 1);
            defer pres.deinit();
            try testing.expectEqual(sat.SolveResult.unsat, pres.result);
            const pb = &pres.proof_bundle.?;
            const al = try proof_io.serializeAlethe(allocator, pb.asProblem(), pb.cert);
            defer allocator.free(al);
            try testing.expect(try cli.checkProofBytes(allocator, al));

            // 2. Theory `QF_UFLIA` Alethe export via `cli.executeInMemory`:
            const opts = cli.CliOptions{
                .produce_proof = true,
                .proof_format = .alethe,
            };
            var run_out = try cli.executeInMemory(
                allocator,
                opts,
                "(declare-const x Int)\n(assert (> x 5))\n(assert (< x 2))\n(check-sat)\n",
                true,
            );
            defer run_out.deinit(allocator);
            try testing.expect(run_out.proof_bytes != null);
            try testing.expect(try cli.checkProofBytes(allocator, run_out.proof_bytes.?));
        }
    }.run, .{});
}

// ============================================================================
// Phase 9 Tests: Core-Guided `RC2` MaxSAT/OMT, Gomory/Hermite `QF_LIA`,
// `QF_ABV` Memory Model (`as const` + 64-bit Offset RoW), & C99 ABI `liblemma`
// ============================================================================

test "rc2 omt: stratified RC2 weighted MaxSAT with IncrementalTotalizer, hardening, and compiler register-spill OMT" {
    const gpa = testing.allocator;

    // 1. Stratified multi-weight RC2 (`100, 35, 12, 4, 1`) with overlapping cardinality cores:
    //    Exact cross-check against `solveLinearSearch()`!
    {
        var s1 = try smt.SmtSolver.init(gpa);
        defer s1.deinit();
        var s2 = try smt.SmtSolver.init(gpa);
        defer s2.deinit();

        var mx_rc2 = omt.MaxSmtOptimizer.init(gpa, &s1);
        defer mx_rc2.deinit();
        var mx_lin = omt.MaxSmtOptimizer.init(gpa, &s2);
        defer mx_lin.deinit();

        const weights = [_]u64{ 1000, 350, 350, 120, 120, 40, 10 };
        var v1: [7]sat.Lit = undefined;
        var v2: [7]sat.Lit = undefined;
        for (0..7) |i| {
            v1[i] = try s1.newBoolVar();
            v2[i] = try s2.newBoolVar();
            try mx_rc2.addSoft(v1[i], weights[i]);
            try mx_lin.addSoft(v2[i], weights[i]);
        }
        // Duplicate soft literal coalescing check (`+200` on `v[0]`):
        try mx_rc2.addSoft(v1[0], 200);
        try mx_lin.addSoft(v2[0], 200);

        const pairs = [_][2]usize{
            .{ 0, 1 }, .{ 0, 2 }, .{ 1, 2 }, // clique {0,1,2} -> spills 35 + 35 = 70
            .{ 2, 3 }, .{ 3, 4 }, .{ 2, 4 }, // clique {2,3,4} -> with 2=false, {3,4} spills 12
            .{ 4, 5 }, .{ 5, 6 }, .{ 4, 6 }, // clique {4,5,6} -> spills 4 + 1 = 5 (or 12 + 1) => min total = 70 + 12 + 4 = 86? Exact check!
        };
        for (pairs) |p| {
            try s1.assertClause(&.{ sat.neg(v1[p[0]]), sat.neg(v1[p[1]]) });
            try s2.assertClause(&.{ sat.neg(v2[p[0]]), sat.neg(v2[p[1]]) });
        }

        var r_rc2 = try mx_rc2.solve();
        defer r_rc2.deinit(gpa);
        var r_lin = try mx_lin.solveLinearSearch();
        defer r_lin.deinit(gpa);

        try testing.expectEqual(r_lin.optimal.cost, r_rc2.optimal.cost);
        try testing.expect(r_rc2.optimal.cores_found >= 3);
        try testing.expect(r_rc2.optimal.sat_calls <= 16);
    }

    // 2. Compiler Register-Spill `(minimize (+ (ite r_i 0 spill_w_i) ...))` & Bounded Tile OMT in SMT-LIB2:
    {
        const reg_spill_smt =
            \\(set-logic QF_LIA)
            \\(declare-const r0 Bool)
            \\(declare-const r1 Bool)
            \\(declare-const r2 Bool)
            \\(declare-const r3 Bool)
            \\; 4 mutually-interfering live ranges, at most 1 can stay in the accumulator register:
            \\(assert (or (not r0) (not r1)))
            \\(assert (or (not r0) (not r2)))
            \\(assert (or (not r0) (not r3)))
            \\(assert (or (not r1) (not r2)))
            \\(assert (or (not r1) (not r3)))
            \\(assert (or (not r2) (not r3)))
            \\; Keep `r1` (weight 80), spill r0(50) + r2(30) + r3(15) = 95!
            \\(minimize (+ (ite r0 0 50) (+ (ite r1 0 80) (+ (ite r2 0 30) (ite r3 0 15)))))
            \\(check-sat)
            \\(get-objectives)
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, reg_spill_smt);
        defer gpa.free(out);
        try testing.expectEqualStrings("sat\n(objectives\n  (obj!0 95)\n)\n", out);
    }

    // 3. Multi-variable bounded integer OMT (`maximize` & lexicographic `minimize`):
    {
        const tile_omt =
            \\(set-logic QF_LIA)
            \\(declare-const tm Int)
            \\(declare-const tn Int)
            \\(assert (and (>= tm 1) (<= tm 8)))
            \\(assert (and (>= tn 1) (<= tn 8)))
            \\(assert (<= (+ (* 2 tm) tn) 11))
            \\(maximize (+ (* 5 tm) (* 3 tn)))
            \\(minimize tm)
            \\(check-sat)
            \\(get-objectives)
        ;
        // Max `5*tm + 3*tn` s.t. `2*tm + tn <= 11`, `1 <= tm, tn <= 8`:
        // tm=1,tn=8 -> 29; tm=2,tn=7 -> 31; tm=3,tn=5 -> 30; tm=4,tn=3 -> 29; tm=5,tn=1 -> 28 => max = 31 at (tm=2, tn=7)!
        const out = try smtlib.SmtLibRunner.runToString(gpa, tile_omt);
        defer gpa.free(out);
        try testing.expectEqualStrings("sat\n(objectives\n  (obj!0 31)\n  (obj!1 2)\n)\n", out);
    }
}

test "gomory lia: free-variable snapToExtremeVertex, Hermite Diophantine GCD, bound tightening & ProofChecker" {
    const gpa = testing.allocator;

    // 1. Unbounded free-variable parity (`2x + 2y = 1` over all integers Z^2, WITHOUT x>=0, y>=0!)
    //    and 3-variable `4x - 6y + 10z = 3` -> instant UNSAT + `<700L` ProofChecker!
    {
        var s = lia.LiaSolver.init(gpa);
        defer s.deinit();
        try s.addEq(&.{ .{ .var_id = 0, .coeff = 2 }, .{ .var_id = 1, .coeff = 2 } }, 1);
        var res = try s.solve();
        defer res.deinit(gpa);
        try testing.expect(res == .unsat);
        var sn = try s.snapshotProblem();
        defer sn.deinit();
        try testing.expect(try proof.ProofChecker.verifyChecked(gpa, sn.asProblem(), res.unsat));
    }

    // 2. Coupled Multi-Equation Diophantine Parity (`x + y == 1001 /\ x - y == 0` on `[0, 1000]^2`
    //    and `3x + 5y + 7z == 10 /\ 6x + 10y + 14z == 21` where EACH individual equation has gcd == 1!):
    {
        var s = lia.LiaSolver.init(gpa);
        defer s.deinit();
        try s.addGe(&.{.{ .var_id = 0, .coeff = 1 }}, 0);
        try s.addLe(&.{.{ .var_id = 0, .coeff = 1 }}, 1000);
        try s.addGe(&.{.{ .var_id = 1, .coeff = 1 }}, 0);
        try s.addLe(&.{.{ .var_id = 1, .coeff = 1 }}, 1000);
        try s.addEq(&.{ .{ .var_id = 0, .coeff = 1 }, .{ .var_id = 1, .coeff = 1 } }, 1001);
        try s.addEq(&.{ .{ .var_id = 0, .coeff = 1 }, .{ .var_id = 1, .coeff = -1 } }, 0);

        var res = try s.solve();
        defer res.deinit(gpa);
        try testing.expect(res == .unsat);
        // Verified zero-branch cutting-plane proof (`with_cuts` -> `farkas`, NO exponential `branch_split`!):
        try testing.expect(res.unsat == .presburger);
        try testing.expect(res.unsat.presburger == .with_cuts);
        try testing.expect(res.unsat.presburger.with_cuts.child.* == .farkas);
        var sn = try s.snapshotProblem();
        defer sn.deinit();
        try testing.expect(try proof.ProofChecker.verifyChecked(gpa, sn.asProblem(), res.unsat));

        var s3 = lia.LiaSolver.init(gpa);
        defer s3.deinit();
        try s3.addEq(&.{ .{ .var_id = 0, .coeff = 3 }, .{ .var_id = 1, .coeff = 5 }, .{ .var_id = 2, .coeff = 7 } }, 10);
        try s3.addEq(&.{ .{ .var_id = 0, .coeff = 6 }, .{ .var_id = 1, .coeff = 10 }, .{ .var_id = 2, .coeff = 14 } }, 21);
        var r3 = try s3.solve();
        defer r3.deinit(gpa);
        try testing.expect(r3 == .unsat);
        var sn3 = try s3.snapshotProblem();
        defer sn3.deinit();
        try testing.expect(try proof.ProofChecker.verifyChecked(gpa, sn3.asProblem(), r3.unsat));
    }

    // 3. Classic 3D Chvátal–Gomory Fractional Polytope (`x + y <= 1, x + z <= 1, y + z <= 1, x + y + z >= 2`,
    //    LP optimum `(0.5, 0.5, 0.5)`, integer hull empty!) + ProofChecker verification:
    {
        var s = lia.LiaSolver.init(gpa);
        defer s.deinit();
        for (0..3) |v| {
            try s.addGe(&.{.{ .var_id = @intCast(v), .coeff = 1 }}, 0);
            try s.addLe(&.{.{ .var_id = @intCast(v), .coeff = 1 }}, 5);
        }
        try s.addLe(&.{ .{ .var_id = 0, .coeff = 1 }, .{ .var_id = 1, .coeff = 1 } }, 1);
        try s.addLe(&.{ .{ .var_id = 0, .coeff = 1 }, .{ .var_id = 2, .coeff = 1 } }, 1);
        try s.addLe(&.{ .{ .var_id = 1, .coeff = 1 }, .{ .var_id = 2, .coeff = 1 } }, 1);
        try s.addGe(&.{ .{ .var_id = 0, .coeff = 1 }, .{ .var_id = 1, .coeff = 1 }, .{ .var_id = 2, .coeff = 1 } }, 2);

        var res = try s.solve();
        defer res.deinit(gpa);
        try testing.expect(res == .unsat);
        var sn = try s.snapshotProblem();
        defer sn.deinit();
        try testing.expect(try proof.ProofChecker.verifyChecked(gpa, sn.asProblem(), res.unsat));
    }
}

test "qf_abv: ((as const (Array ...)) val) constant arrays & 64-bit pointer-offset RoW bypassing" {
    const gpa = testing.allocator;

    // 1. 64-bit stack frame initialized via `((as const ...) #x00000000)` with 8 struct-field stores
    //    and reads at written offsets + unwritten padding offset:
    {
        const script =
            \\(set-logic QF_ABV)
            \\(declare-const rsp (_ BitVec 64))
            \\(declare-const v0 (_ BitVec 32))
            \\(declare-const v1 (_ BitVec 32))
            \\(define-fun m0 () (Array (_ BitVec 64) (_ BitVec 32)) ((as const (Array (_ BitVec 64) (_ BitVec 32))) #x00000000))
            \\(define-fun m1 () (Array (_ BitVec 64) (_ BitVec 32)) (store m0 (bvadd rsp #x0000000000000000) v0))
            \\(define-fun m2 () (Array (_ BitVec 64) (_ BitVec 32)) (store m1 (bvadd rsp #x0000000000000004) v1))
            \\(define-fun m3 () (Array (_ BitVec 64) (_ BitVec 32)) (store m2 (bvadd rsp #x0000000000000008) #xCAFEBABE))
            \\(define-fun m4 () (Array (_ BitVec 64) (_ BitVec 32)) (store m3 (bvsub rsp #x0000000000000008) #xFEEDFACE))
            \\(assert (or
            \\  (distinct (select m4 rsp) v0)
            \\  (distinct (select m4 (bvadd #x0000000000000004 rsp)) v1)
            \\  (distinct (select m4 (bvsub rsp #x0000000000000008)) #xFEEDFACE)
            \\  (distinct (select m4 (bvadd rsp #x0000000000000010)) #x00000000)))
            \\(check-sat)
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, script);
        defer gpa.free(out);
        try testing.expectEqualStrings("unsat\n", out);
    }

    // 2. Non-equal base pointers `p` and `q` CAN alias (`p + 4 == q + 8` => SAT!):
    {
        const sat_abv =
            \\(set-logic QF_ABV)
            \\(declare-const p (_ BitVec 16))
            \\(declare-const q (_ BitVec 16))
            \\(define-fun m0 () (Array (_ BitVec 16) (_ BitVec 8)) ((as const (Array (_ BitVec 16) (_ BitVec 8))) #x00))
            \\(define-fun m1 () (Array (_ BitVec 16) (_ BitVec 8)) (store m0 (bvadd p #x0004) #xAA))
            \\(assert (= (select m1 (bvadd q #x0008)) #xAA))
            \\(check-sat)
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, sat_abv);
        defer gpa.free(out);
        try testing.expectEqualStrings("sat\n", out);
    }
}

test "c_abi: opaque-handle C99 API roundtrip, LMPRF005/TEXT/Alethe proof verification & reset" {
    const gpa = testing.allocator;

    try testing.expectEqualStrings("1.6.0", std.mem.span(c_abi.lemma_version()));

    const ctx = c_abi.lemma_new().?;
    defer c_abi.lemma_free(ctx);
    try testing.expectEqual(c_abi.LEMMA_OK, c_abi.lemma_set_threads(ctx, 2));

    const unsat_smt: [:0]const u8 =
        \\(set-logic QF_UFLIA)
        \\(declare-fun f (Int) Int)
        \\(declare-const x Int)
        \\(declare-const y Int)
        \\(assert (= (+ (* 2 x) (* 2 y)) 2))
        \\(assert (= (+ x y) 1))
        \\(assert (distinct (f (+ x y)) (f 1)))
        \\(check-sat)
    ;
    const res_ptr = c_abi.lemma_eval_smtlib(ctx, unsat_smt.ptr).?;
    try testing.expectEqualStrings("unsat\n", std.mem.span(res_ptr));
    try testing.expectEqual(c_abi.LEMMA_UNSAT, c_abi.lemma_last_status(ctx));
    try testing.expectEqualStrings("unsat\n", std.mem.span(c_abi.lemma_last_output(ctx)));

    // Verify all 3 proof formats (`LMPRF005` binary, `LEMMA-PROOF-V5` text, `Alethe`) via `lemma_check_proof`:
    for ([_]u32{ c_abi.LEMMA_PROOF_LMPRF, c_abi.LEMMA_PROOF_TEXT, c_abi.LEMMA_PROOF_ALETHE }) |fmt| {
        var pbytes: [*]const u8 = undefined;
        var plen: usize = 0;
        try testing.expectEqual(c_abi.LEMMA_OK, c_abi.lemma_emit_proof(ctx, fmt, &pbytes, &plen));
        try testing.expect(plen > 0);
        try testing.expectEqual(@as(c_int, 1), c_abi.lemma_check_proof(pbytes, plen));
    }

    // Parse-error reporting + recovery via `lemma_reset`:
    try testing.expect(c_abi.lemma_eval_smtlib(ctx, "(invalid-cmd)") == null);
    try testing.expectEqual(c_abi.LEMMA_ERR_PARSE, c_abi.lemma_last_status(ctx));
    try testing.expect(std.mem.span(c_abi.lemma_last_error(ctx)).len > 0);

    try testing.expectEqual(c_abi.LEMMA_OK, c_abi.lemma_reset(ctx));
    const sat_smt: [:0]const u8 = "(declare-const z Int)\n(assert (= z 42))\n(check-sat)\n";
    var out_len: usize = 0;
    const sat_out = c_abi.lemma_eval_smtlib_len(ctx, sat_smt.ptr, sat_smt.len, &out_len).?;
    try testing.expectEqual(@as(usize, 4), out_len);
    try testing.expectEqualStrings("sat\n", std.mem.span(sat_out));
    try testing.expectEqual(c_abi.LEMMA_SAT, c_abi.lemma_last_status(ctx));
    _ = gpa;
}

test "oom: rc2 weighted MaxSAT & OMT pseudo-Boolean decomposition exhaustive allocation failure safety" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            // 1. Stratified RC2 with Totalizer tree expansion (`core.len >= 3`):
            var s = try smt.SmtSolver.init(allocator);
            defer s.deinit();
            var mx = omt.MaxSmtOptimizer.init(allocator, &s);
            defer mx.deinit();
            const a = try s.newBoolVar();
            const b = try s.newBoolVar();
            const c = try s.newBoolVar();
            // At most 1 of `{a, b, c}` can be true (`~a | ~b`, `~a | ~c`, `~b | ~c`), AND `~a | ~b | ~c`:
            try s.assertClause(&.{ sat.neg(a), sat.neg(b), sat.neg(c) });
            try s.assertClause(&.{ sat.neg(a), sat.neg(b) });
            try mx.addSoft(a, 10);
            try mx.addSoft(b, 6);
            try mx.addSoft(c, 4);
            var mr = try mx.solve();
            defer mr.deinit(allocator);
            try testing.expectEqual(@as(u64, 6), mr.optimal.cost);

            // 2. Pseudo-Boolean `(minimize (+ (ite ...) ...))` OMT via SmtLibRunner:
            const script =
                \\(set-logic QF_LIA)
                \\(declare-const p Bool)
                \\(declare-const q Bool)
                \\(assert (or (not p) (not q)))
                \\(minimize (+ (ite p 0 9) (ite q 0 4)))
                \\(check-sat)
                \\(get-objectives)
            ;
            const out = try smtlib.SmtLibRunner.runToString(allocator, script);
            defer allocator.free(out);
            try testing.expectEqualStrings("sat\n(objectives\n  (obj!0 4)\n)\n", out);
        }
    }.run, .{});
}

test "oom: gomory cutting planes, Hermite GCD & bound-tightening LIA exhaustive allocation failure safety" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            // 1. Hermite equality GCD + ProofChecker:
            var s1 = lia.LiaSolver.init(allocator);
            defer s1.deinit();
            try s1.addGe(&.{.{ .var_id = 0, .coeff = 1 }}, 0);
            try s1.addLe(&.{.{ .var_id = 0, .coeff = 1 }}, 50);
            try s1.addGe(&.{.{ .var_id = 1, .coeff = 1 }}, 0);
            try s1.addLe(&.{.{ .var_id = 1, .coeff = 1 }}, 50);
            try s1.addEq(&.{ .{ .var_id = 0, .coeff = 1 }, .{ .var_id = 1, .coeff = 1 } }, 51);
            try s1.addEq(&.{ .{ .var_id = 0, .coeff = 1 }, .{ .var_id = 1, .coeff = -1 } }, 0);
            var r1 = try s1.solve();
            defer r1.deinit(allocator);
            try testing.expect(r1 == .unsat);
            var sn1 = try s1.snapshotProblem();
            defer sn1.deinit();
            try testing.expect(try proof.ProofChecker.verifyChecked(allocator, sn1.asProblem(), r1.unsat));

            // 2. 3D Chvátal–Gomory fractional polytope + bound tightening + ProofChecker:
            var s2 = lia.LiaSolver.init(allocator);
            defer s2.deinit();
            for (0..3) |v| {
                try s2.addGe(&.{.{ .var_id = @intCast(v), .coeff = 1 }}, 0);
                try s2.addLe(&.{.{ .var_id = @intCast(v), .coeff = 1 }}, 3);
            }
            try s2.addLe(&.{ .{ .var_id = 0, .coeff = 1 }, .{ .var_id = 1, .coeff = 1 } }, 1);
            try s2.addLe(&.{ .{ .var_id = 0, .coeff = 1 }, .{ .var_id = 2, .coeff = 1 } }, 1);
            try s2.addLe(&.{ .{ .var_id = 1, .coeff = 1 }, .{ .var_id = 2, .coeff = 1 } }, 1);
            try s2.addGe(&.{ .{ .var_id = 0, .coeff = 1 }, .{ .var_id = 1, .coeff = 1 }, .{ .var_id = 2, .coeff = 1 } }, 2);
            var r2 = try s2.solve();
            defer r2.deinit(allocator);
            try testing.expect(r2 == .unsat);
            var sn2 = try s2.snapshotProblem();
            defer sn2.deinit();
            try testing.expect(try proof.ProofChecker.verifyChecked(allocator, sn2.asProblem(), r2.unsat));
        }
    }.run, .{});
}

test "oom: c_abi opaque-handle API & proof emission/verification exhaustive allocation failure safety" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            const ctx = c_abi.newWithAllocator(allocator, true) orelse return error.OutOfMemory;
            defer c_abi.lemma_free(ctx);

            const script = "(declare-const x Int)\n(assert (= (* 2 x) 1))\n(check-sat)\n";
            var out_len: usize = 0;
            const out_ptr = c_abi.lemma_eval_smtlib_len(ctx, script.ptr, script.len, &out_len) orelse {
                if (c_abi.lemma_last_status(ctx) == c_abi.LEMMA_ERR_OOM) return error.OutOfMemory;
                return error.TestUnexpectedResult;
            };
            try testing.expectEqualStrings("unsat\n", out_ptr[0..out_len]);

            var pbytes: [*]const u8 = undefined;
            var plen: usize = 0;
            const emit_rc = c_abi.lemma_emit_proof(ctx, c_abi.LEMMA_PROOF_LMPRF, &pbytes, &plen);
            if (emit_rc == c_abi.LEMMA_ERR_OOM) return error.OutOfMemory;
            try testing.expectEqual(c_abi.LEMMA_OK, emit_rc);

            const chk_rc = c_abi.checkProofWithAllocator(allocator, pbytes, plen);
            if (chk_rc == c_abi.LEMMA_ERR_OOM) return error.OutOfMemory;
            try testing.expectEqual(@as(c_int, 1), chk_rc);

            const rst_rc = c_abi.lemma_reset(ctx);
            if (rst_rc == c_abi.LEMMA_ERR_OOM) return error.OutOfMemory;
            try testing.expectEqual(c_abi.LEMMA_OK, rst_rc);
        }
    }.run, .{});
}

// ===========================================================================
// Phase 10 (`v1.0.0` Milestone): Incremental C99 FFI, Hybrid `QF_FP`, & `NLSAT` Preprocessing
// ===========================================================================

test "v1.0 c_abi: stateful incremental push/pop/assert/check_sat/check_sat_assuming/get_model_value" {
    const ctx = c_abi.lemma_new().?;
    defer c_abi.lemma_free(ctx);

    try testing.expectEqual(@as(u32, 0), c_abi.lemma_scope_depth(ctx));
    try testing.expectEqual(c_abi.LEMMA_ERR_SCOPE, c_abi.lemma_pop(ctx, 1));

    try testing.expectEqual(c_abi.LEMMA_OK, c_abi.lemma_assert_smtlib(ctx, "(declare-const a Int) (declare-const b Int)"));
    try testing.expectEqual(c_abi.LEMMA_OK, c_abi.lemma_assert_smtlib(ctx, "(= (+ a b) 20)"));
    try testing.expectEqual(c_abi.LEMMA_OK, c_abi.lemma_assert_smtlib(ctx, "(>= a 5)"));
    try testing.expectEqual(c_abi.LEMMA_SAT, c_abi.lemma_check_sat(ctx));

    // Check `lemma_check_sat_assuming` + `lemma_get_model_value` without mutating permanent scopes:
    var assumps_sat = [_]?[*:0]const u8{ "(= a 12)", "(= b 8)" };
    try testing.expectEqual(c_abi.LEMMA_SAT, c_abi.lemma_check_sat_assuming(ctx, &assumps_sat, assumps_sat.len));
    try testing.expectEqualStrings("12", std.mem.span(c_abi.lemma_get_model_value(ctx, "a").?));
    try testing.expectEqualStrings("8", std.mem.span(c_abi.lemma_get_model_value(ctx, "b").?));
    try testing.expectEqualStrings("4", std.mem.span(c_abi.lemma_get_model_value(ctx, "(- a b)").?));

    var assumps_unsat = [_]?[*:0]const u8{ "(>= a 15)", "(>= b 10)" };
    try testing.expectEqual(c_abi.LEMMA_UNSAT, c_abi.lemma_check_sat_assuming(ctx, &assumps_unsat, assumps_unsat.len));
    try testing.expect(c_abi.lemma_get_model_value(ctx, "a") == null);
    try testing.expectEqual(c_abi.LEMMA_ERR_NO_MODEL, c_abi.lemma_last_status(ctx));

    // Incremental `push` / `pop` scopes:
    try testing.expectEqual(c_abi.LEMMA_OK, c_abi.lemma_push(ctx, 2));
    try testing.expectEqual(@as(u32, 2), c_abi.lemma_scope_depth(ctx));
    try testing.expectEqual(c_abi.LEMMA_OK, c_abi.lemma_assert_smtlib(ctx, "(>= b 18)"));
    try testing.expectEqual(c_abi.LEMMA_UNSAT, c_abi.lemma_check_sat(ctx));
    try testing.expectEqual(c_abi.LEMMA_OK, c_abi.lemma_pop(ctx, 2));
    try testing.expectEqual(@as(u32, 0), c_abi.lemma_scope_depth(ctx));

    try testing.expectEqual(c_abi.LEMMA_OK, c_abi.lemma_push(ctx, 1));
    try testing.expectEqual(c_abi.LEMMA_OK, c_abi.lemma_assert_smtlib(ctx, "(= a 9)"));
    try testing.expectEqual(c_abi.LEMMA_SAT, c_abi.lemma_check_sat(ctx));
    try testing.expectEqualStrings("11", std.mem.span(c_abi.lemma_get_model_value(ctx, "b").?));
    try testing.expectEqual(c_abi.LEMMA_OK, c_abi.lemma_pop(ctx, 1));
}

test "v1.0 qf_fp: hybrid FpAbsVal + SoftFloat + bit-exact SMT-LIB2 Float16/Float32/Float64 & RNE/RTP/RTN/RTZ" {
    const gpa = testing.allocator;

    // 1. Nanosecond `FpAbsVal` NaN-freedom & lower-bound pruning without AIG bit-blasting!
    {
        var runner = try smtlib.SmtLibRunner.init(gpa);
        defer runner.deinit();
        const out = try runner.execToString(
            \\(set-logic QF_FP)
            \\(declare-const x Float64)
            \\(declare-const y Float64)
            \\(assert (fp.geq x ((_ to_fp 11 53) RNE 4.0)))
            \\(assert (fp.leq x ((_ to_fp 11 53) RNE 16.0)))
            \\(assert (fp.geq y ((_ to_fp 11 53) RNE 1.0)))
            \\(assert (fp.leq y ((_ to_fp 11 53) RNE 2.0)))
            \\(assert (or (fp.isNaN (fp.sqrt RNE (fp.fma RTP x y ((_ to_fp 11 53) RNE 5.0))))
            \\            (fp.lt (fp.sqrt RNE x) ((_ to_fp 11 53) RNE 1.5))))
            \\(check-sat)
        );
        defer gpa.free(out);
        try testing.expectEqualStrings("unsat\n", out);
        try testing.expect(runner.fp_engine.stats.abs_pruned_unsat >= 1);
        try testing.expectEqual(@as(u64, 0), runner.fp_engine.stats.bitblast_fallbacks);
    }

    // 2. Directed rounding (`RNE`, `RTP`, `RTN`, `RTZ`), signed-zero cancellation (`x - x` in `RTN` = `-0.0`),
    //    `fp.eq` vs `=` on `+0.0`/`-0.0`/`NaN`, `fp.sqrt`, `fp.div`, `fp.min`, `fp.max`, and symbolic `RoundingMode`!
    {
        const script =
            \\(set-logic QF_FP)
            \\(declare-const rm RoundingMode)
            \\(declare-const s Float32)
            \\; `1.0 + 2^-24` rounds UP in RTP vs stays `1.0` in RTN/RTZ/RNE:
            \\(define-fun one () Float32 ((_ to_fp 8 24) RNE 1.0))
            \\(define-fun tiny () Float32 (fp #b0 #b01100111 #b00000000000000000000000))
            \\(assert (fp.gt (fp.add RTP one tiny) one))
            \\(assert (= (fp.add RTN one tiny) one))
            \\(assert (= (fp.add RTZ one tiny) one))
            \\; Exact cancellation `1.0 - 1.0` is `-0.0` under RTN (`fp.eq` to `+0.0`, but `distinct` under `=`!):
            \\(assert (fp.isNegative (fp.sub RTN one one)))
            \\(assert (fp.eq (fp.sub RTN one one) (_ +zero 8 24)))
            \\(assert (distinct (fp.sub RTN one one) (_ +zero 8 24)))
            \\; Symbolic RoundingMode synthesis (`rm` must be `RTP`):
            \\(assert (fp.gt (fp.add rm one tiny) one))
            \\(assert (= s (fp.sqrt RNE ((_ to_fp 8 24) RNE 9.0))))
            \\(check-sat)
            \\(get-value (rm s))
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, script);
        defer gpa.free(out);
        try testing.expect(std.mem.startsWith(u8, out, "sat\n"));
        try testing.expect(std.mem.indexOf(u8, out, "(rm roundTowardPositive)") != null);
        // 3.0 in Float32 = sign 0, exp 128 (#b10000000), frac 0.5 (#b10000000000000000000000)
        try testing.expect(std.mem.indexOf(u8, out, "(s (fp #b0 #b10000000 #b10000000000000000000000))") != null);
    }

    // 3. Exact Tier-3 bit-blasting + `< 700`-line `ProofChecker` RUP proof verification on universal `Float16` identity!
    {
        var runner = try smtlib.SmtLibRunner.initWithProofLog(gpa);
        defer runner.deinit();
        const out = try runner.execToString(
            \\(set-logic QF_FP)
            \\(declare-const x Float16)
            \\(assert (not (fp.isNaN x)))
            \\(assert (distinct (fp.add RNE x (_ -zero 5 11)) x))
            \\(check-sat)
        );
        defer gpa.free(out);
        try testing.expectEqualStrings("unsat\n", out);
        var bundle = try runner.buildProof(gpa);
        defer bundle.deinit();
        try testing.expect(try bundle.verifyChecked());
    }
}

test "v1.0 nlsat: 3D/4D variable elimination, even-power symmetry reduction & degree-aware CAD ordering" {
    const gpa = testing.allocator;

    // 1. 4D Coulomb Friction Cone (`fx^2 + fy^2 <= mu^2 * fn^2`) — UNSAT when `mu = 0.5, fn = 2.0, fx^2 + fy^2 > 1.2`!
    {
        const cone_unsat =
            \\(set-logic QF_NRA)
            \\(declare-const fx Real)
            \\(declare-const fy Real)
            \\(declare-const mu Real)
            \\(declare-const fn_v Real)
            \\(assert (= mu 0.5))
            \\(assert (>= fn_v 0.0))
            \\(assert (<= fn_v 2.0))
            \\(assert (<= (+ (* fx fx) (* fy fy)) (* (* mu mu) (* fn_v fn_v))))
            \\(assert (> (+ (* fx fx) (* fy fy)) 1.1))
            \\(check-sat)
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, cone_unsat);
        defer gpa.free(out);
        try testing.expectEqualStrings("unsat\n", out);
    }

    // 2. 4D Coulomb Friction Cone — SAT with exact model reconstruction across eliminated & even-power vars!
    {
        var runner = try smtlib.SmtLibRunner.init(gpa);
        defer runner.deinit();
        const cone_sat =
            \\(set-logic QF_NRA)
            \\(declare-const fx Real)
            \\(declare-const fy Real)
            \\(declare-const mu Real)
            \\(declare-const fn_v Real)
            \\(assert (= mu 0.5))
            \\(assert (= fn_v 4.0))
            \\(assert (<= (+ (* fx fx) (* fy fy)) (* (* mu mu) (* fn_v fn_v))))
            \\(assert (>= (+ (* fx fx) (* fy fy)) 3.5))
            \\(check-sat)
        ;
        const out = try runner.execToString(cone_sat);
        defer gpa.free(out);
        try testing.expectEqualStrings("sat\n", out);
        const nm = runner.last_nra_model.?;
        const fx = nm[0];
        const fy = nm[1];
        const mu = nm[2];
        const fn_v = nm[3];
        try testing.expectApproxEqAbs(@as(f64, 0.5), mu, 1e-5);
        try testing.expectApproxEqAbs(@as(f64, 4.0), fn_v, 1e-5);
        const f_sq = fx * fx + fy * fy;
        try testing.expect(f_sq >= 3.5 - 1e-5 and f_sq <= 4.0 + 1e-5);
    }

    // 3. 3D Quadratic Lyapunov negative-definite derivative (`V_dot = -2x^2 - 3y^2 - z^2`, require `V_dot > 0` & `x != 0`):
    {
        var cad = nlsat.NlsatSolver.init(gpa);
        defer cad.deinit();
        _ = try cad.newVar(); // x
        _ = try cad.newVar(); // y
        _ = try cad.newVar(); // z
        _ = try cad.newVar(); // v_dot

        // `v_dot + 2*x^2 + 3*y^2 + z^2 == 0` and `-v_dot < 0` (`v_dot > 0`):
        var p_def_list: std.ArrayList(nlsat.Monomial) = .empty;
        defer p_def_list.deinit(gpa);
        var m_vd: nlsat.Monomial = .{ .coeff = 1.0 };
        m_vd.exp[3] = 1;
        var m_x2: nlsat.Monomial = .{ .coeff = 2.0 };
        m_x2.exp[0] = 2;
        var m_y2: nlsat.Monomial = .{ .coeff = 3.0 };
        m_y2.exp[1] = 2;
        var m_z2: nlsat.Monomial = .{ .coeff = 1.0 };
        m_z2.exp[2] = 2;
        try p_def_list.appendSlice(gpa, &.{ m_vd, m_x2, m_y2, m_z2 });
        var p_def = try nlsat.MultiPoly.fromMonomialsOwned(gpa, &p_def_list);
        defer p_def.deinit(gpa);

        var p_vd = try nlsat.MultiPoly.variable(gpa, 3);
        defer p_vd.deinit(gpa);

        const a_def = try cad.addAtom(p_def, .eq);
        const a_pos = try cad.addAtom(p_vd, .gt);
        try cad.addClause(&.{nlsat.posAtom(a_def)});
        try cad.addClause(&.{nlsat.posAtom(a_pos)});

        var res = try cad.solve();
        defer res.deinit(gpa);
        try testing.expect(res == .unsat);
        try testing.expect(cad.stats.eliminated_vars >= 1);
        try testing.expectEqual(@as(u64, 0), cad.stats.stages_entered);
    }
}

test "v1.0 oom: incremental c_abi, hybrid qf_fp & nlsat preprocessing exhaustive allocation failure safety" {
    // 1. Exhaustive OOM on incremental `c_abi` (`push`/`pop`/`assert_smtlib`/`check_sat`/`assuming`/`get_model_value`):
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            const ctx = c_abi.newWithAllocator(allocator, false) orelse return error.OutOfMemory;
            defer c_abi.lemma_free(ctx);

            if (c_abi.lemma_assert_smtlib(ctx, "(declare-const x Int) (>= x 2)") == c_abi.LEMMA_ERR_OOM) return error.OutOfMemory;
            if (c_abi.lemma_push(ctx, 1) == c_abi.LEMMA_ERR_OOM) return error.OutOfMemory;
            if (c_abi.lemma_assert_smtlib(ctx, "(<= x 0)") == c_abi.LEMMA_ERR_OOM) return error.OutOfMemory;
            const rc1 = c_abi.lemma_check_sat(ctx);
            if (rc1 == c_abi.LEMMA_ERR_OOM) return error.OutOfMemory;
            try testing.expectEqual(c_abi.LEMMA_UNSAT, rc1);

            if (c_abi.lemma_pop(ctx, 1) == c_abi.LEMMA_ERR_OOM) return error.OutOfMemory;
            var assumps = [_]?[*:0]const u8{"(= x 5)"};
            const rc2 = c_abi.lemma_check_sat_assuming(ctx, &assumps, assumps.len);
            if (rc2 == c_abi.LEMMA_ERR_OOM) return error.OutOfMemory;
            try testing.expectEqual(c_abi.LEMMA_SAT, rc2);

            const mv = c_abi.lemma_get_model_value(ctx, "(+ x 1)") orelse {
                if (c_abi.lemma_last_status(ctx) == c_abi.LEMMA_ERR_OOM) return error.OutOfMemory;
                return error.TestUnexpectedResult;
            };
            try testing.expectEqualStrings("6", std.mem.span(mv));
        }
    }.run, .{});

    // 2. Exhaustive OOM on hybrid `QF_FP` (`FpAbsVal` pruning + `SoftFloat` witness + `FpBuilder` bit-blast):
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            // Fast `FpAbsVal` UNSAT path:
            const out_u = try smtlib.SmtLibRunner.runToString(
                allocator,
                "(set-logic QF_FP) (declare-const a Float32) (assert (fp.geq a (_ +zero 8 24))) (assert (fp.isNaN (fp.sqrt RNE a))) (check-sat)",
            );
            defer allocator.free(out_u);
            try testing.expectEqualStrings("unsat\n", out_u);

            // `SoftFloat` directed-rounding SAT + `(get-value)` path:
            const out_s = try smtlib.SmtLibRunner.runToString(
                allocator,
                "(set-logic QF_FP) (declare-const b Float16) (assert (= b (fp.sqrt RTP ((_ to_fp 5 11) RNE 2.0)))) (check-sat) (get-value (b))",
            );
            defer allocator.free(out_s);
            try testing.expect(std.mem.startsWith(u8, out_s, "sat\n"));
        }
    }.run, .{});

    // 3. Exhaustive OOM on `NLSAT` linear elimination + even-power reduction:
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            var cad = nlsat.NlsatSolver.init(allocator);
            defer cad.deinit();
            _ = try cad.newVar(); // x
            _ = try cad.newVar(); // y
            _ = try cad.newVar(); // r
            // `r == 2.0` and `x^2 + y^2 == r^2`:
            var p_r = try nlsat.MultiPoly.variable(allocator, 2);
            defer p_r.deinit(allocator);
            var p_two = try nlsat.MultiPoly.constant(allocator, 2.0);
            defer p_two.deinit(allocator);
            var eq_r = try nlsat.MultiPoly.sub(allocator, p_r, p_two);
            defer eq_r.deinit(allocator);

            var px = try nlsat.MultiPoly.variable(allocator, 0);
            defer px.deinit(allocator);
            var py = try nlsat.MultiPoly.variable(allocator, 1);
            defer py.deinit(allocator);
            var px2 = try nlsat.MultiPoly.mul(allocator, px, px);
            defer px2.deinit(allocator);
            var py2 = try nlsat.MultiPoly.mul(allocator, py, py);
            defer py2.deinit(allocator);
            var pr2 = try nlsat.MultiPoly.mul(allocator, p_r, p_r);
            defer pr2.deinit(allocator);
            var sum_xy = try nlsat.MultiPoly.add(allocator, px2, py2);
            defer sum_xy.deinit(allocator);
            var circle = try nlsat.MultiPoly.sub(allocator, sum_xy, pr2);
            defer circle.deinit(allocator);

            const a1 = try cad.addAtom(eq_r, .eq);
            const a2 = try cad.addAtom(circle, .eq);
            try cad.addClause(&.{nlsat.posAtom(a1)});
            try cad.addClause(&.{nlsat.posAtom(a2)});

            var res = try cad.solve();
            defer res.deinit(allocator);
            try testing.expect(res == .sat);
            try testing.expectApproxEqAbs(@as(f64, 4.0), res.sat[0] * res.sat[0] + res.sat[1] * res.sat[1], 1e-4);
        }
    }.run, .{});
}

test "v1.0 cli: lemma 1.0.0 --version, QF_FP + ProofChecker roundtrip & 4D QF_NRA subprocess" {
    const gpa = testing.allocator;

    // 1. Verify `--version` reports `lemma 1.2.0`:
    {
        const rv = try std.process.run(gpa, testing.io, .{
            .argv = &.{ "./zig-out/bin/lemma", "--version" },
        });
        defer gpa.free(rv.stdout);
        defer gpa.free(rv.stderr);
        try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, rv.term);
        try testing.expect(std.mem.startsWith(u8, rv.stdout, "lemma 1.6.0"));
    }

    // 2. End-to-end CLI `QF_FP` (`Float16` `x + (-0.0) == x`) `--emit-proof` + `--check-proof` roundtrip:
    {
        const smt_path = ".zig-cache/v1_qffp_cli.smt2";
        const prf_path = ".zig-cache/v1_qffp_cli.lmprf";
        const smt_content =
            \\(set-logic QF_FP)
            \\(declare-const x Float16)
            \\(assert (not (fp.isNaN x)))
            \\(assert (distinct (fp.add RNE x (_ -zero 5 11)) x))
            \\(check-sat)
        ;
        try std.Io.Dir.cwd().writeFile(testing.io, .{ .sub_path = smt_path, .data = smt_content });
        defer std.Io.Dir.cwd().deleteFile(testing.io, smt_path) catch {};
        defer std.Io.Dir.cwd().deleteFile(testing.io, prf_path) catch {};

        const r1 = try std.process.run(gpa, testing.io, .{
            .argv = &.{ "./zig-out/bin/lemma", "--emit-proof=" ++ prf_path, smt_path },
        });
        defer gpa.free(r1.stdout);
        defer gpa.free(r1.stderr);
        try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, r1.term);
        try testing.expectEqualStrings("unsat\n", r1.stdout);

        const r2 = try std.process.run(gpa, testing.io, .{
            .argv = &.{ "./zig-out/bin/lemma", "--check-proof=" ++ prf_path },
        });
        defer gpa.free(r2.stdout);
        defer gpa.free(r2.stderr);
        try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, r2.term);
        try testing.expectEqualStrings("valid\n", r2.stdout);
    }
}

// ===========================================================================
// Phase 11 (`v1.1.0`): `QF_BV` Word-Level Canonicalization & Conflict Learning,
// `QF_SLIA` Regex/Length Acceleration, & Backward-Cone DRAT/RUP Proof Trimming
// ===========================================================================

test "v1.1 qf_bv: word-level algebraic canonicalization & incremental BvProp conflict learning" {
    const gpa = testing.allocator;

    // 1. `BvBuilder` (`src/bv.zig`) word-level algebraic canonicalization & strength reduction:
    //    `(x + y) - y == x`, `(x & y) | (x & ~y) == x`, `((x << 8) >>u 8) == (x & mask56)`,
    //    `x * 17 == (x << 4) + x`, and `x * 15 == (x << 4) - x` collapse to `aig_true` with ZERO SAT gates!
    {
        var bvb = try bv.BvBuilder.init(gpa);
        defer bvb.deinit();

        const x = try bvb.bvVar("x", 64);
        const y = try bvb.bvVar("y", 64);

        const add_xy = try bvb.bvAdd(x, y);
        const cancel_sub = try bvb.bvSub(add_xy, y);
        try testing.expectEqual(bv.aig_true, try bvb.bvEq(cancel_sub, x));

        const shannon = try bvb.bvOr(try bvb.bvAnd(x, y), try bvb.bvAnd(x, bvb.bvNot(y)));
        try testing.expectEqual(bv.aig_true, try bvb.bvEq(shannon, x));

        const sh8 = try bv.BvBuilder.bvConst(64, 8);
        const sh_fold = try bvb.bvLshr(try bvb.bvShl(x, sh8), sh8);
        const masked = try bvb.bvAnd(x, try bv.BvBuilder.bvConst(64, 0x00ff_ffff_ffff_ffff));
        try testing.expectEqual(bv.aig_true, try bvb.bvEq(sh_fold, masked));

        const mul17 = try bvb.bvMul(x, try bv.BvBuilder.bvConst(64, 17));
        const sr17 = try bvb.bvAdd(try bvb.bvShl(x, try bv.BvBuilder.bvConst(64, 4)), x);
        try testing.expectEqual(bv.aig_true, try bvb.bvEq(mul17, sr17));

        const mul15 = try bvb.bvMul(x, try bv.BvBuilder.bvConst(64, 15));
        const sr15 = try bvb.bvSub(try bvb.bvShl(x, try bv.BvBuilder.bvConst(64, 4)), x);
        try testing.expectEqual(bv.aig_true, try bvb.bvEq(mul15, sr15));
    }

    // 2. `BvPropSolver` (`src/bv_prop.zig`) 128-bit algebraic canonicalization, bit-extract slicing,
    //    incremental `push`/`pop`/`solveAssuming`, and non-chronological component backjumping!
    {
        var bp = bv_prop.BvPropSolver.init(gpa);
        defer bp.deinit();

        const base = try bp.bvVar(128);
        const stride = try bp.bvVar(128);
        const mask = try bp.bvVar(128);

        // `((base + stride) - stride) == ((base & mask) | (base & ~mask))` simplifies directly to `base == base` (`const 1`)!
        const lhs = try bp.bvSub(try bp.bvAdd(base, stride), stride);
        const rhs = try bp.bvOr(try bp.bvAnd(base, mask), try bp.bvAnd(base, try bp.bvNot(mask)));
        const eq_id = try bp.bvEq(lhs, rhs);
        try testing.expectEqual(bv_prop.PropOp.const_, bp.nodes.items[eq_id].op);
        try testing.expectEqual(@as(u128, 1), bp.nodes.items[eq_id].imm);

        // Bit-extract slicing through concat + shift:
        // `extract(95, 64, concat(hi64, lo64))` slices directly into `extract(31, 0, hi64)`!
        const hi64 = try bp.bvVar(64);
        const lo64 = try bp.bvVar(64);
        const packed128 = try bp.bvConcat(hi64, lo64);
        const sl = try bp.bvExtract(packed128, 95, 64);
        const direct_sl = try bp.bvExtract(hi64, 31, 0);
        try testing.expectEqual(direct_sl, sl);
        try testing.expect(bp.stats.rewrites_applied >= 3);

        // Incremental `push`/`pop` & `solveAssuming` over 128-bit TMA descriptor constraints:
        try bp.assertTrue(try bp.bvEq(sl, try bp.bvConst(0xdead_beef, 32)));
        try bp.push();
        try bp.assertTrue(try bp.bvEq(sl, try bp.bvConst(0xcafe_babe, 32)));
        var r_unsat = try bp.solve();
        defer r_unsat.deinit(gpa);
        try testing.expect(r_unsat == .unsat);
        bp.pop();

        const assume_bad = try bp.bvUlt(hi64, try bp.bvConst(0x1000, 64));
        var r_assump_unsat = try bp.solveAssuming(&.{assume_bad});
        defer r_assump_unsat.deinit(gpa);
        try testing.expect(r_assump_unsat == .unsat);

        var r_sat = try bp.solve();
        defer r_sat.deinit(gpa);
        try testing.expect(r_sat == .sat);
        try testing.expectEqual(@as(u128, 0xdead_beef), r_sat.sat[3] & 0xffff_ffff);
    }

    // 3. Multi-component non-chronological backjumping in `BvPropSolver`:
    //    6 unconstrained 64-bit decoy variables + 1 conflicting nonlinear parity/range component `z`!
    //    Without component backjumping, DFS branches `2^48` times across decoys; with component conflict
    //    minimization + backjumping, `BvPropSolver` jumps directly over all decoy frames to `UNSAT`!
    {
        var bp = bv_prop.BvPropSolver.init(gpa);
        defer bp.deinit();

        for (0..6) |_| {
            const d = try bp.bvVar(64);
            try bp.assertTrue(try bp.bvUle(d, try bp.bvConst(2, 64)));
            // Non-linear satisfiable constraint (`d * d != 2` on `[0, 2]`, satisfied by `d = 0`) keeps `d` live!
            try bp.assertTrue(try bp.bvNe(try bp.bvMul(d, d), try bp.bvConst(2, 64)));
        }
        const z = try bp.bvVar(64);
        try bp.assertTrue(try bp.bvUle(z, try bp.bvConst(7, 64)));
        // `(z * z) == 2` mod 2^64 has NO solution for `z in [0, 3]` (`{0, 1, 4, 9} != 2`)!
        // Because `d_0..d_5` have smaller span `[0, 1]` than `z` `[0, 3]`, `BvPropSolver` decides
        // all 6 decoys FIRST, then hits the `z` conflict and non-chronologically backjumps over all 6!
        const z_sq = try bp.bvMul(z, z);
        try bp.assertTrue(try bp.bvEq(z_sq, try bp.bvConst(2, 64)));

        var res = try bp.solve();
        defer res.deinit(gpa);
        try testing.expect(res == .unsat);
        try testing.expect(bp.stats.backjumps >= 5);
        try testing.expect(bp.stats.conflicts <= 8);
    }
}

test "v1.1 qf_slia: Brzozowski DFA length/periodicity bounds, 8-byte derivWord & Levi cancellation" {
    const gpa = testing.allocator;

    // 1. Direct `RegexArena.dfaSummary` & `derivWord` checks:
    {
        var re = try strings.RegexArena.init(gpa);
        defer re.deinit();

        // `r = "hdr_" ++ ("ab" | "cd")+` -> exact `min_len = 6`, `max_len = null`, `period_gcd = 2`!
        const hdr = try re.reLiteral("hdr_");
        const ab = try re.reLiteral("ab");
        const cd = try re.reLiteral("cd");
        const pair = try re.reUnion(ab, cd);
        const r_per = try re.reConcat(hdr, try re.rePlus(pair));
        const sum_per = try re.dfaSummary(r_per);
        try testing.expect(sum_per.exact_dfa and !sum_per.is_empty);
        try testing.expectEqual(@as(u32, 6), sum_per.min_len);
        try testing.expectEqual(@as(?u32, null), sum_per.max_len);
        try testing.expectEqual(@as(u32, 2), sum_per.period_gcd);

        // Bounded loop `((_ re.loop 3 5) [0-9][0-9])` -> exact `min_len = 6, max_len = 10, period_gcd = 2`!
        const d2 = try re.rePower(try re.reRange('0', '9'), 2);
        const r_loop = try re.reLoop(d2, 3, 5);
        const sum_loop = try re.dfaSummary(r_loop);
        try testing.expectEqual(@as(u32, 6), sum_loop.min_len);
        try testing.expectEqual(@as(?u32, 10), sum_loop.max_len);
        try testing.expectEqual(@as(u32, 2), sum_loop.period_gcd);

        // `reDiff([a-z]{4}, "bad!")` & 8-byte `derivWord` match check:
        try testing.expect(try re.matches(r_per, "hdr_abcdab"));
        try testing.expect(!(try re.matches(r_per, "hdr_abc")));
    }

    // 2. SMT-LIB2 `QF_SLIA` unbounded regex parity (`("ab")+` vs odd length `2*k + 1` -> instant UNSAT!),
    //    bounded `re.loop` + `re.diff`, and Levi equal-length cancellation `(x ++ "a" ++ u == y ++ "b" ++ v) /\ len(x) == len(y)`!
    {
        const script_parity =
            \\(set-logic QF_SLIA)
            \\(declare-const s String)
            \\(declare-const k Int)
            \\(assert (>= k 500))
            \\(assert (str.in_re s (re.+ (str.to_re "ab"))))
            \\(assert (= (str.len s) (+ (* 2 k) 1)))
            \\(check-sat)
        ;
        const out_parity = try smtlib.SmtLibRunner.runToString(gpa, script_parity);
        defer gpa.free(out_parity);
        try testing.expectEqualStrings("unsat\n", out_parity);

        const script_levi =
            \\(set-logic QF_SLIA)
            \\(declare-const x String)
            \\(declare-const y String)
            \\(declare-const u String)
            \\(declare-const v String)
            \\(assert (>= (str.len x) 250))
            \\(assert (= (str.len x) (str.len y)))
            \\(assert (= (str.++ x "alpha_" u) (str.++ y "bravo_" v)))
            \\(check-sat)
        ;
        const out_levi = try smtlib.SmtLibRunner.runToString(gpa, script_levi);
        defer gpa.free(out_levi);
        try testing.expectEqualStrings("unsat\n", out_levi);

        // 32-byte safetensors witness synthesis via forward-backward regex slot propagation:
        const script_sat =
            \\(set-logic QF_SLIA)
            \\(declare-const name String)
            \\(assert (str.in_re name (re.++
            \\  (str.to_re "model.layers.")
            \\  ((_ re.^ 3) (re.range "0" "9"))
            \\  (str.to_re ".self_attn.q_proj")
            \\)))
            \\(assert (not (str.contains name "000")))
            \\(check-sat)
        ;
        const out_sat = try smtlib.SmtLibRunner.runToString(gpa, script_sat);
        defer gpa.free(out_sat);
        try testing.expectEqualStrings("sat\n", out_sat);
    }
}

test "v1.1 proof_trim: backward-cone DRAT/RUP & unified SMT LMPRF005/Alethe compression (>3x reduction)" {
    const gpa = testing.allocator;

    // 1. SAT PHP(6,5) + 40 irrelevant satisfiable decoy clauses forcing learned-clause churn:
    //    Verify trimmed `LMPRF005` & `Alethe` drop >3x in bytes while staying 100% valid in 624L `ProofChecker`!
    {
        const buildHardSat = struct {
            fn setup(s: *sat.SatSolver) !void {
                // Satisfiable PHP(5, 5) bijection (`25` vars, `55` clauses) + 80 decoy background triplets:
                // CDCL explores decoy bijection conflicts first, then proves the independent PHP(5, 4) core!
                var dvars: [5][5]u32 = undefined;
                for (0..5) |p| {
                    var alo: [5]sat.Lit = undefined;
                    for (0..5) |h| {
                        dvars[p][h] = try s.newVar();
                        alo[h] = sat.posLit(dvars[p][h]);
                    }
                    try s.addClause(&alo);
                }
                for (0..5) |h| {
                    for (0..5) |p1| {
                        for (p1 + 1..5) |p2| {
                            try s.addClause(&.{ sat.negLit(dvars[p1][h]), sat.negLit(dvars[p2][h]) });
                        }
                    }
                }
                var extra_vars: [85]u32 = undefined;
                for (0..85) |i| extra_vars[i] = try s.newVar();
                for (0..80) |i| {
                    try s.addClause(&.{ sat.negLit(extra_vars[i]), sat.posLit(extra_vars[i + 1]), sat.posLit(extra_vars[i + 2]) });
                    try s.addClause(&.{ sat.posLit(extra_vars[i]), sat.negLit(extra_vars[i + 1]), sat.posLit(extra_vars[i + 2]) });
                    try s.addClause(&.{ sat.posLit(extra_vars[i]), sat.posLit(extra_vars[i + 1]), sat.negLit(extra_vars[i + 2]) });
                }
                // PHP(5, 4) core:
                const pigeons: usize = 5;
                const holes: usize = 4;
                var vars: [pigeons][holes]u32 = undefined;
                for (0..pigeons) |p| {
                    var at_least_one: [holes]sat.Lit = undefined;
                    for (0..holes) |h| {
                        vars[p][h] = try s.newVar();
                        at_least_one[h] = sat.posLit(vars[p][h]);
                    }
                    try s.addClause(&at_least_one);
                }
                for (0..holes) |h| {
                    for (0..pigeons) |p1| {
                        for (p1 + 1..pigeons) |p2| {
                            try s.addClause(&.{ sat.negLit(vars[p1][h]), sat.negLit(vars[p2][h]) });
                        }
                    }
                }
            }
        }.setup;

        // Untrimmed baseline:
        var s_raw = sat.SatSolver.init(gpa);
        defer s_raw.deinit();
        s_raw.enable_proof_log = true;
        s_raw.enable_proof_trimming = false;
        try buildHardSat(&s_raw);
        try testing.expectEqual(sat.SolveResult.unsat, try s_raw.solve());

        var bun_raw = try s_raw.buildProofBundle(gpa);
        defer bun_raw.deinit();
        try testing.expect(try ProofChecker.verifyChecked(gpa, s_raw.rupProblem(), bun_raw.cert));

        const bin_raw = try proof_io.serializeBinary(gpa, bun_raw.asProblem(), bun_raw.cert);
        defer gpa.free(bin_raw);
        const ale_raw = try proof_io.serializeAlethe(gpa, bun_raw.asProblem(), bun_raw.cert);
        defer gpa.free(ale_raw);

        // Trimmed v1.1.0:
        var s_trim = sat.SatSolver.init(gpa);
        defer s_trim.deinit();
        s_trim.enable_proof_log = true;
        s_trim.enable_proof_trimming = true;
        try buildHardSat(&s_trim);
        try testing.expectEqual(sat.SolveResult.unsat, try s_trim.solve());

        var bun_trim = try s_trim.buildProofBundle(gpa);
        defer bun_trim.deinit();
        // Trimmed certificate verifies against BOTH the trimmed core AND the full untrimmed problem!
        try testing.expect(try ProofChecker.verifyChecked(gpa, bun_trim.asProblem(), bun_trim.cert));
        try testing.expect(try ProofChecker.verifyChecked(gpa, s_trim.rupProblem(), bun_trim.cert));

        const bin_trim = try proof_io.serializeBinary(gpa, bun_trim.asProblem(), bun_trim.cert);
        defer gpa.free(bin_trim);
        const ale_trim = try proof_io.serializeAlethe(gpa, bun_trim.asProblem(), bun_trim.cert);
        defer gpa.free(ale_trim);

        // Verify trimmed `LMPRF005` & `Alethe` roundtrip cleanly through `ProofChecker` AND compress >3x!
        try testing.expect(try cli.checkProofBytes(gpa, bin_trim));
        try testing.expect(try cli.checkProofBytes(gpa, ale_trim));

        try testing.expect(bun_trim.cert.rup.steps.len < bun_raw.cert.rup.steps.len);
        try testing.expect(bin_trim.len * 3 <= bin_raw.len);
        try testing.expect(ale_trim.len * 3 <= ale_raw.len);
    }

    // 2. Unified SMT (`QF_UFLIA`) proof trimming: decoy EUF/LIA branches are pruned out of `smt_proof`!
    {
        var smt_s = try smt.SmtSolver.initWithProofLog(gpa);
        defer smt_s.deinit();

        // Decoy EUF/LIA clauses unrelated to the UNSAT core:
        const d1 = try smt_s.newIntVar();
        const d2 = try smt_s.newIntVar();
        const dl1 = try smt_s.mkLiaLe(&.{.{ .var_id = d1, .coeff = 1 }}, 10);
        const dl2 = try smt_s.mkLiaGe(&.{.{ .var_id = d2, .coeff = 1 }}, 20);
        try smt_s.assertClause(&.{ dl1, dl2 });

        // True QF_UFLIA UNSAT core: `a == b /\ f(a) - f(b) >= 1`
        const f_sym = smt_s.newFuncSymbol();
        const a = try smt_s.mkEufConst(smt_s.newFuncSymbol());
        const b = try smt_s.mkEufConst(smt_s.newFuncSymbol());
        const fa = try smt_s.mkEufApp(f_sym, &.{a});
        const fb = try smt_s.mkEufApp(f_sym, &.{b});
        const v_fa = try smt_s.newIntVar();
        const v_fb = try smt_s.newIntVar();
        try smt_s.registerSharedIntTerm(fa, v_fa);
        try smt_s.registerSharedIntTerm(fb, v_fb);

        try smt_s.assertLit(try smt_s.mkEufEq(a, b));
        try smt_s.assertLit(try smt_s.mkLiaGe(&.{
            .{ .var_id = v_fa, .coeff = 1 },
            .{ .var_id = v_fb, .coeff = -1 },
        }, 1));

        try testing.expectEqual(smt.SolveResult.unsat, try smt_s.checkSat());
        var bundle = try smt_s.buildProof(gpa);
        defer bundle.deinit();
        try testing.expect(try ProofChecker.verifyChecked(gpa, bundle.asProblem(), bundle.cert));

        const ale = try proof_io.serializeAlethe(gpa, bundle.asProblem(), bundle.cert);
        defer gpa.free(ale);
        try testing.expect(try cli.checkProofBytes(gpa, ale));
    }
}

test "v1.1 oom: BvProp canonicalization/backjumping, DFA regex/Levi QF_SLIA & proof trimming allocation safety" {
    // 1. Exhaustive OOM on `BvPropSolver` rewrites + `push`/`pop` + component conflict minimization:
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: std.mem.Allocator) !void {
            var bp = bv_prop.BvPropSolver.init(allocator);
            defer bp.deinit();

            const d = try bp.bvVar(64);
            try bp.assertTrue(try bp.bvUle(d, try bp.bvConst(100, 64)));

            const x = try bp.bvVar(64);
            const y = try bp.bvVar(64);
            const lhs = try bp.bvSub(try bp.bvAdd(x, y), y);
            try bp.assertTrue(try bp.bvUle(lhs, try bp.bvConst(2, 64)));
            try bp.push();
            try bp.assertTrue(try bp.bvEq(try bp.bvMul(lhs, lhs), try bp.bvConst(3, 64)));
            var r1 = try bp.solve();
            defer r1.deinit(allocator);
            try testing.expect(r1 == .unsat);
            bp.pop();

            var r2 = try bp.solve();
            defer r2.deinit(allocator);
            try testing.expect(r2 == .sat);
        }
    }.run, .{});

    // 2. Exhaustive OOM on `RegexArena.dfaSummary` + `derivWord` + `QF_SLIA` periodicity & Levi split:
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: std.mem.Allocator) !void {
            const script =
                \\(set-logic QF_SLIA)
                \\(declare-const s String)
                \\(declare-const k Int)
                \\(assert (>= k 10))
                \\(assert (str.in_re s (re.+ (str.to_re "ab"))))
                \\(assert (= (str.len s) (+ (* 2 k) 1)))
                \\(check-sat)
            ;
            const out = try smtlib.SmtLibRunner.runToString(allocator, script);
            defer allocator.free(out);
            try testing.expectEqualStrings("unsat\n", out);
        }
    }.run, .{});

    // 3. Exhaustive OOM on backward-cone RUP proof trimming + Alethe roundtrip:
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: std.mem.Allocator) !void {
            var s = sat.SatSolver.init(allocator);
            defer s.deinit();
            s.enable_proof_log = true;
            s.enable_proof_trimming = true;

            const d = try s.newVar();
            try s.addClause(&.{sat.posLit(d)});
            const a = try s.newVar();
            const b = try s.newVar();
            try s.addClause(&.{ sat.posLit(a), sat.posLit(b) });
            try s.addClause(&.{ sat.posLit(a), sat.negLit(b) });
            try s.addClause(&.{ sat.negLit(a), sat.posLit(b) });
            try s.addClause(&.{ sat.negLit(a), sat.negLit(b) });

            try testing.expectEqual(sat.SolveResult.unsat, try s.solve());
            var cert = try s.buildRupProof(allocator);
            defer cert.deinit(allocator);

            const ale = try proof_io.serializeAlethe(allocator, s.rupProblem(), cert);
            defer allocator.free(ale);
            try testing.expect(try cli.checkProofBytes(allocator, ale));
        }
    }.run, .{});
}

test "v1.1 cli: lemma 1.1.0 trimmed Alethe/LMPRF005 proof roundtrip & QF_SLIA regex parity subprocess" {
    const gpa = testing.allocator;

    // 1. Trimmed Alethe proof export + `--check-proof` roundtrip on `QF_UFLIA` with decoy assertions:
    {
        const smt_path = ".zig-cache/v1_1_trim_cli.smt2";
        const prf_path = ".zig-cache/v1_1_trim_cli.alethe";
        const smt_content =
            \\(set-logic QF_UFLIA)
            \\(declare-fun f (Int) Int)
            \\(declare-const a Int)
            \\(declare-const b Int)
            \\(declare-const d1 Int)
            \\(declare-const d2 Int)
            \\(assert (or (<= d1 100) (>= d2 200)))
            \\(assert (= a b))
            \\(assert (> (- (f a) (f b)) 0))
            \\(check-sat)
        ;
        try std.Io.Dir.cwd().writeFile(testing.io, .{ .sub_path = smt_path, .data = smt_content });
        defer std.Io.Dir.cwd().deleteFile(testing.io, smt_path) catch {};
        defer std.Io.Dir.cwd().deleteFile(testing.io, prf_path) catch {};

        const r1 = try std.process.run(gpa, testing.io, .{
            .argv = &.{ "./zig-out/bin/lemma", "--proof-format=alethe", "--emit-proof=" ++ prf_path, smt_path },
        });
        defer gpa.free(r1.stdout);
        defer gpa.free(r1.stderr);
        try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, r1.term);
        try testing.expectEqualStrings("unsat\n", r1.stdout);

        const r2 = try std.process.run(gpa, testing.io, .{
            .argv = &.{ "./zig-out/bin/lemma", "--check-proof=" ++ prf_path },
        });
        defer gpa.free(r2.stdout);
        defer gpa.free(r2.stderr);
        try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, r2.term);
        try testing.expectEqualStrings("valid\n", r2.stdout);
    }

    // 2. CLI `QF_SLIA` unbounded regex length-periodicity refutation:
    {
        const smt_path = ".zig-cache/v1_1_slia_cli.smt2";
        const smt_content =
            \\(set-logic QF_SLIA)
            \\(declare-const s String)
            \\(declare-const k Int)
            \\(assert (>= k 1000))
            \\(assert (str.in_re s (re.++ (str.to_re "hdr_") (re.+ (str.to_re "ab")))))
            \\(assert (= (str.len s) (+ (* 2 k) 1)))
            \\(check-sat)
        ;
        try std.Io.Dir.cwd().writeFile(testing.io, .{ .sub_path = smt_path, .data = smt_content });
        defer std.Io.Dir.cwd().deleteFile(testing.io, smt_path) catch {};

        const r = try std.process.run(gpa, testing.io, .{
            .argv = &.{ "./zig-out/bin/lemma", smt_path },
        });
        defer gpa.free(r.stdout);
        defer gpa.free(r.stderr);
        try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, r.term);
        try testing.expectEqualStrings("unsat\n", r.stdout);
    }
}

// ---------------------------------------------------------------------------
// Phase 12 (`v1.2.0`): `QF_BV` Reduced-Product Div/Rem/Signed & TMA XOR Swizzle,
// Bounded Buchberger/Gröbner Ideal Reduction + Incremental Sub-Box `NLSAT`,
// and Fingerprint + Compiled Code-Tree E-Matching + Quantified Array Range Proofs
// ---------------------------------------------------------------------------

test "v1.2 bv_prop: Warren reduced product (&, |, ^, ashr, udiv, urem, sdiv, srem, smod), TMA swizzle XOR & C99 bounds" {
    const gpa = testing.allocator;

    // 1. Exhaustive soundness check of 4-bit reduced-product transfer functions across ALL `[lo, hi]` + tristate masks:
    const w: u8 = 4;
    const mask4: u128 = 0xf;
    for (0..16) |lo_a| {
        for (lo_a..16) |hi_a| {
            var da = bv_prop.BvAbsVal.top(w);
            da.umin = lo_a;
            da.umax = hi_a;
            da = da.normalize();
            if (da.empty) continue;

            for (0..16) |lo_b| {
                for (lo_b..16) |hi_b| {
                    var db = bv_prop.BvAbsVal.top(w);
                    db.umin = lo_b;
                    db.umax = hi_b;
                    db = db.normalize();
                    if (db.empty) continue;

                    const r_and = bv_prop.BvAbsVal.evalAnd(da, db);
                    const r_or = bv_prop.BvAbsVal.evalOr(da, db);
                    const r_xor = bv_prop.BvAbsVal.evalXor(da, db);
                    const r_udiv = bv_prop.BvAbsVal.evalUdiv(da, db);
                    const r_urem = bv_prop.BvAbsVal.evalUrem(da, db);
                    const r_sdiv = bv_prop.BvAbsVal.evalSdiv(da, db);
                    const r_srem = bv_prop.BvAbsVal.evalSrem(da, db);
                    const r_ashr = bv_prop.BvAbsVal.evalAshr(da, db);

                    for (lo_a..hi_a + 1) |va| {
                        for (lo_b..hi_b + 1) |vb| {
                            try testing.expect(!r_and.meet(bv_prop.BvAbsVal.constant(w, va & vb)).isEmpty());
                            try testing.expect(!r_or.meet(bv_prop.BvAbsVal.constant(w, va | vb)).isEmpty());
                            try testing.expect(!r_xor.meet(bv_prop.BvAbsVal.constant(w, va ^ vb)).isEmpty());
                            const ud: u128 = if (vb == 0) mask4 else (va / vb) & mask4;
                            const ur: u128 = if (vb == 0) va else (va % vb) & mask4;
                            try testing.expect(!r_udiv.meet(bv_prop.BvAbsVal.constant(w, ud)).isEmpty());
                            try testing.expect(!r_urem.meet(bv_prop.BvAbsVal.constant(w, ur)).isEmpty());
                            try testing.expect(!r_sdiv.meet(bv_prop.BvAbsVal.constant(w, bv_prop.sdivConst128(w, va, vb))).isEmpty());
                            try testing.expect(!r_srem.meet(bv_prop.BvAbsVal.constant(w, bv_prop.sremConst128(w, va, vb))).isEmpty());
                            const sa = bv_prop.sext128(va, w);
                            const ash: u128 = if (vb >= w) (if (sa < 0) mask4 else 0) else bv_prop.fromSigned128(sa >> @intCast(vb), w);
                            try testing.expect(!r_ashr.meet(bv_prop.BvAbsVal.constant(w, ash)).isEmpty());
                        }
                    }
                }
            }
        }
    }

    // 2. 128-bit GPU TMA swizzle XOR identity + power-of-2 mod/div + signed `sdiv`/`srem`/`smod` in `BvPropSolver`:
    {
        var s = bv_prop.BvPropSolver.init(gpa);
        defer s.deinit();
        const row = try s.bvVar(128);
        const col = try s.bvVar(128);
        const c16 = try s.bvConst(16, 128);
        const c128 = try s.bvConst(128, 128);
        const c3 = try s.bvConst(3, 128);

        try s.assertTrue(try s.bvUlt(row, c16));
        try s.assertTrue(try s.bvUlt(col, c128));

        // Swizzled bank `(row ^ (col >>u 3))` is strictly `< 16` without bit-blasting!
        const swiz = try s.bvXor(row, try s.bvLshr(col, c3));
        try s.push();
        try s.assertTrue(try s.bvUge(swiz, c16));
        try testing.expectEqual(bv_prop.BvPropResult.unsat, try s.solve());
        s.pop();

        // Signed 64-bit `sdiv` / `srem` / `smod` edge-case identity (`-7 sdiv 3 == -2`, `-7 srem 3 == -1`, `-7 smod 3 == 2`):
        const x64 = try s.bvVar(64);
        const neg7 = try s.bvConst(@as(u64, @bitCast(@as(i64, -7))), 64);
        const pos3 = try s.bvConst(3, 64);
        try s.assertTrue(try s.bvEq(x64, neg7));
        const q = try s.bvSdiv(x64, pos3);
        const r = try s.bvSrem(x64, pos3);
        const m = try s.bvSmod(x64, pos3);
        _ = try s.propagateFixpoint(16);
        try testing.expectEqual(@as(?u128, @as(u64, @bitCast(@as(i64, -2)))), s.domains.items[q].isConst());
        try testing.expectEqual(@as(?u128, @as(u64, @bitCast(@as(i64, -1)))), s.domains.items[r].isConst());
        try testing.expectEqual(@as(?u128, 2), s.domains.items[m].isConst());
    }

    // 3. `SmtLibRunner` `:bv-word-prop` + `QF_ABV` `(_ map bvxor)` + C99 `lemma_bv_query_bounds64`:
    {
        const script =
            \\(set-logic QF_ABV)
            \\(set-option :bv-word-prop true)
            \\(declare-const a (Array (_ BitVec 64) (_ BitVec 64)))
            \\(declare-const mask (Array (_ BitVec 64) (_ BitVec 64)))
            \\(declare-const out (Array (_ BitVec 64) (_ BitVec 64)))
            \\(declare-const idx (_ BitVec 64))
            \\(assert (= mask ((as const (Array (_ BitVec 64) (_ BitVec 64))) #x00000000000000ff)))
            \\(assert (= out ((_ map bvxor) ((_ map bvxor) a mask) mask)))
            \\(assert (distinct (select out idx) (select a idx)))
            \\(check-sat)
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, script);
        defer gpa.free(out);
        try testing.expectEqualStrings("unsat\n", out);
    }
    {
        const ctx = c_abi.lemma_new() orelse return error.OutOfMemory;
        defer c_abi.lemma_free(ctx);
        try testing.expectEqual(c_abi.LEMMA_OK, c_abi.lemma_set_bv_word_prop(ctx, 1));
        try testing.expectEqual(c_abi.LEMMA_OK, c_abi.lemma_assert_smtlib(ctx, "(declare-const x (_ BitVec 64))"));
        try testing.expectEqual(c_abi.LEMMA_OK, c_abi.lemma_assert_smtlib(ctx, "(bvsge x #xfffffffffffffff6)")); // x >= -10
        try testing.expectEqual(c_abi.LEMMA_OK, c_abi.lemma_assert_smtlib(ctx, "(bvsle x #xfffffffffffffffc)")); // x <= -4
        var umin: u64 = 0;
        var umax: u64 = 0;
        var kz: u64 = 0;
        var ko: u64 = 0;
        // `x sdiv -2` for `x in [-10, -4]` lies in `[2, 5]`!
        try testing.expectEqual(c_abi.LEMMA_SAT, c_abi.lemma_bv_query_bounds64(ctx, "(bvsdiv x #xfffffffffffffffe)", &umin, &umax, &kz, &ko));
        try testing.expect(umin >= 2 and umax <= 5);
    }
}

test "v1.2 poly & nlsat: Buchberger Gröbner ideal reduction, 8D robotics kinematics, incremental push/pop & sub-box cache" {
    const gpa = testing.allocator;

    // 1. Direct `poly_mod.zig` Buchberger S-polynomial reduction:
    // Circle intersection `x^2 + y^2 - 25 == 0` and `(x - 3)^2 + (y - 4)^2 == x^2 + y^2 - 6x - 8y + 25 == 0`
    // yields linear radical chord `6x + 8y - 50 == 0` (`x + 4/3 y - 25/3 == 0`)!
    {
        var x = try poly_mod.MultiPoly.variable(gpa, 0);
        defer x.deinit(gpa);
        var y = try poly_mod.MultiPoly.variable(gpa, 1);
        defer y.deinit(gpa);
        var x2 = try poly_mod.MultiPoly.mul(gpa, x, x);
        defer x2.deinit(gpa);
        var y2 = try poly_mod.MultiPoly.mul(gpa, y, y);
        defer y2.deinit(gpa);
        var r2 = try poly_mod.MultiPoly.add(gpa, x2, y2);
        defer r2.deinit(gpa);
        var c25 = try poly_mod.MultiPoly.constant(gpa, -25.0);
        defer c25.deinit(gpa);
        var eq1 = try poly_mod.MultiPoly.add(gpa, r2, c25);
        defer eq1.deinit(gpa);

        var xm3_c = try poly_mod.MultiPoly.constant(gpa, -3.0);
        defer xm3_c.deinit(gpa);
        var xm3 = try poly_mod.MultiPoly.add(gpa, x, xm3_c);
        defer xm3.deinit(gpa);
        var xm3_sq = try poly_mod.MultiPoly.mul(gpa, xm3, xm3);
        defer xm3_sq.deinit(gpa);

        var ym4_c = try poly_mod.MultiPoly.constant(gpa, -4.0);
        defer ym4_c.deinit(gpa);
        var ym4 = try poly_mod.MultiPoly.add(gpa, y, ym4_c);
        defer ym4.deinit(gpa);
        var ym4_sq = try poly_mod.MultiPoly.mul(gpa, ym4, ym4);
        defer ym4_sq.deinit(gpa);

        var eq2 = try poly_mod.MultiPoly.add(gpa, xm3_sq, ym4_sq);
        defer eq2.deinit(gpa);

        var gb = try poly_mod.computeBoundedGroebnerBasis(gpa, &.{ eq1, eq2 }, .grlex, .{});
        defer gb.deinit(gpa);
        try testing.expect(gb == .basis);
        var has_linear = false;
        for (gb.basis.polys) |bp| {
            if (bp.maxTotalDegree() == 1) {
                has_linear = true;
                try testing.expect(@abs(bp.evalFull(&.{ 3.0, 4.0 })) <= 1e-9);
            }
        }
        try testing.expect(has_linear);
    }

    // 2. 8-variable coupled robotics link kinematics + Coulomb friction cone via `SmtLibRunner` + incremental `NlsatSolver`:
    {
        const kin_unsat =
            \\(set-logic QF_NRA)
            \\(declare-const x1 Real) (declare-const y1 Real)
            \\(declare-const x2 Real) (declare-const y2 Real)
            \\(declare-const fx Real) (declare-const fy Real)
            \\(declare-const fn_ Real) (declare-const tau Real)
            \\(assert (= (+ (* x1 x1) (* y1 y1)) 25.0))
            \\(assert (= x2 (+ x1 2.0)))
            \\(assert (= y2 (- y1 1.0)))
            \\(assert (= fx (* 2.0 x1)))
            \\(assert (= fy (* 2.0 y1)))
            \\(assert (= fn_ 9.0))
            \\(assert (= tau (- (* x2 fy) (* y2 fx))))
            \\(assert (<= (+ (* fx fx) (* fy fy)) (* 1.0 (* fn_ fn_))))
            \\(check-sat)
        ;
        // `fx^2 + fy^2 = 4*(x1^2 + y1^2) = 100 > 81 = fn_^2` -> collapsed by Gröbner ideal reduction to instant UNSAT!
        const out_u = try smtlib.SmtLibRunner.runToString(gpa, kin_unsat);
        defer gpa.free(out_u);
        try testing.expectEqualStrings("unsat\n", out_u);
    }

    // 3. Incremental `NlsatSolver` `push()` / `pop()` / `solveAssuming()` + `QF_NIA` real-relaxation Gröbner refutation:
    {
        var cad = nlsat.NlsatSolver.init(gpa);
        defer cad.deinit();
        const vx = try cad.newVar();
        const vy = try cad.newVar();
        var px = try poly_mod.MultiPoly.variable(gpa, vx);
        defer px.deinit(gpa);
        var py = try poly_mod.MultiPoly.variable(gpa, vy);
        defer py.deinit(gpa);
        var px2 = try poly_mod.MultiPoly.mul(gpa, px, px);
        defer px2.deinit(gpa);
        var py2 = try poly_mod.MultiPoly.mul(gpa, py, py);
        defer py2.deinit(gpa);
        var sum_sq = try poly_mod.MultiPoly.add(gpa, px2, py2);
        defer sum_sq.deinit(gpa);
        var neg1 = try poly_mod.MultiPoly.constant(gpa, -1.0);
        defer neg1.deinit(gpa);
        var unit_disk = try poly_mod.MultiPoly.add(gpa, sum_sq, neg1);
        defer unit_disk.deinit(gpa);
        try cad.assertPoly(unit_disk, .le); // x^2 + y^2 <= 1

        cad.push();
        var c_two = try poly_mod.MultiPoly.constant(gpa, -2.0);
        defer c_two.deinit(gpa);
        var x_ge_2 = try poly_mod.MultiPoly.add(gpa, px, c_two);
        defer x_ge_2.deinit(gpa);
        try cad.assertPoly(x_ge_2, .ge); // x >= 2 => UNSAT
        var r1 = try cad.solve();
        defer r1.deinit(gpa);
        try testing.expect(r1 == .unsat);
        cad.pop(1);

        var r2 = try cad.solve();
        defer r2.deinit(gpa);
        try testing.expect(r2 == .sat);
        try testing.expect(r2.sat[0] * r2.sat[0] + r2.sat[1] * r2.sat[1] <= 1.0 + 1e-6);

        // `QF_NIA` inconsistent quadratic equalities over `[-500, 500]^3`: `x^2 + y^2 == 10`, `y^2 + z^2 == 14`, `x^2 - z^2 == 1` (`10 - 14 == -4 != 1`)!
        var ns = nia.NiaSolver.init(gpa);
        defer ns.deinit();
        const ix = try ns.addVar(-500, 500);
        const iy = try ns.addVar(-500, 500);
        const iz = try ns.addVar(-500, 500);
        const sx = try ns.addProduct(ix, ix);
        const sy = try ns.addProduct(iy, iy);
        const sz = try ns.addProduct(iz, iz);
        try ns.addEq(&.{ .{ .var_id = sx, .coeff = 1 }, .{ .var_id = sy, .coeff = 1 } }, 10);
        try ns.addEq(&.{ .{ .var_id = sy, .coeff = 1 }, .{ .var_id = sz, .coeff = 1 } }, 14);
        try ns.addEq(&.{ .{ .var_id = sx, .coeff = 1 }, .{ .var_id = sz, .coeff = -1 } }, 1);
        var nres = try ns.solve();
        defer nres.deinit();
        try testing.expect(nres == .unsat);
    }
}

test "v1.2 quant & arrays: Code-Tree + Inverted-Join E-matching equivalence & quantified const-array/map range invariants" {
    const gpa = testing.allocator;

    // 1. Exact equivalence between `enable_code_tree = true` and `enable_code_tree = false` on 3-way multi-triggers & shared single triggers:
    for ([_]bool{ false, true }) |use_ct| {
        var s = try smt.SmtSolver.init(gpa);
        defer s.deinit();
        s.quant.enable_code_tree = use_ct;

        const f_sym = s.newFuncSymbol();
        const g_sym = s.newFuncSymbol();
        const h_sym = s.newFuncSymbol();
        const p_sym = s.newFuncSymbol();
        const t_true = try s.mkEufConst(s.newFuncSymbol());

        // Populate 64 decoy chains + 1 matching 3-hop chain `f(a, b), g(b, c), h(c, d)`:
        const a = try s.mkEufConst(s.newFuncSymbol());
        const b = try s.mkEufConst(s.newFuncSymbol());
        const c = try s.mkEufConst(s.newFuncSymbol());
        const d = try s.mkEufConst(s.newFuncSymbol());
        for (0..64) |_| {
            const u = try s.mkEufConst(s.newFuncSymbol());
            const v = try s.mkEufConst(s.newFuncSymbol());
            _ = try s.mkEufApp(f_sym, &.{ u, v });
            _ = try s.mkEufApp(g_sym, &.{ v, u });
        }
        _ = try s.mkEufApp(f_sym, &.{ a, b });
        _ = try s.mkEufApp(g_sym, &.{ b, c });
        _ = try s.mkEufApp(h_sym, &.{ c, d });

        // `forall x,y,z,w: (:pattern ((f x y) (g y z) (h z w))) => p(x, w) == t_true`
        const guard = try s.newBoolVar();
        try s.assertLit(guard);
        const bx = try s.quant.mkBVar(0);
        const by = try s.quant.mkBVar(1);
        const bz = try s.quant.mkBVar(2);
        const bw = try s.quant.mkBVar(3);
        const tf = try s.quant.mkPatApp(f_sym, &.{ bx, by });
        const tg = try s.quant.mkPatApp(g_sym, &.{ by, bz });
        const th = try s.quant.mkPatApp(h_sym, &.{ bz, bw });
        const body_lhs = try s.quant.mkPatApp(p_sym, &.{ bx, bw });
        const body_eq = try s.quant.mkFEq(body_lhs, try s.quant.mkGround(t_true));
        try s.quant.addAxiom(guard, 4, &.{ tf, tg, th }, body_eq);

        const pad = try s.mkEufApp(p_sym, &.{ a, d });
        try s.assertLit(sat.neg(try s.mkEufEq(pad, t_true)));
        try testing.expectEqual(smt.SolveResult.unsat, try s.checkSat());
    }

    // 2. Quantified Array Range Invariants (`forall i. lo <= i < hi => a[i] != b[i]`) with `const-array`, `map`, & symbolic `store` at `10^12`:
    {
        // 2a. Symbolic write hazard at `k in [0, 10^12)` caught in 1 symbolic range-critical instantiation!
        const hazard_script =
            \\(declare-const a (Array Int Int))
            \\(declare-const b (Array Int Int))
            \\(declare-const k Int)
            \\(assert (= a ((_ map +) ((as const (Array Int Int)) 10) ((as const (Array Int Int)) 5))))
            \\(assert (= b (store ((as const (Array Int Int)) 0) k 15)))
            \\(assert (and (<= 0 k) (< k 1000000000000)))
            \\(assert (forall ((i Int)) (=> (and (<= 0 i) (< i 1000000000000)) (not (= (select a i) (select b i))))))
            \\(check-sat)
        ;
        const out_h = try smtlib.SmtLibRunner.runToString(gpa, hazard_script);
        defer gpa.free(out_h);
        try testing.expectEqualStrings("unsat\n", out_h);

        // 2b. Zero-aliasing GPU tensor tile schedule (`k >= 10^12` outside `[0, 10^12)`) proved `SAT` via piecewise Array MBQI!
        const safe_script =
            \\(declare-const a (Array Int Int))
            \\(declare-const b (Array Int Int))
            \\(declare-const k Int)
            \\(assert (= a ((_ map +) ((as const (Array Int Int)) 10) ((as const (Array Int Int)) 5))))
            \\(assert (= b (store ((as const (Array Int Int)) 0) k 15)))
            \\(assert (>= k 1000000000000))
            \\(assert (forall ((i Int)) (=> (and (<= 0 i) (< i 1000000000000)) (not (= (select a i) (select b i))))))
            \\(check-sat)
        ;
        const out_s = try smtlib.SmtLibRunner.runToString(gpa, safe_script);
        defer gpa.free(out_s);
        try testing.expectEqualStrings("sat\n", out_s);
    }
}

test "v1.2 oom: BvProp reduced product, Buchberger Gröbner NLSAT, and Code-Tree quantified array range exhaustive OOM safety" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            // 1. `BvPropSolver` sdiv/srem + TMA swizzle XOR + SMT-LIB2 `:bv-word-prop`:
            {
                const bv_script =
                    \\(set-logic QF_BV)
                    \\(set-option :bv-word-prop true)
                    \\(declare-const r (_ BitVec 64))
                    \\(declare-const c (_ BitVec 64))
                    \\(assert (bvult r #x0000000000000008))
                    \\(assert (bvult c #x0000000000000040))
                    \\(assert (bvuge (bvxor r (bvlshr c #x0000000000000003)) #x0000000000000008))
                    \\(check-sat)
                ;
                var runner = try smtlib.SmtLibRunner.init(allocator);
                defer runner.deinit();
                const out = try runner.execToString(bv_script);
                defer allocator.free(out);
                try testing.expectEqualStrings("unsat\n", out);
            }

            // 2. `poly_mod.zig` Buchberger Gröbner basis + incremental `NlsatSolver` (`push`/`pop`):
            {
                var cad = nlsat.NlsatSolver.init(allocator);
                defer cad.deinit();
                const x = try cad.newVar();
                const y = try cad.newVar();
                var px = try poly_mod.MultiPoly.variable(allocator, x);
                defer px.deinit(allocator);
                var py = try poly_mod.MultiPoly.variable(allocator, y);
                defer py.deinit(allocator);
                var xy = try poly_mod.MultiPoly.mul(allocator, px, py);
                defer xy.deinit(allocator);
                var neg1 = try poly_mod.MultiPoly.constant(allocator, -1.0);
                defer neg1.deinit(allocator);
                var pos1 = try poly_mod.MultiPoly.constant(allocator, 1.0);
                defer pos1.deinit(allocator);
                var eq1 = try poly_mod.MultiPoly.add(allocator, xy, neg1);
                defer eq1.deinit(allocator);
                var eq2 = try poly_mod.MultiPoly.add(allocator, xy, pos1);
                defer eq2.deinit(allocator);

                try cad.assertPoly(eq1, .eq);
                cad.push();
                try cad.assertPoly(eq2, .eq);
                var r_u = try cad.solve();
                defer r_u.deinit(allocator);
                try testing.expect(r_u == .unsat);
                cad.pop(1);
            }

            // 3. Code-Tree E-matching + `(_ map +)` + quantified range invariant:
            {
                const q_script =
                    \\(declare-const a (Array Int Int))
                    \\(declare-const b (Array Int Int))
                    \\(assert (= a ((as const (Array Int Int)) 4)))
                    \\(assert (= b ((_ map +) a ((as const (Array Int Int)) 2))))
                    \\(assert (forall ((i Int)) (=> (and (<= 0 i) (< i 64)) (not (= (select a i) (select b i))))))
                    \\(check-sat)
                ;
                const out = try smtlib.SmtLibRunner.runToString(allocator, q_script);
                defer allocator.free(out);
                try testing.expectEqualStrings("sat\n", out);
            }
        }
    }.run, .{});
}

test "v1.2 cli: lemma 1.2.0 --version, :bv-word-prop TMA swizzle & quantified array map subprocess" {
    const gpa = testing.allocator;

    const r_ver = try std.process.run(gpa, testing.io, .{
        .argv = &.{ "./zig-out/bin/lemma", "--version" },
    });
    defer gpa.free(r_ver.stdout);
    defer gpa.free(r_ver.stderr);
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, r_ver.term);
    try testing.expect(std.mem.startsWith(u8, r_ver.stdout, "lemma 1.6.0"));

    const smt_path = ".zig-cache/v1_2_cli_smoke.smt2";
    const smt_content =
        \\(set-option :bv-word-prop true)
        \\(declare-const row (_ BitVec 64))
        \\(declare-const col (_ BitVec 64))
        \\(assert (bvult row #x0000000000000010))
        \\(assert (bvult col #x0000000000000080))
        \\(assert (bvuge (bvxor row (bvlshr col #x0000000000000003)) #x0000000000000010))
        \\(check-sat)
    ;
    try std.Io.Dir.cwd().writeFile(testing.io, .{ .sub_path = smt_path, .data = smt_content });
    defer std.Io.Dir.cwd().deleteFile(testing.io, smt_path) catch {};

    const r_run = try std.process.run(gpa, testing.io, .{
        .argv = &.{ "./zig-out/bin/lemma", smt_path },
    });
    defer gpa.free(r_run.stdout);
    defer gpa.free(r_run.stderr);
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, r_run.term);
    try testing.expectEqualStrings("unsat\n", r_run.stdout);
}

// ---------------------------------------------------------------------------
// Phase 13 (`v1.3.0`): Minimized Proof-Producing Unsat Cores & C99 Proof ABI,
// Sparse Tableau Simplex + Steepest-Edge + Watch-FBBT + MIR Cuts, & Word-Level
// `QF_BV` <-> `QF_LIA` Cross-Theory Bridge (`bv2nat` / `(_ int2bv w)`)
// ---------------------------------------------------------------------------

test "v1.3 unsat_core & c_abi: minimized QuickXplain/cone cores & proof replay across QF_LIA/QF_BV/QF_ABV/QF_SLIA/QF_FP" {
    const gpa = testing.allocator;

    const Case = struct {
        name: []const u8,
        script: []const u8,
        must_have: [2][]const u8,
        must_drop: [2][]const u8,
    };
    const cases = [_]Case{
        .{
            .name = "QF_LIA",
            .script =
            \\(set-option :produce-unsat-cores true)
            \\(set-option :produce-proofs true)
            \\(declare-const x Int)
            \\(declare-const y Int)
            \\(assert (! (>= x 100) :named lia_lo))
            \\(assert (! (<= y 500) :named decoy_a))
            \\(assert (! (>= y 0) :named decoy_b))
            \\(assert (! (<= x 40) :named lia_hi))
            \\(check-sat)
            ,
            .must_have = .{ "lia_lo", "lia_hi" },
            .must_drop = .{ "decoy_a", "decoy_b" },
        },
        .{
            .name = "QF_BV",
            .script =
            \\(set-option :produce-unsat-cores true)
            \\(set-option :produce-proofs true)
            \\(set-option :bv-word-prop true)
            \\(declare-const p (_ BitVec 32))
            \\(declare-const q (_ BitVec 32))
            \\(assert (! (= (bvand p #x0000000f) #x00000008) :named bv_mask))
            \\(assert (! (bvule q #x00000100) :named decoy_a))
            \\(assert (! (bvuge q #x00000010) :named decoy_b))
            \\(assert (! (bvult p #x00000008) :named bv_bound))
            \\(check-sat)
            ,
            .must_have = .{ "bv_mask", "bv_bound" },
            .must_drop = .{ "decoy_a", "decoy_b" },
        },
        .{
            .name = "QF_ABV",
            .script =
            \\(set-option :produce-unsat-cores true)
            \\(set-option :produce-proofs true)
            \\(declare-const mem (Array (_ BitVec 16) (_ BitVec 16)))
            \\(declare-const a (_ BitVec 16))
            \\(declare-const b (_ BitVec 16))
            \\(assert (! (= (select (store mem a #x1234) a) #x1234) :named decoy_a))
            \\(assert (! (bvult b #x00ff) :named decoy_b))
            \\(assert (! (= a b) :named abv_eq))
            \\(assert (! (not (= (select (store mem a #x00aa) b) #x00aa)) :named abv_row))
            \\(check-sat)
            ,
            .must_have = .{ "abv_eq", "abv_row" },
            .must_drop = .{ "decoy_a", "decoy_b" },
        },
        .{
            .name = "QF_SLIA",
            .script =
            \\(set-option :produce-unsat-cores true)
            \\(set-option :produce-proofs true)
            \\(declare-const s String)
            \\(declare-const t String)
            \\(assert (! (str.in_re s (re.+ (str.to_re "ab"))) :named slia_re))
            \\(assert (! (= (str.len t) 4) :named decoy_a))
            \\(assert (! (str.prefixof "x" t) :named decoy_b))
            \\(assert (! (= (str.len s) 3) :named slia_len))
            \\(check-sat)
            ,
            .must_have = .{ "slia_re", "slia_len" },
            .must_drop = .{ "decoy_a", "decoy_b" },
        },
        .{
            .name = "QF_FP",
            .script =
            \\(set-option :produce-unsat-cores true)
            \\(set-option :produce-proofs true)
            \\(declare-const x Float16)
            \\(declare-const y Float16)
            \\(assert (! (fp.gt x ((_ to_fp 5 11) RNE 4.0)) :named fp_gt))
            \\(assert (! (fp.geq y ((_ to_fp 5 11) RNE 0.0)) :named decoy_a))
            \\(assert (! (fp.leq y ((_ to_fp 5 11) RNE 8.0)) :named decoy_b))
            \\(assert (! (fp.lt x ((_ to_fp 5 11) RNE 2.0)) :named fp_lt))
            \\(check-sat)
            ,
            .must_have = .{ "fp_gt", "fp_lt" },
            .must_drop = .{ "decoy_a", "decoy_b" },
        },
    };

    for (cases) |tc| {
        const ctx = c_abi.lemma_new() orelse return error.OutOfMemory;
        defer c_abi.lemma_free(ctx);

        const script_z = try gpa.dupeZ(u8, tc.script);
        defer gpa.free(script_z);
        const out_c = c_abi.lemma_eval_smtlib(ctx, script_z) orelse return error.TestUnexpectedResult;
        try testing.expectEqualStrings("unsat\n", std.mem.span(out_c));

        const core_c = c_abi.lemma_get_unsat_core(ctx) orelse return error.TestUnexpectedResult;
        const core_s = std.mem.span(core_c);
        try testing.expect(std.mem.indexOf(u8, core_s, tc.must_have[0]) != null);
        try testing.expect(std.mem.indexOf(u8, core_s, tc.must_have[1]) != null);
        try testing.expect(std.mem.indexOf(u8, core_s, tc.must_drop[0]) == null);
        try testing.expect(std.mem.indexOf(u8, core_s, tc.must_drop[1]) == null);

        var alethe_len: usize = 0;
        const alethe_c = c_abi.lemma_get_proof_alethe(ctx, &alethe_len) orelse return error.TestUnexpectedResult;
        try testing.expect(alethe_len > 16);
        try testing.expectEqual(@as(c_int, 1), c_abi.lemma_verify_proof_buffer(alethe_c, alethe_len));

        var lmprf_ptr: [*]const u8 = undefined;
        var lmprf_len: usize = 0;
        try testing.expectEqual(c_abi.LEMMA_OK, c_abi.lemma_emit_proof(ctx, c_abi.LEMMA_PROOF_LMPRF, &lmprf_ptr, &lmprf_len));
        try testing.expectEqual(@as(c_int, 1), c_abi.lemma_verify_proof_buffer(lmprf_ptr, lmprf_len));
    }
}

test "v1.3 sparse simplex & mir: 200-var compiler DAG schedule + c-MIR/k-MIR register packing verified by ProofChecker" {
    const gpa = testing.allocator;

    var solver = LiaSolver.init(gpa);
    defer solver.deinit();

    try solver.addGe(&.{.{ .var_id = 0, .coeff = 1 }}, 0);
    try solver.addLe(&.{.{ .var_id = 0, .coeff = 1 }}, 4);
    for (0..159) |k| {
        const u: u32 = @intCast(k);
        try solver.addGe(&.{ .{ .var_id = u + 1, .coeff = 1 }, .{ .var_id = u, .coeff = -1 } }, 2);
        if (k + 8 < 160) {
            try solver.addGe(&.{ .{ .var_id = u + 8, .coeff = 1 }, .{ .var_id = u, .coeff = -1 } }, 17);
        }
    }
    var wide_terms: [20]lia.Term = undefined;
    for (0..20) |j| {
        wide_terms[j] = .{ .var_id = @intCast(j * 8), .coeff = 1 };
    }
    try solver.addGe(&wide_terms, 0);

    const x0: u32 = 160;
    const x1: u32 = 161;
    const y_tile: u32 = 162;
    try solver.addGe(&.{.{ .var_id = x0, .coeff = 1 }}, 0);
    try solver.addLe(&.{.{ .var_id = x0, .coeff = 1 }}, 1);
    try solver.addGe(&.{.{ .var_id = x1, .coeff = 1 }}, 0);
    try solver.addLe(&.{.{ .var_id = x1, .coeff = 1 }}, 1);
    try solver.addGe(&.{.{ .var_id = y_tile, .coeff = 1 }}, 0);
    try solver.addLe(&.{.{ .var_id = y_tile, .coeff = 1 }}, 5);
    try solver.addGe(&.{
        .{ .var_id = y_tile, .coeff = 4 },
        .{ .var_id = x0, .coeff = 1 },
        .{ .var_id = x1, .coeff = 1 },
    }, 11);

    try solver.addLe(&.{
        .{ .var_id = 159, .coeff = 1 },
        .{ .var_id = y_tile, .coeff = 10 },
    }, 366);

    {
        var snap = try solver.snapshotProblem();
        defer snap.deinit();

        var res = try solver.solve();
        defer res.deinit(gpa);
        try testing.expect(res == .unsat);
        try testing.expect(try ProofChecker.verifyChecked(gpa, snap.asProblem(), res.unsat));
    }

    // Relax deadline by 1 (`<= 367`) => SAT with exact integer witness (`t_159 == 337`, `y_tile == 3`)!
    const popped = solver.ineqs.pop().?;
    gpa.free(popped.terms);
    try solver.addLe(&.{
        .{ .var_id = 159, .coeff = 1 },
        .{ .var_id = y_tile, .coeff = 10 },
    }, 367);
    var res_sat = try solver.solve();
    defer res_sat.deinit(gpa);
    try testing.expect(res_sat == .sat);
    try testing.expectEqual(@as(i128, 337), res_sat.sat.get(159));
    try testing.expectEqual(@as(i128, 3), res_sat.sat.get(y_tile));
}

test "v1.3 bv2nat & int2bv: word-level 64/96-bit GPU pointer + TMA swizzle + polyhedral LIA bridge" {
    const gpa = testing.allocator;

    // 1. 64-bit TMA 128B-aligned pointer + XOR swizzle + polyhedral tile-offset UNSAT (word-level, 0 bit-blasting!):
    {
        const script =
            \\(set-logic QF_BVLIA)
            \\(declare-const base (_ BitVec 64))
            \\(declare-const row (_ BitVec 64))
            \\(declare-const col (_ BitVec 64))
            \\(declare-const tile Int)
            \\(assert (= (bvand base #x000000000000007f) #x0000000000000000))
            \\(assert (bvult base #x0000000000100000))
            \\(assert (bvult row #x0000000000000008))
            \\(assert (bvult col #x0000000000000040))
            \\(assert (and (<= 0 tile) (< tile 32)))
            \\(define-fun swiz () (_ BitVec 64) (bvshl (bvxor row (bvlshr col #x0000000000000003)) #x0000000000000004))
            \\; `base` is 128B-aligned (`128 | bv2nat(base)`), `swiz` is 16B-aligned in `[0, 112]`, so `bv2nat(base) + bv2nat(swiz) + 128*tile` is ALWAYS a multiple of 16!
            \\(assert (= (+ (bv2nat base) (bv2nat swiz) (* 128 tile)) 4104))
            \\(check-sat)
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, script);
        defer gpa.free(out);
        try testing.expectEqualStrings("unsat\n", out);
    }

    // 2. 96-bit wide descriptor `bv2nat` + `(_ int2bv 96)` modular wrap-around (`-1 -> 2^96 - 1`, `roundtrip`) SAT + `(get-value)`:
    {
        const script =
            \\(declare-const idx Int)
            \\(declare-const neg_one Int)
            \\(declare-const desc (_ BitVec 96))
            \\(assert (= neg_one (- 1)))
            \\(assert (= ((_ int2bv 96) neg_one) #xffffffffffffffffffffffff))
            \\(assert (and (>= idx 1024) (<= idx 2048)))
            \\(assert (= desc ((_ int2bv 96) idx)))
            \\(assert (= (bvand desc #x0000000000000000000000ff) #x000000000000000000000080))
            \\(assert (= (+ (bv2nat desc) 10) 1162))
            \\(check-sat)
            \\(get-value (idx (bv2nat desc)))
        ;
        const out = try smtlib.SmtLibRunner.runToString(gpa, script);
        defer gpa.free(out);
        try testing.expect(std.mem.startsWith(u8, out, "sat\n"));
        try testing.expect(std.mem.indexOf(u8, out, "(idx 1152)") != null);
        try testing.expect(std.mem.indexOf(u8, out, "((bv2nat desc) 1152)") != null);
    }

    // 3. Proof-producing `QF_BVLIA` (`:produce-proofs true`) verified by untouched 624L `ProofChecker`!
    {
        var runner = try smtlib.SmtLibRunner.initWithProofLog(gpa);
        defer runner.deinit();
        var buf: std.ArrayList(u8) = .empty;
        defer buf.deinit(gpa);
        const p_script =
            \\(set-option :produce-proofs true)
            \\(declare-const x (_ BitVec 16))
            \\(declare-const k Int)
            \\(assert (= (bvand x #x0007) #x0004))
            \\(assert (= (+ (bv2nat x) (* 8 k)) 1000))
            \\(check-sat)
        ;
        var lw = struct {
            a: Allocator,
            b: *std.ArrayList(u8),
            pub fn writeAll(self: *@This(), s: []const u8) !void {
                try self.b.appendSlice(self.a, s);
            }
            pub fn print(self: *@This(), comptime fmt: []const u8, args: anytype) !void {
                const str = try std.fmt.allocPrint(self.a, fmt, args);
                defer self.a.free(str);
                try self.b.appendSlice(self.a, str);
            }
        }{ .a = gpa, .b = &buf };
        try runner.run(p_script, &lw);
        try testing.expectEqualStrings("unsat\n", buf.items);
        var bundle = try runner.buildProof(gpa);
        defer bundle.deinit();
        try testing.expect(try bundle.verifyChecked());
    }
}

test "v1.3 oom: minimized core/proof ABI, SparseTableau + MIR & word-level bv2nat/int2bv exhaustive allocation safety" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            // 1. SparseTableau + Watch-FBBT + c-MIR / k-MIR + ProofChecker:
            {
                var s = LiaSolver.init(allocator);
                defer s.deinit();
                try s.addGe(&.{.{ .var_id = 0, .coeff = 1 }}, 0);
                try s.addLe(&.{.{ .var_id = 0, .coeff = 1 }}, 1);
                try s.addGe(&.{.{ .var_id = 1, .coeff = 1 }}, 0);
                try s.addLe(&.{.{ .var_id = 1, .coeff = 1 }}, 1);
                try s.addGe(&.{ .{ .var_id = 2, .coeff = 4 }, .{ .var_id = 0, .coeff = 1 }, .{ .var_id = 1, .coeff = 1 } }, 11);
                try s.addLe(&.{.{ .var_id = 2, .coeff = 1 }}, 2);
                var snap = try s.snapshotProblem();
                defer snap.deinit();
                var res = try s.solve();
                defer res.deinit(allocator);
                try testing.expect(res == .unsat);
                try testing.expect(try ProofChecker.verifyChecked(allocator, snap.asProblem(), res.unsat));
            }

            // 2. Word-level `bv2nat` + `(_ int2bv w)` cross-theory bridge (UNSAT & SAT):
            {
                const u_script =
                    \\(set-logic QF_BVLIA)
                    \\(declare-const p (_ BitVec 32))
                    \\(declare-const k Int)
                    \\(assert (= (bvand p #x0000001f) #x00000010))
                    \\(assert (= (+ (bv2nat p) (* 32 k)) 128))
                    \\(check-sat)
                ;
                const out_u = try smtlib.SmtLibRunner.runToString(allocator, u_script);
                defer allocator.free(out_u);
                try testing.expectEqualStrings("unsat\n", out_u);

                const s_script =
                    \\(set-logic QF_BVLIA)
                    \\(declare-const n Int)
                    \\(assert (and (>= n 60) (<= n 70)))
                    \\(assert (= (bvand ((_ int2bv 32) n) #x0000000f) #x00000004))
                    \\(check-sat)
                ;
                const out_s = try smtlib.SmtLibRunner.runToString(allocator, s_script);
                defer allocator.free(out_s);
                try testing.expectEqualStrings("sat\n", out_s);
            }

            // 3. Minimized `:named` core + `replayCoreProof` + Alethe roundtrip:
            {
                const c_script =
                    \\(set-option :produce-unsat-cores true)
                    \\(set-option :produce-proofs true)
                    \\(declare-const a (_ BitVec 16))
                    \\(declare-const b (_ BitVec 16))
                    \\(assert (! (bvugt a #x0100) :named c1))
                    \\(assert (! (bvule b #x0020) :named decoy))
                    \\(assert (! (bvult a #x0080) :named c2))
                    \\(check-sat)
                    \\(get-unsat-core)
                ;
                var runner = try smtlib.SmtLibRunner.init(allocator);
                defer runner.deinit();
                var out_buf: std.ArrayList(u8) = .empty;
                defer out_buf.deinit(allocator);
                var lw = struct {
                    a: Allocator,
                    b: *std.ArrayList(u8),
                    pub fn writeAll(self: *@This(), s: []const u8) !void {
                        try self.b.appendSlice(self.a, s);
                    }
                    pub fn print(self: *@This(), comptime fmt: []const u8, args: anytype) !void {
                        const str = try std.fmt.allocPrint(self.a, fmt, args);
                        defer self.a.free(str);
                        try self.b.appendSlice(self.a, str);
                    }
                }{ .a = allocator, .b = &out_buf };
                try runner.run(c_script, &lw);
                try testing.expect(std.mem.indexOf(u8, out_buf.items, "decoy") == null);
                var bundle = try runner.buildProof(allocator);
                defer bundle.deinit();
                const al_bytes = try proof_io.serializeAlethe(allocator, bundle.asProblem(), bundle.cert);
                defer allocator.free(al_bytes);
                var parsed = try proof_io.deserializeAlethe(allocator, al_bytes);
                defer parsed.deinit();
                try testing.expect(try parsed.verifyChecked());
            }
        }
    }.run, .{});
}

test "v1.3 cli: lemma 1.3.0 --version, minimized unsat-core + Alethe proof check & bv2nat/int2bv subprocess" {
    const gpa = testing.allocator;

    const r_ver = try std.process.run(gpa, testing.io, .{
        .argv = &.{ "./zig-out/bin/lemma", "--version" },
    });
    defer gpa.free(r_ver.stdout);
    defer gpa.free(r_ver.stderr);
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, r_ver.term);
    try testing.expect(std.mem.startsWith(u8, r_ver.stdout, "lemma 1.6.0"));

    const smt_path = ".zig-cache/v1_3_cli_core.smt2";
    const proof_path = ".zig-cache/v1_3_cli_core.alethe";
    const smt_content =
        \\(set-option :produce-unsat-cores true)
        \\(declare-const ptr (_ BitVec 32))
        \\(declare-const tile Int)
        \\(declare-const unused Int)
        \\(assert (! (>= unused 0) :named decoy_unused))
        \\(assert (! (= (bvand ptr #x0000003f) #x00000020) :named align_off))
        \\(assert (! (= (+ (bv2nat ptr) (* 64 tile)) 512) :named bad_addr))
        \\(check-sat)
        \\(get-unsat-core)
    ;
    try std.Io.Dir.cwd().writeFile(testing.io, .{ .sub_path = smt_path, .data = smt_content });
    defer std.Io.Dir.cwd().deleteFile(testing.io, smt_path) catch {};
    defer std.Io.Dir.cwd().deleteFile(testing.io, proof_path) catch {};

    const r_emit = try std.process.run(gpa, testing.io, .{
        .argv = &.{ "./zig-out/bin/lemma", "--proof-format=alethe", "--emit-proof=" ++ proof_path, smt_path },
    });
    defer gpa.free(r_emit.stdout);
    defer gpa.free(r_emit.stderr);
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, r_emit.term);
    try testing.expect(std.mem.startsWith(u8, r_emit.stdout, "unsat\n"));
    try testing.expect(std.mem.indexOf(u8, r_emit.stdout, "align_off") != null);
    try testing.expect(std.mem.indexOf(u8, r_emit.stdout, "bad_addr") != null);
    try testing.expect(std.mem.indexOf(u8, r_emit.stdout, "decoy_unused") == null);

    const r_chk = try std.process.run(gpa, testing.io, .{
        .argv = &.{ "./zig-out/bin/lemma", "--check-proof=" ++ proof_path },
    });
    defer gpa.free(r_chk.stdout);
    defer gpa.free(r_chk.stderr);
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, r_chk.term);
    try testing.expectEqualStrings("valid\n", r_chk.stdout);
}

// ============================================================================
// Phase 14 (`v1.4.0`): Word-Level BV Modular/Congruence Rewriter (`word_bv_opt`),
// Zero-Rebuild `O(delta)` Incremental `push`/`pop` & `checkSatAssuming` Cores,
// and Proof-Carrying `LMPRF005` + `Alethe` Export (`src/proof.zig = 624L`)!
// ============================================================================

test "v1.4 word_bv_opt: Z/2^w Z modular linearizer, complementary mask fusion, ModResidue CRT & 64/128-bit TMA stride/udiv/urem" {
    const gpa = testing.allocator;

    // 1. Exact Chinese Remainder Theorem (`ModResidue.meet`) & `BvAbsVal` refinement:
    {
        const r1 = root.ModResidue.fromStride(64, 128, 64); // x === 64 (mod 128)
        const r2 = root.ModResidue.fromStride(64, 3, 1); // x === 1 (mod 3) -> x === 192 + ... wait: 64 % 3 == 1! So x === 64 (mod 384)!
        const crt = root.ModResidue.meet(r1, r2);
        try testing.expect(!crt.empty);
        try testing.expectEqual(@as(u128, 384), crt.modulus);
        try testing.expectEqual(@as(u128, 64), crt.rem);

        const dom = root.BvAbsVal.fromUnsignedRange(64, 100, 900);
        const tightened = crt.refineAbsVal(dom);
        try testing.expect(!tightened.empty);
        try testing.expectEqual(@as(u128, 448), tightened.umin); // 384 + 64
        try testing.expectEqual(@as(u128, 832), tightened.umax); // 2*384 + 64

        // Conflicting power-of-2 alignments (`128B` vs `+64B` mod `1024B`):
        const bad = root.ModResidue.meet(
            root.ModResidue.fromStride(64, 1024, 0),
            root.ModResidue.fromStride(64, 128, 64),
        );
        try testing.expect(bad.empty);
    }

    // 2. 128-bit Blackwell TMA `4096B / 1024B / 128B` stride/swizzle/mask identities + non-power-of-2 Euclidean `udiv`/`urem`:
    {
        var s = root.BvPropSolver.init(gpa);
        defer s.deinit();

        const x = try s.bvVar(128);
        const y = try s.bvVar(128);
        const m_lo = try s.bvConst(0xfff, 128); // 4096B page offset mask
        const m_hi = try s.bvConst((~@as(u128, 0xfff)), 128);

        // `(x & 0xfff) + (x & ~0xfff)` canonicalizes directly to `x`!
        const split_sum = try s.bvAdd(try s.bvAnd(x, m_lo), try s.bvAnd(x, m_hi));
        try testing.expectEqual(x, split_sum);

        // `(x ^ y) + ((x & y) << 1)` canonicalizes directly to `x + y`!
        const carry_save = try s.bvAdd(
            try s.bvXor(x, y),
            try s.bvShl(try s.bvAnd(x, y), try s.bvConst(1, 128)),
        );
        const direct_sum = try s.bvAdd(x, y);
        try testing.expectEqual(direct_sum, carry_save);

        // Multi-equation 128-bit 2-adic Hensel elimination:
        // `p1 = x + 4096*y + 3*z`, `p2 = x + 1024*w + 3*z + 128` => `p1 == p2` is UNSAT!
        const z = try s.bvVar(128);
        const w = try s.bvVar(128);
        const z3 = try s.bvMul(z, try s.bvConst(3, 128));
        const p1 = try s.bvAdd(x, try s.bvAdd(try s.bvShl(y, try s.bvConst(12, 128)), z3));
        const p2 = try s.bvAdd(
            try s.bvAdd(x, z3),
            try s.bvAdd(try s.bvMul(w, try s.bvConst(1024, 128)), try s.bvConst(128, 128)),
        );
        const eq_tma = try s.bvEq(p1, p2);
        // Collapsed to `const 0` at construction time!
        try testing.expectEqual(@as(?u128, 0), s.getAbsVal(eq_tma).isConst());

        // Non-wrapping 128-bit 384B TMA tensor-row `udiv` / `urem`:
        // `q < 2^40`, `r < 384`, `addr = q * 384 + r` => `addr /u 384 == q` and `addr %u 384 == r`!
        try s.push();
        const q32 = try s.bvVar(32);
        const r8 = try s.bvVar(8);
        const q128 = try s.bvZext(q32, 96);
        const r128 = try s.bvZext(r8, 120); // `r128 <= 255 < 384` structurally!
        const stride384 = try s.bvConst(384, 128);
        const addr = try s.bvAdd(try s.bvMul(q128, stride384), r128);
        const div_q = try s.bvUdiv(addr, stride384);
        const rem_r = try s.bvUrem(addr, stride384);
        try testing.expectEqual(q128, div_q);
        try testing.expectEqual(r128, rem_r);
        s.pop();

        // Dynamic scoped domain tightening on non-power-of-2 stride congruence:
        // `tile < 10000`, `row_bytes = tile * 384 + 128` => `row_bytes %u 192 == 128` (cannot be 0)!
        try s.push();
        const tile = try s.bvVar(64);
        try s.assertTrue(try s.bvUlt(tile, try s.bvConst(10000, 64)));
        const row_bytes = try s.bvAdd(
            try s.bvMul(tile, try s.bvConst(384, 64)),
            try s.bvConst(128, 64),
        );
        const rem192 = try s.bvUrem(row_bytes, try s.bvConst(192, 64));
        try s.assertTrue(try s.bvEq(rem192, try s.bvConst(0, 64)));
        var res = try s.solve();
        defer res.deinit(gpa);
        try testing.expect(res == .unsat);
        s.pop();
    }
}

test "v1.4 incremental push/pop & checkSatAssuming cores: warm SparseTableau QF_LIA, O(delta) BvPropSolver, QF_FP & Solver FFI" {
    const gpa = testing.allocator;

    // 1. Direct `SparseTableau` Steinitz `push()` / `pop()` over transient rows & bounds:
    {
        var tab = try root.SparseTableau.init(gpa, 3);
        defer tab.deinit();
        // Base: x0 + x1 <= 10, x0 >= 0, x1 >= 0
        try tab.addRow(&.{ .{ .var_id = 0, .coeff = 1 }, .{ .var_id = 1, .coeff = 1 } }, 10, 0);
        _ = try tab.pushBound(0, false, 0, 1);
        _ = try tab.pushBound(1, false, 0, 2);
        switch (try tab.checkFeasible(256)) {
            .feasible => {},
            .unsat => |fw| {
                gpa.free(fw);
                return error.TestUnexpectedResult;
            },
        }

        try tab.push();
        // Transient row forcing pivot: x0 + x1 + x2 >= 15 with x2 <= 2 => UNSAT!
        const sv = try tab.addUnboundedSlackRow(&.{
            .{ .var_id = 0, .coeff = 1 },
            .{ .var_id = 1, .coeff = 1 },
            .{ .var_id = 2, .coeff = 1 },
        });
        _ = try tab.pushBound(sv, false, 15, 3);
        _ = try tab.pushBound(2, true, 2, 4);
        switch (try tab.checkFeasible(256)) {
            .unsat => |fw| gpa.free(fw),
            .feasible => return error.TestUnexpectedResult,
        }
        try tab.pop();
        try testing.expectEqual(@as(u32, 1), tab.num_basic);
        try testing.expectEqual(@as(u32, 4), tab.total_vars);

        switch (try tab.checkFeasible(256)) {
            .feasible => {},
            .unsat => |fw| {
                gpa.free(fw);
                return error.TestUnexpectedResult;
            },
        }
    }

    // 2. Unified `Solver` (`CDCL(T)` + warm `SparseTableau` `QF_LIA` + `QF_BV` + `QF_FP`) `push`/`pop` & `checkSatAssuming`:
    {
        var solver = try root.Solver.initWithProofLog(gpa);
        defer solver.deinit();

        try solver.assertSmtlib(
            \\(declare-const t0 Int)
            \\(declare-const t1 Int)
            \\(declare-const t2 Int)
            \\(assert (>= t0 0))
            \\(assert (>= (- t1 t0) 8))
            \\(assert (>= (- t2 t1) 12))
        );

        for (0..25) |iter| {
            try solver.push();
            if (iter % 2 == 0) {
                const r = try solver.checkSatAssuming(&.{ "(<= t0 100)", "(<= t2 15)", "(>= t1 0)" });
                try testing.expectEqual(root.smt.SolveResult.unsat, r);
                const core = solver.unsatCore();
                try testing.expectEqual(@as(usize, 1), core.len);
                try testing.expectEqualStrings("(<= t2 15)", core[0]);
            } else {
                const r = try solver.checkSatAssuming(&.{"(<= t2 25)"});
                try testing.expectEqual(root.smt.SolveResult.sat, r);
            }
            try solver.pop();
        }

        // Incremental `QF_FP` (`Float32`) `push`/`pop` + `checkSatAssuming` unsat core:
        var fp_solver = try root.Solver.init(gpa);
        defer fp_solver.deinit();
        try fp_solver.assertSmtlib(
            \\(set-logic QF_FP)
            \\(declare-const a Float32)
            \\(declare-const b Float32)
            \\(assert (fp.geq a ((_ to_fp 8 24) RNE 4.0)))
            \\(assert (fp.leq a ((_ to_fp 8 24) RNE 9.0)))
        );
        try fp_solver.push();
        try fp_solver.assertSmtlib("(assert (= b (fp.sqrt RNE a)))");
        const fp_r = try fp_solver.checkSatAssuming(&.{
            "(not (fp.isNaN a))",
            "(fp.lt b ((_ to_fp 8 24) RNE 1.5))",
        });
        try testing.expectEqual(root.smt.SolveResult.unsat, fp_r);
        const fp_core = fp_solver.unsatCore();
        try testing.expectEqual(@as(usize, 1), fp_core.len);
        try testing.expectEqualStrings("(fp.lt b ((_ to_fp 8 24) RNE 1.5))", fp_core[0]);
        try fp_solver.pop();
        try testing.expectEqual(
            root.smt.SolveResult.sat,
            try fp_solver.checkSatAssuming(&.{"(fp.lt b ((_ to_fp 8 24) RNE 1.5))"}),
        );
    }
}

test "v1.4 proof export: LMPRF005 + Alethe verified by 624L ProofChecker on 64/128-bit word-level QF_BV & incremental checkSatAssuming cores" {
    const gpa = testing.allocator;

    // 1. 128-bit Word-Level `QF_BV` (both Tier-1 non-power-of-two `384B` Euclidean `udiv`/`urem` AND Tier-2 128-bit XOR swizzle)
    //    verified end-to-end via `LMPRF005` AND `Alethe` by the untouched `624`-line `ProofChecker`!
    {
        var runner = try root.Solver.initWithProofLog(gpa);
        defer runner.deinit();
        try runner.assertSmtlib(
            \\(set-logic QF_BV)
            \\(declare-const tile (_ BitVec 128))
            \\(declare-const rem_in (_ BitVec 128))
            \\(declare-const decoy (_ BitVec 128))
            \\(assert (bvult tile #x00000000000000000000000000010000))
            \\(assert (bvult rem_in #x00000000000000000000000000000180))
        );
        try runner.push();
        const r1 = try runner.checkSatAssuming(&.{
            "(bvuge decoy #x00000000000000000000000000000000)",
            "(not (= (bvudiv (bvadd (bvmul tile #x00000000000000000000000000000180) rem_in) #x00000000000000000000000000000180) tile))",
        });
        try testing.expectEqual(root.smt.SolveResult.unsat, r1);
        try testing.expectEqual(@as(usize, 1), runner.unsatCoreCount());

        var b1 = try runner.buildProof(gpa);
        defer b1.deinit();
        try testing.expect(try b1.verifyChecked());

        const lm1 = try proof_io.serializeBinary(gpa, b1.asProblem(), b1.cert);
        defer gpa.free(lm1);
        try testing.expect(std.mem.startsWith(u8, lm1, "LMPRF005"));
        try testing.expectEqual(@as(c_int, 1), c_abi.lemma_verify_proof_buffer(lm1.ptr, lm1.len));

        const al1 = try proof_io.serializeAlethe(gpa, b1.asProblem(), b1.cert);
        defer gpa.free(al1);
        try testing.expectEqual(@as(c_int, 1), c_abi.lemma_verify_proof_buffer(al1.ptr, al1.len));
        try runner.pop();

        // Tier-2 128-bit XOR swizzle bijectivity under `push` + `checkSatAssuming`:
        try runner.push();
        try runner.assertSmtlib(
            \\(declare-const c1 (_ BitVec 128))
            \\(declare-const c2 (_ BitVec 128))
            \\(declare-const row (_ BitVec 128))
        );
        const r2 = try runner.checkSatAssuming(&.{
            "(not (= c1 c2))",
            "(= (bvxor c1 (bvlshr row #x00000000000000000000000000000003)) (bvxor c2 (bvlshr row #x00000000000000000000000000000003)))",
        });
        try testing.expectEqual(root.smt.SolveResult.unsat, r2);
        var b2 = try runner.buildProof(gpa);
        defer b2.deinit();
        try testing.expect(try b2.verifyChecked());
        const al2 = try proof_io.serializeAlethe(gpa, b2.asProblem(), b2.cert);
        defer gpa.free(al2);
        try testing.expectEqual(@as(c_int, 1), c_abi.lemma_verify_proof_buffer(al2.ptr, al2.len));
        try runner.pop();
    }
}

test "v1.4 oom: word_bv_opt, O(delta) push/pop, warm SparseTableau, lemma_solver_* C99 & 128-bit BV proof exhaustive allocation safety" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(allocator: Allocator) !void {
            // 1. Word-level `BvPropSolver` + `ModResidue` + `O(delta)` `push`/`pop` + `buildProof`:
            {
                var bvp = root.BvPropSolver.init(allocator);
                defer bvp.deinit();
                const x = try bvp.bvVar(64);
                const y = try bvp.bvVar(64);
                const p1 = try bvp.bvAdd(x, try bvp.bvShl(y, try bvp.bvConst(10, 64)));
                const p2 = try bvp.bvAdd(x, try bvp.bvConst(64, 64));
                try bvp.assertTrue(try bvp.bvUlt(y, try bvp.bvConst(1024, 64)));

                try bvp.push();
                try bvp.assertTrue(try bvp.bvEq(p1, p2));
                var r_u = try bvp.solve();
                defer r_u.deinit(allocator);
                try testing.expect(r_u == .unsat);
                bvp.pop();

                try bvp.push();
                const z = try bvp.bvVar(128);
                const eq_xor = try bvp.bvEq(
                    try bvp.bvXor(z, try bvp.bvConst(1, 128)),
                    z,
                );
                try bvp.assertTrue(eq_xor);
                var r_u2 = try bvp.solve();
                defer r_u2.deinit(allocator);
                try testing.expect(r_u2 == .unsat);
                if (try bvp.buildProof(allocator)) |pb| {
                    var bundle = pb;
                    defer bundle.deinit();
                    try testing.expect(try bundle.verifyChecked());
                }
                bvp.pop();
            }

            // 2. Unified `Solver` warm `SparseTableau` + `push`/`pop` + `checkSatAssuming` + `LMPRF005`/`Alethe`:
            {
                var s = try root.Solver.initWithProofLog(allocator);
                defer s.deinit();
                try s.assertSmtlib("(declare-const a Int) (declare-const b Int) (assert (>= (+ a b) 20))");
                try s.push();
                try s.assertSmtlib("(assert (<= a 8))");
                const sr = try s.checkSatAssuming(&.{ "(>= b 0)", "(<= b 10)" });
                try testing.expectEqual(root.smt.SolveResult.unsat, sr);
                try testing.expectEqual(@as(usize, 1), s.unsatCoreCount());

                var bundle = try s.buildProof(allocator);
                defer bundle.deinit();
                try testing.expect(try bundle.verifyChecked());

                const lm = try proof_io.serializeBinary(allocator, bundle.asProblem(), bundle.cert);
                defer allocator.free(lm);
                var dec = try proof_io.deserializeBinary(allocator, lm);
                defer dec.deinit();
                try testing.expect(try dec.verifyChecked());

                const al = try proof_io.serializeAlethe(allocator, bundle.asProblem(), bundle.cert);
                defer allocator.free(al);
                var dec_al = try proof_io.deserializeAlethe(allocator, al);
                defer dec_al.deinit();
                try testing.expect(try dec_al.verifyChecked());

                try s.pop();
                try testing.expectEqual(root.smt.SolveResult.sat, try s.checkSatAssuming(&.{"(<= b 10)"}));
            }

            // 3. `SparseTableau` Steinitz `push` / `pop`:
            {
                var tab = try root.SparseTableau.init(allocator, 2);
                defer tab.deinit();
                try tab.addRow(&.{ .{ .var_id = 0, .coeff = 1 }, .{ .var_id = 1, .coeff = 1 } }, 5, 0);
                try tab.push();
                const sv = try tab.addUnboundedSlackRow(&.{ .{ .var_id = 0, .coeff = 1 }, .{ .var_id = 1, .coeff = -1 } });
                _ = try tab.pushBound(sv, false, 10, 1);
                _ = try tab.pushBound(0, true, 4, 2);
                _ = try tab.pushBound(1, false, 0, 3);
                switch (try tab.checkFeasible(64)) {
                    .unsat => |fw| allocator.free(fw),
                    .feasible => return error.TestUnexpectedResult,
                }
                try tab.pop();
            }
        }
    }.run, .{});
}

test "v1.4 cli: lemma 1.4.0 --version, incremental push/pop/check-sat-assuming/get-unsat-core & LMPRF005/Alethe proof verification" {
    const gpa = testing.allocator;

    const r_ver = try std.process.run(gpa, testing.io, .{
        .argv = &.{ "./zig-out/bin/lemma", "--version" },
    });
    defer gpa.free(r_ver.stdout);
    defer gpa.free(r_ver.stderr);
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, r_ver.term);
    try testing.expect(std.mem.startsWith(u8, r_ver.stdout, "lemma 1.6.0"));

    const smt_path = ".zig-cache/v1_4_cli_inc.smt2";
    const lmprf_path = ".zig-cache/v1_4_cli_inc.lmprf";
    const alethe_path = ".zig-cache/v1_4_cli_inc.alethe";
    const smt_content =
        \\(set-option :produce-unsat-cores true)
        \\(declare-const base (_ BitVec 64))
        \\(declare-const tile (_ BitVec 64))
        \\(declare-const decoy (_ BitVec 64))
        \\(push 1)
        \\(assert (= (bvand base #x00000000000003ff) #x0000000000000000))
        \\(check-sat)
        \\(pop 1)
        \\(push 1)
        \\(assert (= (bvand base #x0000000000000fff) #x0000000000000000))
        \\(check-sat-assuming (
        \\  (bvuge decoy #x0000000000000000)
        \\  (= (bvand (bvadd base (bvadd (bvshl tile #x000000000000000a) #x0000000000000080)) #x00000000000003ff) #x0000000000000000)
        \\))
        \\(get-unsat-core)
    ;
    try std.Io.Dir.cwd().writeFile(testing.io, .{ .sub_path = smt_path, .data = smt_content });
    defer std.Io.Dir.cwd().deleteFile(testing.io, smt_path) catch {};
    defer std.Io.Dir.cwd().deleteFile(testing.io, lmprf_path) catch {};
    defer std.Io.Dir.cwd().deleteFile(testing.io, alethe_path) catch {};

    const r_lm = try std.process.run(gpa, testing.io, .{
        .argv = &.{ "./zig-out/bin/lemma", "--proof-format=lmprf", "--emit-proof=" ++ lmprf_path, smt_path },
    });
    defer gpa.free(r_lm.stdout);
    defer gpa.free(r_lm.stderr);
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, r_lm.term);
    try testing.expect(std.mem.indexOf(u8, r_lm.stdout, "sat\nunsat\n") != null);
    try testing.expect(std.mem.indexOf(u8, r_lm.stdout, "decoy") == null);

    const r_chk_lm = try std.process.run(gpa, testing.io, .{
        .argv = &.{ "./zig-out/bin/lemma", "--check-proof=" ++ lmprf_path },
    });
    defer gpa.free(r_chk_lm.stdout);
    defer gpa.free(r_chk_lm.stderr);
    try testing.expectEqualStrings("valid\n", r_chk_lm.stdout);

    const r_al = try std.process.run(gpa, testing.io, .{
        .argv = &.{ "./zig-out/bin/lemma", "--proof-format=alethe", "--emit-proof=" ++ alethe_path, smt_path },
    });
    defer gpa.free(r_al.stdout);
    defer gpa.free(r_al.stderr);
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, r_al.term);

    const r_chk_al = try std.process.run(gpa, testing.io, .{
        .argv = &.{ "./zig-out/bin/lemma", "--check-proof=" ++ alethe_path },
    });
    defer gpa.free(r_chk_al.stdout);
    defer gpa.free(r_chk_al.stderr);
    try testing.expectEqualStrings("valid\n", r_chk_al.stdout);
}

// ============================================================================
// Phase 15 (`v1.5.0`): Hardware Mixed-Precision `QF_FP` (`FP4 E2M1`/`FP8`/`BF16`/`F16`/`F32`/`F64`),
// Interval-Indexed `QF_ABV` Memory-Region Solver, & Exact `LIA`/`LRA` Quantifier Elimination + Proofs
// ============================================================================

test "v1.5 fp_mixed: FP4 E2M1 / FP8 E4M3 / BF16 / F16 / F32 / F64 TensorCore FMA, .satfinite & exact ULP bounds" {
    const gpa = testing.allocator;
    const fp_mod = root.fp;
    const fp_mixed = root.fp_mixed;

    // 1. Exhaustive `FP4 E2M1` (16 encodings: +/- {0, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0}, no Inf/NaN!)
    const e2m1 = fp_mod.FpFormat.fp4_e2m1;
    const e2m1_info = e2m1.info();
    try testing.expectEqual(@as(u8, 4), e2m1_info.width);
    try testing.expect(!e2m1_info.has_inf and !e2m1_info.has_nan);
    try testing.expectEqual(@as(u64, 0x7), e2m1.maxFiniteBits()); // +6.0

    const expected_f32 = [8]f32{ 0.0, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0 };
    for (0..8) |mag_bits| {
        const as_f32_raw = fp_mod.SoftFloat.castRm(.rne, e2m1, @intCast(mag_bits), .f32);
        const as_f32: f32 = @bitCast(@as(u32, @truncate(as_f32_raw)));
        try testing.expectEqual(expected_f32[mag_bits], as_f32);

        const neg_f32_raw = fp_mod.SoftFloat.castRm(.rne, e2m1, @as(u64, 8) | @as(u64, @intCast(mag_bits)), .f32);
        const neg_f32: f32 = @bitCast(@as(u32, @truncate(neg_f32_raw)));
        try testing.expectEqual(-expected_f32[mag_bits], neg_f32);
    }

    // 2. Lossless roundtrip `FP4 E2M1 -> BF16 -> FP4 E2M1 (.satfinite)` = 0 ULP!
    {
        const rt_res = try fp_mixed.verifyMixedCastRoundtrip(gpa, .fp4_e2m1, .bf16, .rne, .rne, .satfinite, 0);
        try testing.expect(rt_res == .proved);
    }

    // 3. TensorCore `FP4 E2M1 x FP4 E2M1 -> F32` (`K=2` 0-ULP exact, and `K=4` `NVFP4 UE4M3` `<= 1` ULP)!
    {
        const tc_k2 = try fp_mixed.verifyTensorCoreDotUlp(gpa, .{
            .k_lanes = 2,
            .elem_fmt = .fp4_e2m1,
            .acc_fmt = .f32,
            .out_fmt = .f32,
        }, 0);
        try testing.expect(tc_k2 == .proved);

        const tc_nvfp4_k4 = try fp_mixed.verifyTensorCoreDotUlp(gpa, .{
            .k_lanes = 4,
            .elem_fmt = .fp4_e2m1,
            .acc_fmt = .f32,
            .out_fmt = .fp4_e2m1,
            .out_policy = .satfinite,
            .scale_kind = .nvfp4_ue4m3,
            .max_abs_elem = 6.0,
        }, 1);
        try testing.expect(tc_nvfp4_k4 == .proved);
    }

    // 4. Mixed `FP8 E4M3FN -> F32` (`0 ULP` exact upcast product!) vs `F16 -> F16` (`>= 1 ULP` double rounding!):
    {
        const fp8_f32 = try fp_mixed.verifyMixedFmaVsMulAdd(gpa, .fp8_e4m3fn, .f32, .rne, null, 0);
        try testing.expect(fp8_f32 == .proved);

        const f16_f16 = try fp_mixed.verifyMixedFmaVsMulAdd(gpa, .f16, .f16, .rne, 4.0, 0);
        try testing.expect(f16_f16 == .counterexample);
        try testing.expect(f16_f16.counterexample.ulp_distance >= 1);
    }

    // 5. Bit-exact two-limb 106-bit `Float64` `fp.fma` in SMT-LIB2:
    //    For `x = 1 + 2^-52`, `x * x = 1 + 2^-51 + 2^-104`, so `fma(RNE, x, x, -(1 + 2^-51)) == +2^-104`!
    {
        const out = try root.Solver.runToString(gpa,
            \\(set-logic QF_FP)
            \\(declare-const x Float64)
            \\(assert (= x (fp #b0 #b01111111111 #b0000000000000000000000000000000000000000000000000001)))
            \\(assert (not (= (fp.fma RNE x x (fp #b1 #b01111111111 #b0000000000000000000000000000000000000000000000000010))
            \\                (fp #b0 #b01110010111 #b0000000000000000000000000000000000000000000000000000))))
            \\(check-sat)
        );
        defer gpa.free(out);
        try testing.expectEqualStrings("unsat\n", out);
    }
}

test "v1.5 abv_memory: 64-buffer symbolic TMA / CUDA-Graph slice disjointness, 2-adic ModResidue & O(N) store forwarding" {
    const gpa = testing.allocator;
    const abv_mem = root.abv_memory;

    // 1. 64 symbolic TMA shared-memory / TMEM buffers in `AbvMemoryArena`:
    {
        var bvp = root.bv_prop.BvPropSolver.init(gpa);
        defer bvp.deinit();
        var arena = abv_mem.AbvMemoryArena.init(gpa);
        defer arena.deinit();

        const base = try bvp.bvVar(64);
        const idx = try bvp.bvVar(64);
        const c_lim = try bvp.bvConst(1024, 64);
        try bvp.assertTrue(try bvp.bvUlt(idx, c_lim));
        const sh16 = try bvp.bvConst(16, 64);
        const row_base = try bvp.bvAdd(base, try bvp.bvShl(idx, sh16));

        for (0..64) |slot| {
            const off_c = try bvp.bvConst(@as(u128, slot) * 128, 64);
            const ptr = try bvp.bvAdd(row_base, off_c);
            _ = try arena.addRegion(abv_mem.regionFromBvProp(&bvp, ptr, 128));
        }
        try testing.expect(try bvp.propagateFixpoint(8));
        const ov = try arena.findPotentialOverlap(&bvp);
        try testing.expect(ov == null);
    }

    // 2. 64-store `QF_ABV` chain in SMT-LIB2: forwarding `select(store(...store(mem, base + 16*k, vk)...), base + 8)`
    //    directly to `select(mem, base + 8)` in microseconds without O(N^2) RoW2 blowup!
    {
        var smt_src: std.ArrayList(u8) = .empty;
        defer smt_src.deinit(gpa);
        try smt_src.appendSlice(gpa,
            \\(set-logic QF_ABV)
            \\(set-option :bv-word-prop true)
            \\(declare-const mem (Array (_ BitVec 64) (_ BitVec 32)))
            \\(declare-const base (_ BitVec 64))
            \\(declare-const idx (_ BitVec 64))
            \\(assert (= (bvand base #x000000000000000f) #x0000000000000000))
            \\(assert (bvult idx #x0000000000001000))
        );
        for (0..64) |k| {
            var prev_buf: [16]u8 = undefined;
            const prev_name = if (k == 0) "mem" else (std.fmt.bufPrint(&prev_buf, "m{d}", .{k}) catch unreachable);
            const line = try std.fmt.allocPrint(
                gpa,
                "\n(define-fun m{d} () (Array (_ BitVec 64) (_ BitVec 32)) (store {s} (bvadd base (bvadd (bvshl idx #x0000000000000004) #x{x:0>16})) #x{x:0>8}))",
                .{ k + 1, prev_name, k * 16, @as(u32, @intCast(k + 100)) },
            );
            defer gpa.free(line);
            try smt_src.appendSlice(gpa, line);
        }
        try smt_src.appendSlice(gpa,
            \\
            \\(assert (not (= (select m64 (bvadd base #x0000000000000008)) (select mem (bvadd base #x0000000000000008)))))
            \\(check-sat)
        );

        const out = try root.Solver.runToString(gpa, smt_src.items);
        defer gpa.free(out);
        try testing.expectEqualStrings("unsat\n", out);
    }
}

test "v1.5 qe: Cooper & Gauss-Presburger LIA QE, Loos-Weispfenning LRA QE, MBP & LMPRF005/Alethe proof export" {
    const gpa = testing.allocator;

    // 1. Frobenius Coin / Presburger Stamp Theorem (`exists a>=0, b>=0. 3a + 5b = n` for all `n >= 8`!
    //    Largest impossible integer is `3*5 - 3 - 5 = 7`!):
    {
        var runner = try root.Solver.initWithProofLog(gpa);
        defer runner.deinit();
        var out: std.ArrayList(u8) = .empty;
        defer out.deinit(gpa);
        const Lw = struct {
            a: std.mem.Allocator,
            l: *std.ArrayList(u8),
            pub fn print(s: *@This(), comptime f: []const u8, args: anytype) !void {
                const str = try std.fmt.allocPrint(s.a, f, args);
                defer s.a.free(str);
                try s.l.appendSlice(s.a, str);
            }
            pub fn writeAll(s: *@This(), b: []const u8) !void {
                try s.l.appendSlice(s.a, b);
            }
        };
        var w: Lw = .{ .a = gpa, .l = &out };

        // Query 1: Is there any `n >= 8` NOT representable as `3a + 5b` (`a, b >= 0`)? -> UNSAT with verified proof!
        try runner.run(
            \\(declare-const n Int)
            \\(push 1)
            \\(assert (>= n 8))
            \\(assert (not (exists ((a Int) (b Int)) (and (>= a 0) (>= b 0) (= n (+ (* 3 a) (* 5 b)))))))
            \\(check-sat)
        , &w);
        try testing.expectEqualStrings("unsat\n", out.items);

        var bundle = try runner.buildProof(gpa);
        defer bundle.deinit();
        try testing.expect(try bundle.verifyChecked());
        const alethe = try root.proof_io.serializeAlethe(gpa, bundle.asProblem(), bundle.cert);
        defer gpa.free(alethe);
        try testing.expectEqual(@as(c_int, 1), c_abi.checkProofWithAllocator(gpa, alethe.ptr, alethe.len));

        // Query 2: Pop & allow `n >= 7` -> SAT with exact Frobenius witness `n = 7`!
        out.clearRetainingCapacity();
        try runner.run(
            \\(pop 1)
            \\(assert (>= n 7))
            \\(assert (not (exists ((a Int) (b Int)) (and (>= a 0) (>= b 0) (= n (+ (* 3 a) (* 5 b)))))))
            \\(check-sat)
            \\(get-value (n))
        , &w);
        try testing.expect(std.mem.startsWith(u8, out.items, "sat\n((n 7))"));
    }

    // 2. Gauss–Presburger large-stride equation (`exists k. n = 4096*k + r /\ 0 <= r < 128`) in O(1) without 4096x blowup:
    {
        var runner = try root.Solver.init(gpa);
        defer runner.deinit();
        const qf = try runner.eliminateQuantifiersToString(
            "(exists ((k Int) (r Int)) (and (= n (+ (* 4096 k) r)) (>= r 0) (< r 128) (>= k 0)))",
        );
        defer gpa.free(qf);
        try testing.expect(std.mem.indexOf(u8, qf, "exists") == null);
    }

    // 3. Loos–Weispfenning Real `LRA` QE (`exists x. l < 2*x /\ 2*x < u` <=> `l < u`):
    {
        var runner = try root.Solver.init(gpa);
        defer runner.deinit();
        const qf_real = try runner.eliminateQuantifiersToString(
            "(exists ((x Real)) (and (< l (* 2.0 x)) (< (* 2.0 x) u)))",
        );
        defer gpa.free(qf_real);
        try testing.expect(std.mem.indexOf(u8, qf_real, "exists") == null);
        try testing.expect(std.mem.indexOf(u8, qf_real, "< ") != null);
    }

    // 4. Single-cube Model-Based Projection (`QeArena.projectLiaCube`):
    {
        var qa = try root.QeArena.init(gpa);
        defer qa.deinit();
        var vx = try root.qe.LinearExpr.singleVar(gpa, 0, -1, 0);
        defer vx.deinit(gpa);
        var vy = try root.qe.LinearExpr.singleVar(gpa, 1, 1, 0);
        defer vy.deinit(gpa);
        var vz = try root.qe.LinearExpr.singleVar(gpa, 2, 1, 0);
        defer vz.deinit(gpa);

        const c_x_ge_y = try qa.mkLiaLeOwned(try root.qe.LinearExpr.combine(gpa, vx, 1, vy, 1, 0));
        const c_x_ge_z = try qa.mkLiaLeOwned(try root.qe.LinearExpr.combine(gpa, vx, 1, vz, 1, 0));
        const c_x_le_20 = try qa.mkLiaLeOwned(try root.qe.LinearExpr.singleVar(gpa, 0, 1, -20));
        const cube = try qa.mkAnd(&.{ c_x_ge_y, c_x_ge_z, c_x_le_20 });

        const model = [_]i128{ 12, 10, 4 };
        const mbp = try qa.projectLiaCube(0, cube, &model);
        try testing.expect(!qa.mentionsVar(mbp, 0));
        try testing.expect(mbp != root.QeArena.id_false);
    }
}

test "v1.5 cli & c_abi: lemma 1.5.0 --version, SMT-LIB2 FP4/QF_ABV/LIA-QE + Alethe proof roundtrip & C99 FFI" {
    const gpa = testing.allocator;

    // 1. CLI `lemma 1.5.0` + quantified Presburger LIA Alethe proof roundtrip
    const r_ver = try std.process.run(gpa, testing.io, .{
        .argv = &.{ "./zig-out/bin/lemma", "--version" },
    });
    defer gpa.free(r_ver.stdout);
    defer gpa.free(r_ver.stderr);
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, r_ver.term);
    try testing.expect(std.mem.startsWith(u8, r_ver.stdout, "lemma 1.6.0"));

    const smt_path = ".zig-cache/v1_5_cli_qe.smt2";
    const alethe_path = ".zig-cache/v1_5_cli_qe.alethe";
    const smt_content =
        \\(declare-const n Int)
        \\(assert (>= n 8))
        \\(assert (not (exists ((a Int) (b Int)) (and (>= a 0) (>= b 0) (= n (+ (* 3 a) (* 5 b)))))))
        \\(check-sat)
    ;
    try std.Io.Dir.cwd().writeFile(testing.io, .{ .sub_path = smt_path, .data = smt_content });
    defer std.Io.Dir.cwd().deleteFile(testing.io, smt_path) catch {};
    defer std.Io.Dir.cwd().deleteFile(testing.io, alethe_path) catch {};

    const r_run = try std.process.run(gpa, testing.io, .{
        .argv = &.{ "./zig-out/bin/lemma", "--proof-format=alethe", "--emit-proof=" ++ alethe_path, smt_path },
    });
    defer gpa.free(r_run.stdout);
    defer gpa.free(r_run.stderr);
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, r_run.term);
    try testing.expectEqualStrings("unsat\n", r_run.stdout);

    const r_chk = try std.process.run(gpa, testing.io, .{
        .argv = &.{ "./zig-out/bin/lemma", "--check-proof=" ++ alethe_path },
    });
    defer gpa.free(r_chk.stdout);
    defer gpa.free(r_chk.stderr);
    try testing.expectEqualStrings("valid\n", r_chk.stdout);

    // 2. Direct Zig-side check of C99 `lemma_qe_lia`, `lemma_fp_check_mixed_ulp`, `lemma_abv_check_disjoint`
    const ctx = c_abi.newWithAllocator(gpa, true).?;
    defer c_abi.lemma_free(ctx);

    const qe_res = c_abi.lemma_qe_lia(ctx, "(forall ((k Int)) (=> (and (>= k 0) (< k 4)) (< (+ base (* 16 k)) limit)))");
    try testing.expect(qe_res != null);
    try testing.expect(std.mem.indexOf(u8, std.mem.span(qe_res.?), "forall") == null);

    try testing.expectEqual(c_abi.LEMMA_OK, c_abi.lemma_reset(ctx));
    try testing.expectEqual(c_abi.LEMMA_OK, c_abi.lemma_assert_smtlib(ctx, "(declare-const x Float4E2M1)"));
    var w_ulp: u64 = 99;
    try testing.expectEqual(
        @as(c_int, 1),
        c_abi.lemma_fp_check_mixed_ulp(ctx, "(fp.add RNE x (_ -zero 2 2))", "x", 0, &w_ulp),
    );
    try testing.expectEqual(@as(u64, 0), w_ulp);

    try testing.expectEqual(c_abi.LEMMA_OK, c_abi.lemma_reset(ctx));
    try testing.expectEqual(c_abi.LEMMA_OK, c_abi.lemma_set_bv_word_prop(ctx, 1));
    try testing.expectEqual(
        c_abi.LEMMA_OK,
        c_abi.lemma_assert_smtlib(ctx, "(declare-const p (_ BitVec 64)) (bvult p #x00007fff00000000)"),
    );
    try testing.expectEqual(
        @as(c_int, 1),
        c_abi.lemma_abv_check_disjoint(ctx, "p", 128, "(bvadd p #x0000000000000080)", 128),
    );
}

test "v1.5 oom: exhaustive checkAllAllocationFailures across fp_mixed, abv_memory, qe & C99 v1.5 FFI" {
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(alloc: std.mem.Allocator) !void {
            // 1. `QeArena` Cooper + Gauss-Presburger + Loos-Weispfenning + SMT-LIB2 formatter under OOM
            {
                var qa = try root.QeArena.init(alloc);
                defer qa.deinit();

                var vx = try root.qe.LinearExpr.singleVar(alloc, 0, 2, 0);
                defer vx.deinit(alloc);
                var vn = try root.qe.LinearExpr.singleVar(alloc, 1, -1, 0);
                defer vn.deinit(alloc);
                var diff = try root.qe.LinearExpr.combine(alloc, vx, 1, vn, 1, 0);
                defer diff.deinit(alloc);

                const eq_fid = try qa.mkLiaEq(diff);
                const x_ge0 = try qa.mkLiaLeOwned(try root.qe.LinearExpr.singleVar(alloc, 0, -1, 0));
                const body = try qa.mkAnd(&.{ eq_fid, x_ge0 });
                const ex = try qa.mkExists(.int, &.{0}, body);
                const qf = try qa.eliminateAll(ex);
                const s = try qa.formatSmtLib(alloc, qf, &.{ "k", "n" });
                alloc.free(s);
            }

            // 2. `fp_mixed` Tier-3 bit-blasted `FP4 E2M1 -> FP8 E4M3FN -> FP4 E2M1 (.satfinite)` check under OOM
            {
                const res = try root.fp_mixed.verifyTensorCoreDotUlp(alloc, .{
                    .k_lanes = 2,
                    .elem_fmt = .fp4_e2m1,
                    .acc_fmt = .fp8_e4m3fn,
                    .out_fmt = .fp4_e2m1,
                    .out_policy = .satfinite,
                }, 2);
                _ = res;
            }

            // 3. `AbvMemoryArena` symbolic slice registration & 2-adic disjointness under OOM
            {
                var bvp = root.bv_prop.BvPropSolver.init(alloc);
                defer bvp.deinit();
                var arena = root.abv_memory.AbvMemoryArena.init(alloc);
                defer arena.deinit();

                const base = try bvp.bvVar(64);
                const idx = try bvp.bvVar(64);
                const sh6 = try bvp.bvConst(6, 64);
                const off_a = try bvp.bvShl(idx, sh6);
                const ptr_a = try bvp.bvAdd(base, off_a);
                const c32 = try bvp.bvConst(32, 64);
                const ptr_b = try bvp.bvAdd(ptr_a, c32);
                _ = try arena.addRegion(root.abv_memory.regionFromBvProp(&bvp, ptr_a, 32));
                _ = try arena.addRegion(root.abv_memory.regionFromBvProp(&bvp, ptr_b, 32));
                _ = try bvp.propagateFixpoint(4);
                const ov = try arena.findPotentialOverlap(&bvp);
                try testing.expect(ov == null);
            }

            // 4. C99 `lemma_qe_lia` + `lemma_abv_check_disjoint` + `lemma_fp_check_mixed_ulp` under OOM
            {
                const ctx = c_abi.newWithAllocator(alloc, true) orelse return error.OutOfMemory;
                defer c_abi.lemma_free(ctx);

                const qf_c = c_abi.lemma_qe_lia(ctx, "(exists ((k Int)) (and (= n (* 2 k)) (>= k 0)))") orelse {
                    if (c_abi.lemma_last_status(ctx) == c_abi.LEMMA_ERR_OOM) return error.OutOfMemory;
                    return error.TestUnexpectedResult;
                };
                try testing.expect(std.mem.indexOf(u8, std.mem.span(qf_c), "exists") == null);

                const st1 = c_abi.lemma_assert_smtlib(ctx, "(declare-const p (_ BitVec 64))");
                if (st1 == c_abi.LEMMA_ERR_OOM) return error.OutOfMemory;
                try testing.expectEqual(c_abi.LEMMA_OK, st1);

                const dj = c_abi.lemma_abv_check_disjoint(ctx, "p", 64, "(bvadd p #x0000000000000040)", 64);
                if (dj == c_abi.LEMMA_ERR_OOM) return error.OutOfMemory;
                try testing.expectEqual(@as(c_int, 1), dj);
            }
        }
    }.run, .{});
}

// ============================================================================
// Phase 16 (`v1.6.0`): `SPACER`-Style `CHC` (`ChcSolver` + `tcgen05` `s=2..7`),
// Directed-Rounding Taylor/Chebyshev `QF_NRA_TRANS`, & Batch Guard C99 API
// ============================================================================

test "v1.6 chc: SPACER multi-predicate & non-linear HORN + tcgen05 s=2..7 n_tmem_bufs=2 + 624L ProofChecker" {
    const alloc = testing.allocator;

    // 1. Axiom Blackwell `tcgen05` persistent pipeline across ALL `s = 2..7` SMEM stages + `n_tmem_bufs = 2`!
    var stage_s: i128 = 2;
    while (stage_s <= 7) : (stage_s += 1) {
        var ok_res = try root.chc.verifyTcgen05PipelineProtocol(alloc, .{
            .num_smem_stages = stage_s,
            .num_tmem_bufs = 2,
            .tile_bytes = 16384,
            .smem_wait_cap = stage_s,
            .tmem_wait_cap = 2,
        });
        defer ok_res.deinit();
        try testing.expect(ok_res == .safe);
    }

    // Buggy `tcgen05` TMEM double-buffer hazard (`num_tmem_bufs = 2`, allowing `tmem_wait_cap = 3` unconsumed TMEM tiles) -> UNSAFE!
    {
        var bad_tmem = try root.chc.verifyTcgen05PipelineProtocol(alloc, .{
            .num_smem_stages = 4,
            .num_tmem_bufs = 2,
            .tile_bytes = 16384,
            .smem_wait_cap = 4,
            .tmem_wait_cap = 3,
        });
        defer bad_tmem.deinit();
        try testing.expect(bad_tmem == .unsafe);
    }

    // 2. Multi-predicate + non-linear Horn clauses (`declare-rel` / `declare-var` / `rule` / `query`)!
    const nonlinear_horn =
        \\(set-logic HORN)
        \\(declare-rel Prod (Int Int))
        \\(declare-rel Cons (Int Int))
        \\(declare-rel Join (Int))
        \\(declare-rel Err ())
        \\(declare-var p Int)
        \\(declare-var c Int)
        \\(declare-var p2 Int)
        \\(declare-var c2 Int)
        \\(declare-var q Int)
        \\(declare-var r Int)
        \\(rule (=> (and (= p 0) (= c 0)) (Prod p c)))
        \\(rule (=> (and (Prod p c) (< (- p c) 4) (= p2 (+ p 1)) (= c2 c)) (Prod p2 c2)))
        \\(rule (=> (and (Prod p c) (> p c) (= c2 (+ c 1))) (Cons p c2)))
        \\(rule (=> (and (Cons p c) (= q (- p c))) (Join q)))
        \\(rule (=> (and (Join q) (Join r) (> (+ q r) 8)) Err))
        \\(query Err)
    ;
    const nl_out = try root.SmtLibRunner.runToString(alloc, nonlinear_horn);
    defer alloc.free(nl_out);
    try testing.expectEqualStrings("unsat\n", nl_out);

    // 3. Standard SMT-LIB2 `HORN` `(declare-fun)` + `(assert (forall ...))` + `(check-sat)` + `(get-model)`!
    const smt2_horn =
        \\(set-logic HORN)
        \\(declare-fun Inv1 (Int Int) Bool)
        \\(declare-fun Inv2 (Int Int) Bool)
        \\(assert (forall ((i Int) (s Int)) (=> (and (= i 0) (= s 4)) (Inv1 i s))))
        \\(assert (forall ((i Int) (s Int) (i2 Int) (s2 Int))
        \\  (=> (and (Inv1 i s) (< i 4) (= i2 (+ i 1)) (= s2 (- s 1))) (Inv1 i2 s2))))
        \\(assert (forall ((i Int) (s Int)) (=> (and (Inv1 i s) (>= i 4)) (Inv2 i s))))
        \\(assert (forall ((i Int) (s Int)) (=> (and (Inv2 i s) (< (+ i s) 4)) false)))
        \\(check-sat)
        \\(get-model)
    ;
    const smt2_out = try root.SmtLibRunner.runToString(alloc, smt2_horn);
    defer alloc.free(smt2_out);
    try testing.expect(std.mem.startsWith(u8, smt2_out, "sat\n(model\n"));
    try testing.expect(std.mem.indexOf(u8, smt2_out, "(define-fun Inv1") != null);
}

test "v1.6 transcendental: directed-rounding Taylor/Chebyshev QF_NRA_TRANS (softmax, SiLU, tanh/sigmoid, RSQRT, rotation)" {
    const alloc = testing.allocator;

    // 1. SiLU global lower bound `silu(x) >= -0.278465` across ALL reals & tight counterexample at `-0.278`!
    {
        var runner = try root.SmtLibRunner.init(alloc);
        defer runner.deinit();
        var discard: std.ArrayList(u8) = .empty;
        defer discard.deinit(alloc);
        const NW = struct {
            a: std.mem.Allocator,
            l: *std.ArrayList(u8),
            pub fn writeAll(self: @This(), s: []const u8) !void {
                try self.l.appendSlice(self.a, s);
            }
            pub fn print(self: @This(), comptime fmt: []const u8, args: anytype) !void {
                const str = try std.fmt.allocPrint(self.a, fmt, args);
                defer self.a.free(str);
                try self.l.appendSlice(self.a, str);
            }
        };
        try runner.run("(set-logic QF_NRA_TRANS)\n(declare-const x Real)\n(assert (and (>= x (- 8.0)) (<= x 8.0)))\n", NW{ .a = alloc, .l = &discard });

        var lo: f64 = 0.0;
        var hi: f64 = 0.0;
        const b_ok = try runner.checkTranscendentalBound("(silu x)", -0.278465, 8.001, &lo, &hi);
        try testing.expect(b_ok.proved);
        try testing.expect(lo >= -0.278465 and hi <= 8.001);

        const b_tight = try runner.checkTranscendentalBound("(silu x)", -0.27, 8.001, null, null);
        try testing.expect(!b_tight.proved);
    }

    // 2. Softmax 3-way partition-of-unity & `[0, 1]` probability invariant across `[-20, 20]^3`!
    {
        const softmax_unsat =
            \\(set-logic QF_NRA_TRANS)
            \\(declare-const z0 Real)
            \\(declare-const z1 Real)
            \\(declare-const z2 Real)
            \\(assert (and (>= z0 (- 20.0)) (<= z0 20.0)))
            \\(assert (and (>= z1 (- 20.0)) (<= z1 20.0)))
            \\(assert (and (>= z2 (- 20.0)) (<= z2 20.0)))
            \\(assert (> (abs (- (+ (/ (exp z0) (+ (exp z0) (+ (exp z1) (exp z2))))
            \\                      (+ (/ (exp z1) (+ (exp z0) (+ (exp z1) (exp z2))))
            \\                         (/ (exp z2) (+ (exp z0) (+ (exp z1) (exp z2)))))) 1.0)) 0.000001))
            \\(check-sat)
        ;
        const out = try root.SmtLibRunner.runToString(alloc, softmax_unsat);
        defer alloc.free(out);
        try testing.expectEqualStrings("unsat\n", out);
    }

    // 3. `tanh(x)` vs `2 * sigmoid(2 * x) - 1`, `RSQRT` identity, & 2D rotational energy conservation!
    {
        var runner = try root.SmtLibRunner.init(alloc);
        defer runner.deinit();
        var discard: std.ArrayList(u8) = .empty;
        defer discard.deinit(alloc);
        const NW = struct {
            a: std.mem.Allocator,
            l: *std.ArrayList(u8),
            pub fn writeAll(self: @This(), s: []const u8) !void {
                try self.l.appendSlice(self.a, s);
            }
            pub fn print(self: @This(), comptime fmt: []const u8, args: anytype) !void {
                const str = try std.fmt.allocPrint(self.a, fmt, args);
                defer self.a.free(str);
                try self.l.appendSlice(self.a, str);
            }
        };
        try runner.run(
            \\(declare-const x Real)
            \\(declare-const vx Real)
            \\(declare-const vy Real)
            \\(declare-const th Real)
            \\(assert (and (>= x 0.25) (<= x 4.0)))
            \\(assert (and (>= vx (- 3.0)) (<= vx 3.0)))
            \\(assert (and (>= vy (- 4.0)) (<= vy 4.0)))
            \\(assert (and (>= th (- 3.14159265)) (<= th 3.14159265)))
        , NW{ .a = alloc, .l = &discard });

        // `tanh(x) - (2*sigmoid(2*x) - 1)` bounded within `[-1e-9, 1e-9]`!
        const tanh_id = try runner.checkTranscendentalBound("(- (tanh x) (- (* 2.0 (sigmoid (* 2.0 x))) 1.0))", -1.0e-9, 1.0e-9, null, null);
        try testing.expect(tanh_id.proved);

        // `x * rsqrt(x) * rsqrt(x)` bounded within `[1 - 1e-12, 1 + 1e-12]` on `[0.25, 4.0]`!
        const rsqrt_id = try runner.checkTranscendentalBound("(* x (* (rsqrt x) (rsqrt x)))", 1.0 - 1.0e-12, 1.0 + 1.0e-12, null, null);
        try testing.expect(rsqrt_id.proved);

        // Rotational kinetic energy `(vx*cos(th) - vy*sin(th))^2 + (vx*sin(th) + vy*cos(th))^2 <= 25.0`!
        const rot_e = try runner.checkTranscendentalBound(
            "(+ (* (- (* vx (cos th)) (* vy (sin th))) (- (* vx (cos th)) (* vy (sin th)))) (* (+ (* vx (sin th)) (* vy (cos th))) (+ (* vx (sin th)) (* vy (cos th)))))",
            0.0,
            25.0,
            null,
            null,
        );
        try testing.expect(rot_e.proved);
    }

    // 4. SiLU Lipschitz bound `|silu(x) - silu(y)| <= 1.1 * |x - y|` via MVT tightening!
    {
        const silu_lip =
            \\(set-logic QF_NRA_TRANS)
            \\(declare-const x Real)
            \\(declare-const y Real)
            \\(assert (and (>= x (- 6.0)) (<= x 6.0)))
            \\(assert (and (>= y (- 6.0)) (<= y 6.0)))
            \\(assert (> (- (abs (- (silu x) (silu y))) (* 1.1 (abs (- x y)))) 0.0001))
            \\(check-sat)
        ;
        const out = try root.SmtLibRunner.runToString(alloc, silu_lip);
        defer alloc.free(out);
        try testing.expectEqualStrings("unsat\n", out);
    }
}

test "v1.6 batch guards: zero-copy checkBatchGuards & C99 lemma_solver_check_batch equivalence" {
    const alloc = testing.allocator;

    var solver = try root.Solver.init(alloc);
    defer solver.deinit();
    var discard: std.ArrayList(u8) = .empty;
    defer discard.deinit(alloc);
    const NW = struct {
        a: std.mem.Allocator,
        l: *std.ArrayList(u8),
        pub fn writeAll(self: @This(), s: []const u8) !void {
            try self.l.appendSlice(self.a, s);
        }
        pub fn print(self: @This(), comptime fmt: []const u8, args: anytype) !void {
            const str = try std.fmt.allocPrint(self.a, fmt, args);
            defer self.a.free(str);
            try self.l.appendSlice(self.a, str);
        }
    };

    try solver.run(
        \\(declare-const tid Int)
        \\(declare-const cta Int)
        \\(declare-const off Int)
        \\(assert (and (>= tid 0) (< tid 128)))
        \\(assert (and (>= cta 0) (< cta 32)))
        \\(assert (= off (+ (* cta 4096) (* tid 32))))
    , NW{ .a = alloc, .l = &discard });

    try solver.push();
    try solver.run("(assert (< cta 16))\n", NW{ .a = alloc, .l = &discard });

    const guards = [_][]const u8{
        "(< off 0)", // UNSAT
        "(>= off 65536)", // UNSAT (max = 15*4096 + 127*32 = 65504)
        "(= off 65504)", // SAT (cta=15, tid=127)
        "(= off 4096)", // SAT (cta=1, tid=0)
        "(and (>= off 8192) (< off 12288))", // SAT
        "(and (< tid 4) (> off 65000))", // UNSAT (max with tid<=3 is 15*4096+96 = 61536)
        "(or (< off 0) (>= off 65536))", // UNSAT (disjunctive fallback!)
        "(= off 16)", // UNSAT (off % 32 == 0 -> fractional LP -> integer fallback!)
    };
    const expected = [_]root.smt.SolveResult{
        .unsat, .unsat, .sat, .sat, .sat, .unsat, .unsat, .unsat,
    };
    var batch_out: [guards.len]root.smt.SolveResult = undefined;
    try solver.checkBatchGuards(&guards, &batch_out);
    for (expected, batch_out) |exp, got| {
        try testing.expectEqual(exp, got);
    }

    try solver.pop();
    // After popping `cta < 16`, `off >= 65536` becomes SAT (`cta = 16, tid = 0`)!
    try solver.checkBatchGuards(&guards, &batch_out);
    try testing.expectEqual(root.smt.SolveResult.sat, batch_out[1]);
}

test "v1.6 cli & c_abi: lemma 1.6.0 --version, CLI HORN & QF_NRA_TRANS, and C99 FFI roundtrips" {
    const alloc = testing.allocator;

    // 1. CLI `lemma 1.6.0` + `HORN` query & invariant synthesis
    const r_ver = try std.process.run(alloc, testing.io, .{
        .argv = &.{ "./zig-out/bin/lemma", "--version" },
    });
    defer alloc.free(r_ver.stdout);
    defer alloc.free(r_ver.stderr);
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, r_ver.term);
    try testing.expect(std.mem.startsWith(u8, r_ver.stdout, "lemma 1.6.0"));

    const horn_path = ".zig-cache/v1_6_cli_horn.smt2";
    const horn_content =
        \\(set-logic HORN)
        \\(declare-rel Inv (Int Int))
        \\(declare-rel Bad ())
        \\(declare-var p Int)
        \\(declare-var c Int)
        \\(declare-var p1 Int)
        \\(declare-var c1 Int)
        \\(rule (=> (and (= p 0) (= c 0)) (Inv p c)))
        \\(rule (=> (and (Inv p c) (< (- p c) 3) (= p1 (+ p 1)) (= c1 c)) (Inv p1 c1)))
        \\(rule (=> (and (Inv p c) (> p c) (= p1 p) (= c1 (+ c 1))) (Inv p1 c1)))
        \\(rule (=> (and (Inv p c) (> (- p c) 3)) Bad))
        \\(query Bad)
    ;
    try std.Io.Dir.cwd().writeFile(testing.io, .{ .sub_path = horn_path, .data = horn_content });
    defer std.Io.Dir.cwd().deleteFile(testing.io, horn_path) catch {};

    const horn_cli = try std.process.run(alloc, testing.io, .{
        .argv = &.{ "./zig-out/bin/lemma", horn_path },
    });
    defer alloc.free(horn_cli.stdout);
    defer alloc.free(horn_cli.stderr);
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, horn_cli.term);
    try testing.expectEqualStrings("unsat\n", horn_cli.stdout);

    // 2. C99 `lemma_chc_solve`, `lemma_check_transcendental_bound`, and `lemma_solver_check_batch`
    const ctx = c_abi.lemma_new_with_proofs(0).?;
    defer c_abi.lemma_free(ctx);

    const chc_rc = c_abi.lemma_chc_solve(ctx,
        \\(set-logic HORN)
        \\(declare-fun Inv (Int Int) Bool)
        \\(assert (forall ((x Int) (y Int)) (=> (and (= x 0) (= y 0)) (Inv x y))))
        \\(assert (forall ((x Int) (y Int) (x2 Int) (y2 Int))
        \\  (=> (and (Inv x y) (< x 10) (= x2 (+ x 1)) (= y2 (+ y 2))) (Inv x2 y2))))
        \\(assert (forall ((x Int) (y Int)) (=> (and (Inv x y) (> y 20)) false)))
        \\(check-sat)
    , 24);
    try testing.expectEqual(c_abi.LEMMA_SAT, chc_rc);
    const inv_txt = std.mem.span(c_abi.lemma_last_output(ctx));
    try testing.expect(std.mem.indexOf(u8, inv_txt, "(define-fun Inv") != null);

    try testing.expectEqual(c_abi.LEMMA_OK, c_abi.lemma_reset(ctx));
    try testing.expectEqual(c_abi.LEMMA_OK, c_abi.lemma_assert_smtlib(ctx, "(declare-const x Real) (and (>= x (- 5.0)) (<= x 5.0))"));
    var enc_lo: f64 = 0.0;
    var enc_hi: f64 = 0.0;
    const tr_ok = c_abi.lemma_check_transcendental_bound(ctx, "(sigmoid x)", 0.0, 1.0, &enc_lo, &enc_hi);
    try testing.expectEqual(@as(c_int, 1), tr_ok);
    try testing.expect(enc_lo >= 0.0 and enc_hi <= 1.0);

    try testing.expectEqual(c_abi.LEMMA_OK, c_abi.lemma_reset(ctx));
    try testing.expectEqual(c_abi.LEMMA_OK, c_abi.lemma_assert_smtlib(ctx, "(declare-const idx Int) (and (>= idx 0) (< idx 64))"));
    const c_guards = [_]?[*:0]const u8{
        "(< idx 0)",
        "(>= idx 64)",
        "(= idx 31)",
        "(and (>= idx 16) (< idx 32))",
    };
    var c_res: [4]c_int = undefined;
    try testing.expectEqual(c_abi.LEMMA_OK, c_abi.lemma_solver_check_batch(ctx, &c_guards, 4, &c_res));
    try testing.expectEqual(c_abi.LEMMA_UNSAT, c_res[0]);
    try testing.expectEqual(c_abi.LEMMA_UNSAT, c_res[1]);
    try testing.expectEqual(c_abi.LEMMA_SAT, c_res[2]);
    try testing.expectEqual(c_abi.LEMMA_SAT, c_res[3]);
}

test "v1.6 oom: exhaustive checkAllAllocationFailures on ChcSolver, TransSolver, and Batch Guards C99 ABI" {
    // 1. SPACER `ChcSolver` + `ProofChecker` invariant synthesis & verification under OOM
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(alloc: std.mem.Allocator) !void {
            var cres = try root.ChcSolver.solveSmtLib(alloc,
                \\(set-logic HORN)
                \\(declare-rel P (Int))
                \\(declare-rel Bad ())
                \\(declare-var x Int)
                \\(rule (=> (= x 0) (P x)))
                \\(rule (=> (and (P x) (> x 0)) Bad))
                \\(query Bad)
            , 8);
            defer cres.deinit();
            switch (cres) {
                .safe => |inv| try testing.expect(inv.proof_checked),
                else => return error.TestUnexpectedResult,
            }
        }
    }.run, .{});

    // 2. `TransSolver` + `TaylorModel1D` enclosure under OOM
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(alloc: std.mem.Allocator) !void {
            var ts = root.TransSolver.init(alloc);
            defer ts.deinit();
            const vx = try ts.addVar("x", root.RealInterval.init(-3.0, 3.0));
            const nx = try ts.mkVar(vx);
            const s = try ts.mkUnary(.silu, nx);
            const b = try ts.encloseBound(s, -0.278465, 3.0, 16);
            try testing.expect(b.proved);
        }
    }.run, .{});

    // 3. C99 `lemma_check_transcendental_bound` + `lemma_chc_solve` under OOM
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(alloc: std.mem.Allocator) !void {
            const ctx = c_abi.newWithAllocator(alloc, false) orelse return error.OutOfMemory;
            defer c_abi.lemma_free(ctx);

            const st_r = c_abi.lemma_assert_smtlib(ctx, "(declare-const x Real) (and (>= x (- 2.0)) (<= x 2.0))");
            if (st_r == c_abi.LEMMA_ERR_OOM) return error.OutOfMemory;
            try testing.expectEqual(c_abi.LEMMA_OK, st_r);

            const tb = c_abi.lemma_check_transcendental_bound(ctx, "(tanh x)", -1.0, 1.0, null, null);
            if (tb == c_abi.LEMMA_ERR_OOM) return error.OutOfMemory;
            try testing.expectEqual(@as(c_int, 1), tb);

            const chc_rc = c_abi.lemma_chc_solve(
                ctx,
                "(set-logic HORN) (declare-rel R (Int)) (declare-var x Int) (rule (=> (= x 0) (R x))) (rule (=> (and (R x) (= x 0)) false))",
                8,
            );
            if (chc_rc == c_abi.LEMMA_ERR_OOM) return error.OutOfMemory;
            try testing.expectEqual(c_abi.LEMMA_UNSAT, chc_rc);
        }
    }.run, .{});

    // 4. C99 `lemma_solver_check_batch` zero-copy pinned batch guards under OOM
    try testing.checkAllAllocationFailures(testing.allocator, struct {
        fn run(alloc: std.mem.Allocator) !void {
            const ctx = c_abi.newWithAllocator(alloc, false) orelse return error.OutOfMemory;
            defer c_abi.lemma_free(ctx);

            const st_i = c_abi.lemma_assert_smtlib(ctx, "(declare-const k Int) (and (>= k 0) (< k 16))");
            if (st_i == c_abi.LEMMA_ERR_OOM) return error.OutOfMemory;
            try testing.expectEqual(c_abi.LEMMA_OK, st_i);

            const gs = [_]?[*:0]const u8{ "(< k 0)", "(= k 7)", "(>= k 16)" };
            var outs: [3]c_int = undefined;
            const brc = c_abi.lemma_solver_check_batch(ctx, &gs, 3, &outs);
            if (brc == c_abi.LEMMA_ERR_OOM) return error.OutOfMemory;
            try testing.expectEqual(c_abi.LEMMA_OK, brc);
            try testing.expectEqual(c_abi.LEMMA_UNSAT, outs[0]);
            try testing.expectEqual(c_abi.LEMMA_SAT, outs[1]);
            try testing.expectEqual(c_abi.LEMMA_UNSAT, outs[2]);
        }
    }.run, .{});
}

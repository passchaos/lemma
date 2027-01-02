# `lemma` (`v1.10.0`)

A standalone, **zero-dependency, pure-Zig (`0.16.0`)** symbolic constraint, incremental exact-rational Dual Simplex (`QF_LRA`/`QF_RDL`/`QF_LIRA`), word-level `QF_ABV`/`QF_AUFBV` array-address and `QF_BV`/`QF_UFBV` pre-simplification & Nelson-Oppen EUF-BV solving, exact incremental integer GMI/FBBT, certified multivariate subresultant-PRS / Sturm algebraic CAD (`QF_NRA`), `SPACER` / `PortfolioChc` Horn-clause invariant-synthesis, multivariate Taylor-model transcendental enclosure & optimization (`QF_NRA_TRANS` / `OMT_TRANS`), quantifier-elimination, and proof-producing CDCL(T) SMT solver library (`src/root.zig`) and CLI (`zig-out/bin/lemma`).

> **Pure-Zig Interface (`v1.7.0`–`v1.10.0`)**: `lemma` exposes idiomatic Zig APIs (`@import("lemma")`) and the standalone static `lemma` CLI binary, with zero C/C99 FFI headers, zero `libc` linkage, and zero external packages in `build.zig.zon`. Propositional/EUF/LIA `UNSAT` certificates and lowered LIA/modular `CHC` `SAFE` invariants are checked by the untouched **624-line** trusted kernel `src/proof.zig` (`<= 700` lines).
>
> **Safety Correction Advisory (`v1.6.0` -> `v1.7.0`)**: Published `lemma v1.6.0` (`2dd1b6c`) contained non-outward rounding/definedness defects in `src/transcendental.zig` (`SiLU` deep-negative tail, subnormal `exp`, negative odd `powNat`, and partial-domain cancellation `log(x) - log(x)`). Blanket `"100% sound outward"` claims for `v1.6.0` are retracted and fixed in `v1.7.0`; see [`docs/safety-advisory-v1.6.md`](docs/safety-advisory-v1.6.md).

## Key Capabilities (`v1.10.0`)

- **Word-level array/BV reasoning (`QF_ABV` / `QF_AUFBV`)**: modular affine-address non-aliasing (2-adic and interval checks), disjoint-bit OR/XOR normalization, and associative byte-slice reconstruction feed select-over-store forwarding and Nelson–Oppen EUF/BV sharing. Checked `LMPRF` production retains the existing bit-level proof path: no unchecked word-level axiom or proof-kernel change. See [paired benchmarks and limitations](docs/benchmark-v1.10.md).
- **Exact coupled polynomial NRA**: bounded 2D–4D coefficient/discriminant/resultant CAD with exact subresultant PRS, recursive primitive GCD squarefree/shared-factor splitting, Sturm isolation and `AlgebraicReal` sign determination. Every production polynomial SAT result requires exact `BigRat` / `AlgebraicReal` certification, not a floating-point candidate or Krawczyk box alone. Exhausted budgets and unhandled nullification fail closed with `unknown`. The exact NLSAT adapter is `solveExactCad`; the legacy binary64 `MultiPoly` projection helpers remain heuristic, and exact PRS coefficients are never rounded back through that representation.
- **Exact incremental integer feasibility**: generalized GMI cuts, integer FBBT, provenance-aware warm-basis push/pop branch-and-bound, and inclusion-minimal Farkas conflicts for infeasible LP leaves. Available through `RationalSimplex.solveMixedIntegerIncremental`, `LiaSolver.solveIntegerIncremental`, and SMT-LIB `QF_LIA` / `QF_LIRA`. Integer support cores are not new trusted-kernel certificates, and their unions need not be inclusion-minimal.
- **Scope hygiene**: duplicate in-scope datatype declarations return `DuplicateSymbol`; datatype re-declaration after pop is preserved; integer and transcendental optimization objectives and MaxSMT soft clauses follow push/pop scopes, and popped scopes invalidate cached optimization outcomes. Inner `define-fun` shadowing takes precedence over outer BV constants. Nested multi-pop and exhaustive allocation-failure regressions cover owned objective terms and output failures.
- **Read-only model inspection**: `get-value`, `get-model` and `evalModelValueToString` use a const model view and concrete recursive interpretation, never solver lowering, fresh SAT variables or assertions. Bool, exact Int/Real, full-width 1–128-bit BV, lexical `let`/`define-fun`, UF, arrays, strings, datatypes and FP values share the winning witness. Query-local scratch (including AIG evaluation) cannot change retained SAT/LIA/BV/EUF models; allocation-failure tests verify immutability. Datatype testers also read retained discriminator tags when no constructor application exists; unexpanded datatype values retain their EUF identities and structural equality requires every constructor field. User-defined theory-prefixed names are resolved before theory dispatch, and IEEE FP comparisons support adjacent multi-argument chains. Every positive push/pop invalidates the pending result, including non-OMT engines. MaxSMT penalties saturate at `u64::max`; that cap does not justify hardening or an exact-sum penalty bound. Integer OMT retains exact ordering by falling back when an RC2 decomposition would exceed the cap.
- **Isolated OMT/MaxSMT solves**: each optimization runs in temporary solver scopes; RC2 hardening, penalty bounds and lexicographic fixes never become caller assertions. Tracked `:named` assertions and `check-sat-assuming` literals remain hard constraints throughout optimization. Both the SMT-LIB runner and direct Zig optimizers retain the exact winning SAT/LIA/BV witness for model queries after rollback; later mutations, solves or reset invalidate it. UNSAT cores are rebuilt on the clean hard problem. When soft clauses and integer objectives coexist, the optimal soft penalty is fixed before lexicographic integer optimization. RC2 keeps using unconditional root bounds; scoped-only bounds may use the fallback search.
- **Alethe integrity**: bundled certificates are verified and their complete text must byte-match the canonical rendering, including whitespace. Unbundled propositional proofs use a strict line-oriented parser: balanced complete commands, unique assumption/step labels, `:rule rup`, backward-only premise references (nonempty if explicitly supplied), and no commands after the final empty clause. Forged rules, unknown keywords, trailing tokens and stripped-bundle tampering are rejected. The trusted kernel is unchanged.
- **Known declaration limitation**: an inner `declare-const` shadowing an outer `define-fun` of a different sort can still return a clean `TypeMismatch`. This inverse-shadowing case remains unsupported; it is not claimed fixed by the `define-fun`-over-constant hygiene change.
- **Lazy BV model reconstruction**: unlowered array-address AIG cones are evaluated exactly in topological order, completing only unassigned inputs rather than inventing gate values. Dense shared carry/multiply DAGs take linear evaluation time, with no model-query allocations or stale cache across scopes.

- **Complete FP `satfinite` `.bv` & Exact Scientific `BigRat` Closure (`v1.9.0`, `src/fp.zig`, `src/rational_simplex.zig`, `src/smtlib.zig`)**: Exact signed/unsigned bitvector-to-FP `to_fp_sat` / `to_fp_unsigned_sat` saturation (`±max_finite`, never `±Inf`) across all 7 FP formats (`FP4 E2M1`, `FP8 E4M3FN`, `FP8 E5M2`, `BF16`, `F16`, `F32`, `F64`) × all 5 IEEE-754 rounding modes (`RNE`/`RNA`/`RTP`/`RTN`/`RTZ`), verified `0` mismatches against Python `Fraction`; plus exact arbitrary-precision scientific-notation `BigRat` parsing (`1.0e-400`, `1e-17`, `-2.5e350`) with zero lossy `f64` fallback.
- **Incremental Push/Pop Exact-Rational Dual Simplex + Bound Propagation & Minimal Farkas IIS (`v1.9.0`, `src/rational_simplex.zig`, `src/lia.zig`, `src/smtlib.zig`)**: Persistent warm-basis `RationalSimplex` (`push()` / zero-alloc `pop()` with lazy Steinitz basis exchange), row-level exact bound propagation (`propagateBounds`), verified inclusion-minimal Farkas UNSAT-core extraction (`extractMinimalFarkasConflict`, strictly checked via `verifyFarkasCertificate`), and `QF_LRA` persistent warm-basis CDCL(T) integration (**`4.56×`** faster on 16-var 32-probe tiling schedules and **`1.66×`** end-to-end SMT-LIB2 `QF_LRA` `push`/`pop` in `ReleaseSafe`; minimal 25->3 IIS in **`961.1 µs`**).
- **Word-Level `QF_BV` / `QF_UFBV` Structural Pre-Simplifier + Nelson-Oppen EUF-BV Combination (`v1.9.0`, `src/bv_simplify.zig`, `src/smt.zig`, `src/smtlib.zig`)**: Hashconsed `1..128`-bit `BvSimplifier` (`BvDomain` known-bits × unsigned/signed intervals, `concat`/`extract`/`zero_extend`/`sign_extend` slicing & low-bit ring pushdown, shift/mask/power-of-two `mul`/`udiv`/`urem` folding, wrapping `mod 2^w` linear cancellation + 2-adic GCD + odd-inverse reduction, verified on 4-bit exhaustive + 64-bit differential oracles with `0` mismatches) + bidirectional Nelson-Oppen EUF-BV equality & congruence-inferred disequality sharing sound under `push`/`pop` and `check-sat-assuming` (**`3,805.8×`** on 64-bit strided-multiplier `QF_BV` cancellation and **`2,729.7×`** on `QF_UFBV` strided-multiplier TMA/egraph rewrite guards in `ReleaseSafe`).
- **Exact Infinite-Precision Rational Simplex & Mixed `QF_LIRA` (`v1.8.0`, `src/rational_simplex.zig`)**: Overflow-free `BigInt`/`BigRat` (`i128`/`i256` inline fast path promoting seamlessly to `std.math.big.int.Managed` limbs mid-pivot), infinitesimal `DeltaRat` strict/non-strict Dutertre–de Moura General Simplex with Bland anti-cycling, independently verified concrete primal witnesses (`verifyPrimalWitness`) & exact Farkas UNSAT certificates (`verifyFarkasCertificate`), exact `QF_LRA`/`QF_RDL` decimal & fraction arithmetic (`524288 + (1+2^-52)`, 1022-digit dyadics, `1/3 + 1/6 == 1/2`, `6×6` Hilbert in **`106.8 µs`**, `8D` Klee–Minty Farkas UNSAT in **`31.0 µs`**), and mixed `Int`+`Real` `QF_LIRA` (`to_real`, `to_int`, `is_int` + exact GMI cuts & Branch-and-Bound in **`90.2 µs`**).
- **Certified Univariate Algebraic Real Root Isolation (`v1.8.0`, `src/algebraic_real.zig`)**: Exact $\mathbb{Q}[x]$ `RatPoly`, `squareFree` multiplicity deflation, `SturmChain` root isolation, exact `signOfPoly`, complete exact Tarski–Sturm univariate `QF_NRA` decision procedure (`(x^2 - 2)^2 == 0` singular-Jacobian tangent roots + exact `(1+2^-27)^2` substitution), and decoupled multivariate `ExactMultiPoly` interval refinement (`sqrt(2) + sqrt(3) < 3.15` in **`356.7 µs`**).
- **Word-Level Modular `QF_BV` & Finite-Array `ChcSolver` + Parallel `PortfolioChc` (`v1.7.0`, `src/chc.zig`)**: Extends `(set-logic HORN)` with word-level `(_ BitVec w)` (`1 <= w <= 64`) wraparound `bvadd`/`bvsub`, exact sign-filling `bvashr` / `bvshl` / `bvlshr` / `bvudiv` / `bvurem`, 1-bit `(bvxor phase #b1)` parity, simultaneous lexical `let` & scoped `forall`/`exists` (shadowing 0-arity predicates), sort-checked `=`/`distinct`, finite `(Array (_ BitVec idx) (_ BitVec elem))` scalarization (`idx <= 4` with source-signature `get-model` lifting; `idx > 4` and unsupported non-linear BV ops fail closed with `UnsupportedChcConstruct`), `DivHalfspace` modular congruence invariants (`2*S | gk - S*phase - stage - c0` across multi-chunk `K % S != 0` Blackwell TMA/`mbarrier` loops in **`323.1 ms`**), complete initial-to-bad `unsafe` witness traces, and 4-strategy multi-thread `PortfolioChc` (`dual_farkas_modular`, `bmc_kind`, `mbp_spacer`, `interp_spacer`).
- **Multivariate `TaylorModelND` (`2D`–`6D`) & Tri-State `OMT_TRANS` (`v1.7.0`, `src/transcendental.zig`)**: Outward-rounded `binary64` `RealInterval`, `TaylorModel1D`, quadratic 2D–6D `TaylorModelND` (`c0 + g^T d + d^T H d + rem` with Bernstein vertex/edge hull bounds and sound `>= 7D` interval fallback), definedness-preserving DAG telescoping, and tri-state `(minimize ...)` / `(maximize ...)` (`OptStatus = { sat, unsat, unknown }`, returning `sat` only with a point-verified feasible witness where all subterms are totally defined) — certifying Elen 2D `sin`/`cos`/`tanh` Lyapunov/CBF stability in **`7.42 ms`**, `SiLU` global minimum brackets (`tol = 1e-6`) in **`769.1 µs`**, 4-variable Online Softmax rescaling equivalence in **`14.98 µs`**, and 5-variable non-canceling Softmax perturbation enclosures in **`11.71 ms`**.
- **Parallel Multi-Thread Batch Guard Engine (`v1.7.0`, `Solver.checkBatchGuardsParallel`)**: Combines 2-pass exact rational FBBT row-bound propagation, lock-free `FastGuardLexer`, lazy per-worker `SparseTableau` cloning on `std.heap.smp_allocator`, and a persistent per-`Solver` worker pool to evaluate 1,024-guard compiler saturation batches in **`1.69 ms` (`1.648 µs/guard`, `5.62×` faster than `v1.7.0` 1-thread `checkBatchGuards` on 8 ARM64 threads)** and 256-guard batches in **`316.0 µs` (`1.234 µs/guard`)**, with exact sequential fallback for disjunctive/non-LIA guards.
- **Delayed Model-Based Theory Combination (`DTC` Filter, `v1.7.0`, `src/smt.zig` & `src/euf.zig`)**: Eliminates spurious $O(N^2)$ Nelson-Oppen interface splits on `Int` constants when no uninterpreted function applications, arrays, datatypes, strings, or quantifiers are active unless an explicit EUF disequality links their classes.
- **Hardware TensorCore `QF_FP`, `QF_ABV` Memory Regions & Exact `LIA`/`LRA` QE (`v1.5.0`–`v1.6.0`)**: `FP4 E2M1` / `FP8 E4M3FN` / `FP8 E5M2` / `BF16` / `F16` / `F32` / 106-bit `F64` FMA & `NVFP4` `0-ULP` (`43.6 ns`), `AbvMemoryArena` (`357.7 µs` 64-store `QF_ABV`, `827 ns` 64-buffer sweep), and Dual Cooper + Gauss–Presburger `LIA` QE (`1.50 µs`) + Loos–Weispfenning `LRA` QE with `LMPRF005` & Carcara `Alethe` proofs.
- **Word-Level `1..128`-Bit `QF_BV`, `O(Δ)` `push()`/`pop()`, Gröbner `NLSAT` & Core-Guided `RC2` (`v1.0`–`v1.4`)**: `word_bv_opt` modular congruence + Euclidean `udiv`/`urem`, warm `SparseTableau` (`5.01 µs`), `O(Δ)` `BvPropSolver` (`615 ns`), CSR+CSC + MIR `QF_LIA` (`474.2 µs`), Gröbner + CAD `NLSAT`, `CodeTree` E-matching + `MBQI`, `QF_SLIA` Brzozowski DFA, `QF_DT`, and Stratified `RC2` MaxSAT/OMT.

## Pure-Zig Library Usage & Standalone CLI (`zig-out/bin/lemma`)

```zig
const std = @import("std");
const lemma = @import("lemma");

pub fn example(gpa: std.mem.Allocator) !void {
    // 1. Multi-chunk 64-bit QF_BV TMA + mbarrier (phase ^ 1) wraparound CHC (lowered LIA proof checked by 624L ProofChecker)
    var chc_res = try lemma.verifyMultiChunkMbarrierWrapProtocol(gpa, .{
        .num_stages = 5,
        .full_k_tiles = 17, // 17 % 5 != 0 across outer chunks
        .bv_width = 64,
        .reset_stage_on_chunk = false,
    }, 4);
    defer chc_res.deinit();
    std.debug.assert(chc_res.result == .safe and chc_res.result.safe.proof_checked);

    // 2. Tri-State Certified Transcendental Global Optimization (OMT_TRANS)
    var solver = try lemma.Solver.init(gpa);
    defer solver.deinit();
    try solver.assertSmtlib("(declare-const x Real) (assert (and (>= x (- 4.0)) (<= x 4.0)))");
    var opt = try solver.optimizeTranscendental("(silu x)", .minimize, null, null);
    defer opt.deinit(gpa);
    std.debug.assert(opt.status == .sat and opt.feasible and opt.opt_bounds.contains(-0.27846454276));

    // 3. Parallel 8-Thread Compiler Saturation Guard Batch
    try solver.reset();
    try solver.assertSmtlib(
        "(declare-const cta Int) (declare-const tid Int) (declare-const off Int) " ++
            "(assert (and (>= cta 0) (< cta 16) (>= tid 0) (< tid 128) (= off (+ (* cta 4096) (* tid 32)))))",
    );
    const guards = [_][]const u8{ "(< off 0)", "(= cta 7)", "(>= off 65536)" };
    var out: [3]lemma.smt.SolveResult = undefined;
    try solver.checkBatchGuardsParallel(&guards, &out, 8); // .{ .unsat, .sat, .unsat }
}
```

```bash
# Build pure-Zig CLI -> zig-out/bin/lemma
zig build -Doptimize=ReleaseSafe

# Version (`lemma 1.10.0`), parallel HORN/SMT portfolio, and OMT_TRANS optimization
./zig-out/bin/lemma --version
./zig-out/bin/lemma --portfolio=4 horn_ring.smt2
./zig-out/bin/lemma omt_trans_query.smt2

# Emit & verify backward-cone trimmed LMPRF005 or Alethe proofs on standard SMT UNSAT queries
./zig-out/bin/lemma --proof-format=lmprf --emit-proof=out.lmprf unsat_query.smt2
./zig-out/bin/lemma --check-proof=out.lmprf                              # prints "valid" (exit 0)
./zig-out/bin/lemma --proof-format=alethe --emit-proof=out.alethe unsat_query.smt2
./zig-out/bin/lemma --check-proof=out.alethe                             # prints "valid" (exit 0)
```

## Architecture & Compiled Module Closure (`0` External Deps)

| Module | File(s) | Responsibility |
| --- | --- | --- |
| **Public Root & CLI** | `src/root.zig`, `src/cli.zig`, `src/cli_runner.zig` | Pure-Zig `lemma` module (`v1.10.0`), `Solver` (`SmtLibRunner`), `verifyProofBuffer`, and standalone static `lemma` CLI / REPL. |
| **Trusted Proof Kernel (`624L`)** | `src/proof.zig`, `src/proof_io.zig` | **Untouched 624-line** (`<= 700L`) kernel (`ProofChecker.verifyChecked`) + `LMPRF005` / `LEMMA-PROOF-V5` / `Alethe` serialization & `verifyProofBuffer`. |
| **Incremental Exact Rational Simplex & Algebraic Real CAD (`v1.8.0`–`v1.10.0`)** | `src/rational_simplex.zig`, `src/algebraic_real.zig` | Warm-basis `BigInt`/`BigRat`/`DeltaRat` Dual Simplex, integer GMI/FBBT/B&B, minimal Farkas IIS, exact multivariate PRS projection, Sturm lifting and algebraic sign/witness certification. |
| **Word-Level `QF_BV` / `QF_UFBV` Simplifier (`v1.9.0`)** | `src/bv_simplify.zig` | Hashconsed `1..128`-bit `BvSimplifier` (`BvDomain`, slicing, shift/mask/pow2 folding, wrapping `mod 2^w` linear cancellation & 2-adic GCD) + `solveBvPropWordFallback`. |
| **`PortfolioChc` & `QF_BV`/Array `CHC`** | `src/chc.zig`, `src/interpolant.zig` | Word-level `QF_BV` (`<= 64b`) + finite `Array` (`idx <= 4`) `ChcSolver`, `DivHalfspace` modular invariants, 4-strategy multi-thread `PortfolioChc`, `SPACER` MBP-PDR, and Craig interpolation. |
| **`TaylorModelND` & `OMT_TRANS`** | `src/transcendental.zig` | Outward-rounded `RealInterval`, `TaylorModel1D`, 2D–6D quadratic `TaylorModelND` (Bernstein hull), MVT difference enclosures, `HC4`, and tri-state `TransSolver.optimize` (`minimize`/`maximize`). |
| **Sparse Simplex, `QF_LIA` & Parallel Batch** | `src/simplex.zig`, `src/lia.zig`, `src/smt.zig`, `src/smtlib.zig` | CSR+CSC `SparseTableau` (`cloneWithAllocator`), 2-pass exact `Rat` FBBT, `c-MIR`/`k-MIR`, Gomory/Hermite cuts, `checkBatchGuards` (`1T`), and `checkBatchGuardsParallel` (`8T` `1.648 µs/guard`). |
| **Symbolic Arena, Analyzer, 0-1 ILP & Helpers** | `src/expr.zig`, `src/analyzer.zig`, `src/ilp.zig`, `src/compiler.zig` | Hashconsed `ExprArena`, signed 128-bit `Interval × Modular` `Analyzer`, 0-1 `IlpSolver`, and TMA/`mbarrier`/view-injectivity verifiers. |
| **Exact `LIA` / `LRA` Quantifier Elimination** | `src/qe.zig` | Positive-NNF Dual Cooper + Gauss–Presburger `LIA` QE, `projectLiaCube` MBP, and Loos–Weispfenning `LRA` virtual substitution. |
| **Mixed-Precision `QF_FP` & Alive2 Prover** | `src/fp.zig`, `src/fp_mixed.zig`, `src/alive.zig` | `FP4 E2M1`, `FP8 E4M3FN`/`E5M2`, `BF16`, `F16`, `F32`, 106-bit two-limb `F64` FMA, `SoftFloat`, `FpAbsVal`, and `0-ULP` rule verifier. |
| **`QF_ABV` Memory & `1..128`-Bit `QF_BV`** | `src/abv_memory.zig`, `src/arrays.zig`, `src/word_bv_opt.zig`, `src/bv_prop.zig`, `src/bv.zig`, `src/bv_opt.zig`, `src/bv_sls.zig` | `AbvMemoryArena`, McCarthy arrays, $\mathbb{Z}/2^w\mathbb{Z}$ `AffinePoly16`, `Known-Bits × Interval × ModResidue` `BvPropSolver`, AIG bit-blasting, and `bv2nat`/`int2bv` bridge. |
| **CDCL SAT, EUF/DTC, Datatypes, Quantifiers, Strings, NLSAT & OMT** | `src/sat.zig`, `src/inprocess.zig`, `src/portfolio.zig`, `src/euf.zig`, `src/datatypes.zig`, `src/quant.zig`, `src/mbqi.zig`, `src/strings.zig`, `src/poly.zig`, `src/nlsat.zig`, `src/nia.zig`, `src/omt.zig` | CaDiCaL-grade CDCL + parallel `PortfolioSolver`, LCA `EUF` with DTC disequality filter, `QF_DT`, `CodeTree` E-matching + `MBQI`, `QF_SLIA` DFA, Gröbner + CAD `NLSAT`, and `RC2` MaxSAT/OMT. |

## Building, Testing & Benchmarking

```bash
zig fmt --check src/ bench/ build.zig build.zig.zon
zig build test --summary all
zig build test -Doptimize=ReleaseSafe --summary all
zig build bench -Doptimize=ReleaseSafe -- --v110
zig build bench -Doptimize=ReleaseFast # historical full microbenchmark suite
```

See [`docs/benchmark-v1.10.md`](docs/benchmark-v1.10.md), [`docs/benchmark-v1.9.md`](docs/benchmark-v1.9.md), [`docs/benchmark-v1.8.md`](docs/benchmark-v1.8.md), [`docs/benchmark-v1.7.md`](docs/benchmark-v1.7.md), [`docs/safety-advisory-v1.6.md`](docs/safety-advisory-v1.6.md), and [`docs/benchmark-v1.0.md`](docs/benchmark-v1.0.md)–[`docs/benchmark-v1.6.md`](docs/benchmark-v1.6.md) for paired `ReleaseSafe`/`ReleaseFast` latencies, warm-state amortization notes, audit verification results, and scope/limitations.

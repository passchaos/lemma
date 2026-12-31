# `lemma v1.8.0` (Phase 18) Benchmark & Verification Report

## Environment & Compiled Closure (`v1.8.0`)

- **Compiler**: `/nav_env/tmp/opencode/zig-aarch64-linux-0.16.0/zig` (`0.16.0`, `aarch64-linux`, 12 logical ARM64 cores)
- **External Dependencies (`build.zig.zon`)**: **None (`0`)** — pure Zig `std` only; zero `libc` linkage; zero C ABI targets.
- **New `v1.8.0` Modules (`src/root.zig`, `pub const version = "1.8.0"`)**:
  - `src/rational_simplex.zig`: Arbitrary-precision `BigInt` (`i128` inline fast path promoting seamlessly to `std.math.big.int.Managed` heap limbs on overflow and auto-demoting on GCD reduction), exact reduced `BigRat` (`i256` fast path promoting cleanly to `BigInt.big`), infinitesimal `DeltaRat` (`q + eps * delta`), sparse Dutertre–de Moura General Simplex with Bland anti-cycling (`RationalSimplex`), independent primal witness verifier (`verifyPrimalWitness`), independent Farkas UNSAT certificate verifier (`verifyFarkasCertificate`), and exact Mixed-Integer `QF_LIRA` (`solveMixedInteger` with exact Gomory Mixed-Integer cuts and Branch-and-Bound).
  - `src/algebraic_real.zig`: Exact rational univariate polynomial ring `RatPoly` ($\mathbb{Q}[x]$), `SturmChain` exact root counting, `squareFree` multiplicity deflation, degree-2 exact rational discriminant shortcut & integer-root snapping, certified `AlgebraicReal` isolating intervals with exact `signOfPoly` & `compare`, complete exact Tarski–Sturm univariate decision procedure (`solveUnivariateSystem`), and exact sparse multivariate `ExactMultiPoly` + `solveDecoupledAlgebraicSystem` (fixpoint exact rational substitution + exact `BigRat` interval refinement over isolated root boxes).
- **Trusted Proof Kernel (`src/proof.zig`)**: **624 lines** (SHA-256 `7e8252fc9507fd3d56d180fbff40951835e204aafcae1322c44952120e0ead6c`, strictly untouched).

---

## Phase 18 (`v1.8.0`) Raw `ReleaseFast` Measurements

Command:
```bash
CUDA_VISIBLE_DEVICES="" zig build -Doptimize=ReleaseFast
CUDA_VISIBLE_DEVICES="" ./zig-out/bin/lemma-bench
```

### 1. Exact Infinite-Precision `RationalSimplex` & `QF_LRA` / `QF_LIRA` (`src/rational_simplex.zig`, `src/smtlib.zig`)

| Workload | Iters | Latency (`µs/op`) | Latency (`ns/op`) | Notes |
| --- | ---: | ---: | ---: | --- |
| `RationalSimplex 6x6 Hilbert Exact Witness` | 500 | `106.807` | `106,806.5` | Ill-conditioned $H_6 x = b$ ($H_{i,j} = \frac{1}{i+j+1}$), exact `BigRat` witness $x = [1..6]$ independently verified via `verifyPrimalWitness` |
| `RationalSimplex 8D Klee-Minty Farkas UNSAT` | 1,000 | `30.950` | `30,949.8` | 8D Klee–Minty polytope + strict infeasible cut $x_7 > 5^7$, independently verified via `verifyFarkasCertificate` |
| `SMT-LIB2 QF_LRA Exact BigRat (2^-52 & 1/3+1/6)` | 500 | `50.772` | `50,771.9` | Full SMT-LIB2 parse + exact `BigRat` refutation of $524288 + (1 + 2^{-52}) = 524289$ + SAT witness for $\frac{x}{3} + \frac{x}{6} = 0.5$ |
| `SMT-LIB2 QF_LIRA Mixed Int+Real GMI/B&B` | 500 | `90.172` | `90,171.8` | Mixed `Int` + `Real` (`to_real`, `to_int`, `is_int`), GMI + Branch-and-Bound UNSAT (`k + x > 0.5, x < 0.25, k <= 0.5`) & SAT (`to_int(x) == 3 /\ not is_int(x) /\ x > 3.25`) |

### 2. Exact `AlgebraicReal` Sturm Root Isolation & `QF_NRA` (`src/algebraic_real.zig`, `src/smtlib.zig`)

| Workload | Iters | Latency (`µs/op`) | Latency (`ns/op`) | Notes |
| --- | ---: | ---: | ---: | --- |
| `SMT-LIB2 QF_NRA Sturm Tangent & sqrt(2)+sqrt(3)` | 200 | `356.701` | `356,700.8` | Multiplicity-2 tangent root $(x^2 - 2)^2 = 0 \land x > 0 \land x^3 - 3x < 0$ (singular Jacobian $J = 0$) + decoupled multivariate $\sqrt{2} + \sqrt{3} < 3.15$ |

### 3. Standing Phase 17 Regression Check (Same Run, `ReleaseFast`)

| Workload | Latency (`µs/op`) | Notes |
| --- | ---: | --- |
| `CHC 64b TMA s=5 K=17 (phase^1) Wrap+ProofCheck` | `302,658.336` | `302.66 ms` (`624L` `ProofChecker` verified) |
| `4D FlashAttn Softmax Exact DAG Cancel (v1.7)` | `15.004` | Exact 4-variable telescoping `[0, 0]` |
| `OMT_TRANS SiLU Global Min Bracket (v1.7)` | `767.811` | Tri-state `sat`, verified feasible witness |
| `1024-Guard Batch (v1.7 Parallel 8T)` | `1,336.562` | **`1.305 µs/guard`** (`6.70×` vs `1T` sequential) |

---

## Verification & Soundness Summary (`v1.8.0`)

- **Self-Certifying Exact Rational Linear Engine**: Every `.sat` returned by `RationalSimplex` is independently checked by `verifyPrimalWitness` in exact `BigRat`; every `.unsat` is independently checked by `verifyFarkasCertificate` ($\lambda > 0$, $\sum \lambda_i A_i = 0$, contradicted constant/strictness). Reachable variable closure (`computeReachableNraVars`) prevents retired `check-sat-assuming` or inactive `ite` `DivVarDef`/`realToFreshVar` auxiliary equations from constraining active queries.
- **Complete Univariate & Decoupled Multivariate `QF_NRA`**: `solveUnivariateSystem` decides arbitrary finite conjunctions over $\mathbb{Q}[x]$ via `squareFree` deflation + exact `SturmChain` root isolation + exact `signOfPoly`; `solveDecoupledAlgebraicSystem` resolves univariate linear rational equalities by exact fixpoint substitution and certifies/refutes decoupled multivariate inequalities by exact `BigRat` interval refinement (failing closed to `.unknown` on uncertified coupled multivariate equalities).
- **Standing Gates**: `zig fmt --check`, `git diff --check`, fresh-cache Debug & ReleaseSafe `zig build test` (`134/134`, including exhaustive `std.testing.checkAllAllocationFailures` OOM sweeps across `BigInt` mid-pivot promotion, `QF_LRA`, `QF_LIRA`, and `QF_NRA` Sturm), `937/937` primitive boundary corpus, and `816/816` CHC FSM oracle runs.

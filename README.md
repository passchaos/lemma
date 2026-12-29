# `lemma` (`v1.0.0`)

A standalone, **zero-dependency Zig 0.16.0** symbolic constraint, invariant-synthesis, and proof-producing CDCL(T) SMT solver library, standalone CLI (`zig-out/bin/lemma`), and zero-overhead incremental C99 ABI library (`zig-out/lib/liblemma.a`, `zig-out/lib/liblemma.so`, `zig-out/include/lemma.h`, **`v1.0.0`**).

`lemma` is engineered for deterministic, sub-microsecond to millisecond compiler & GPU schedule verification, word-level 64/128-bit `QF_BV` propagation & local search, **full SMT-LIB2 `QF_FP` (`Float16`/`Float32`/`Float64` + `FP8`/`BF16`, `RNE`/`RNA`/`RTP`/`RTN`/`RTZ`, `fp.sqrt`/`fp.fma`/`fp.div`) with hybrid `FpAbsVal` nanosecond pruning + 0-ULP `SoftFloat` + bit-exact AIG lowering**, Z3-grade Model-Based Quantifier Instantiation (`MBQI`), **preprocessed multivariate `NLSAT` Cylindrical Algebraic Decomposition (`QF_NRA`/`QF_NIA`)**, CaDiCaL-grade SAT inprocessing, Theory of Strings & Regular Expressions (`QF_S`/`QF_SLIA`), Craig interpolation & unbounded IC3/PDR Constrained Horn Clause (`CHC`) safety synthesis, Algebraic Datatypes (`QF_DT`), first-class Arrays & 64-bit Pointer-Offset Memory (`QF_AX`/`QF_AUFLIA`/`QF_ABV` + `as const`), Core-Guided `RC2` Weighted MaxSAT & Optimization Modulo Theories (OMT), Proof-Producing Gomory/Hermite Cutting-Plane `QF_LIA`, and parallel proof-producing SMT solving with binary (`LMPRF005`), text (`LEMMA-PROOF-V5`), and Carcara/SMT-LIB `Alethe` proof export — verified by an untouched **624-line** (`< 700`-line) `ProofChecker` kernel.

## Standalone CLI (`zig-out/bin/lemma`) & Incremental C99 ABI (`liblemma`)

```bash
# Build CLI + C99 static/shared libraries -> zig-out/bin/lemma, zig-out/lib/liblemma.{a,so}, zig-out/include/lemma.h
zig build

# Solve SMT-LIB2 file or interactive stdin REPL (QF_FP, QF_NRA, QF_BV, QF_ABV, QF_SLIA, QF_UFDTLIA, UFLIA, OMT, ...)
./zig-out/bin/lemma problem.smt2
./zig-out/bin/lemma --timeout-ms=5000 --portfolio=4 --stats problem.smt2

# Emit binary (LMPRF005) or standard Carcara-compatible Alethe S-expression proofs & verify with 624-line ProofChecker!
./zig-out/bin/lemma --emit-proof=out.lmprf unsat_query.smt2
./zig-out/bin/lemma --check-proof=out.lmprf                              # prints "valid" (exit 0)
./zig-out/bin/lemma --portfolio=4 --proof-format=alethe --emit-proof=out.alethe unsat_query.smt2
./zig-out/bin/lemma --check-proof=out.alethe                             # prints "valid" (exit 0)
```

```c
/* Embed from C99 / C++ / Rust / Python ctypes / MLIR / LLVM with zero runtime dependencies (`ldd -> statically linked`) */
#include "lemma.h"

LemmaContext *ctx = lemma_new();
lemma_assert_smtlib(ctx, "(declare-const x Int) (declare-const y Int)");
lemma_assert_smtlib(ctx, "(= (+ x y) 10)");
lemma_assert_smtlib(ctx, "(>= x 3)");

/* Sub-microsecond (`0.61 us`) zero-reparse incremental assumptions + model query */
const char *assumps[1] = { "(= x 4)" };
if (lemma_check_sat_assuming(ctx, assumps, 1) == LEMMA_SAT) {
    const char *vy = lemma_get_model_value(ctx, "y"); /* "6" */
}

/* Stateful `lemma_push` / `lemma_pop` (`0.95 us`) + `<700L` ProofChecker verification */
lemma_push(ctx, 1);
lemma_assert_smtlib(ctx, "(>= y 8)");
if (lemma_check_sat(ctx) == LEMMA_UNSAT) {
    const uint8_t *proof = NULL;
    size_t proof_len = 0;
    lemma_emit_proof(ctx, LEMMA_PROOF_LMPRF, &proof, &proof_len);
    int valid = lemma_check_proof(proof, proof_len); /* 1 == verified by 624-line ProofChecker! */
}
lemma_pop(ctx, 1);
lemma_free(ctx);
```

Supported incremental SMT-LIB2 commands include `(set-logic ...)`, `(set-option :produce-models / :produce-proofs / :produce-unsat-cores / :proof-format / :print-success)`, `(get-info ...)`, `(declare-sort ...)`, `(declare-datatype ...)` / `(declare-datatypes ...)`, `(declare-const ...)`, `(declare-fun ...)`, `(define-fun ...)`, `(define-fun-rec ...)` / `(define-funs-rec ...)`, `(assert ...)` (including `(! phi :named sym)`), `(push)` / `(pop)`, `(check-sat)`, `(check-sat-assuming (...))`, `(get-unsat-core)`, `(get-value (...))`, `(get-model)`, `(get-proof)`, `(minimize ...)` / `(maximize ...)` / `(assert-soft ... :weight W)` / `(get-objectives)`, `(echo ...)`, `(reset)` / `(reset-assertions)`, and `(exit)`.

## Architecture & Modules (`v1.0.0`)

| Module | File | Responsibility |
| --- | --- | --- |
| **Symbolic Expression Arena** | `src/expr.zig` | Flat hashconsed arena (`ExprId: u32`, `VarId: u32`, `ExprArena`) with canonical sorted affine sums, `add`/`sub`/`mul`/`floordiv`/`mod`/`min`/`max`/`select`, comparisons, boolean connectives, and deterministic `simplify()`. |
| **Interval + Modular Analyzer** | `src/analyzer.zig` | Halide/TVM-grade signed 128-bit `Interval { lo, hi }` + `Modular { rem, mod }`, CRT `meet`, scoped `pushScope`/`popScope`, and **zero-allocation hot queries** (`canProve`, `canProveBounds`, `canProveAligned` in `1.7 µs`). |
| **Presburger / Gomory `QF_LIA` & `LRA`** | `src/lia.zig` | Exact rational (`i128`/`i256`) Simplex (`solve` & `solveRational`) + **two-sided Gomory cuts, `snapToExtremeVertex`, Hermite multi-equation Diophantine GCD elimination, proof-producing bound tightening & Branch-and-Cut** (`141.2×` speedup vs pure B&B + `ProofChecker`). |
| **Exact 0-1 ILP Solver** | `src/ilp.zig` | Branch-and-Bound with fixpoint 0-1 propagation and exact `i128` dual-certified LP relaxation bounds (`solveEgraphDagExtraction`, `solveSpmdSharding`). |
| **Trusted Proof Checker (`624L`)** | `src/proof.zig` | Self-contained **624-line** (`< 700`-line hard limit) stdlib-only trusted kernel (`ProofChecker.verifyChecked`) verifying Farkas, Chvátal–Gomory, Presburger B&B, interval/modular, EUF congruence, DRAT/RUP SAT, and combined CDCL(T) `.smt` certificates. |
| **Compiler Verification Helpers** | `src/compiler.zig` | `verifyTmaAndVectorAlignment`, `verifyMbarrierProtocol` (`0.50 µs` Blackwell `.noinc` deadlock check), and proof-carrying `verifyViewInjectivity`. |
| **CDCL SAT Core + CaDiCaL Inprocessing** | `src/sat.zig`, `src/inprocess.zig` | Flat SoA 2-Watched-Literal CDCL with EVSIDS + rephasing, 1-UIP minimization, tiered LBD DB, BVE (`bve_stack` witness reconstruction), ELS, SSR, vivification, failed-literal probing + HBR, incremental `push`/`pop` & assumptions, and RUP proof logging. |
| **EUF, Arrays & Datatypes** | `src/euf.zig`, `src/arrays.zig`, `src/datatypes.zig` | Nieuwenhuis–Oliveras $O(\log N)$ LCA proof-forest Congruence Closure (`EUF`), McCarthy RoW + `as const` + 64-bit pointer-offset `QF_AX`/`QF_AUFLIA`/`QF_ABV` Arrays, and inductive `QF_DT` constructors/selectors/testers/occurs-check. |
| **Bit-Vectors (`QF_BV` up to 128-Bit)** | `src/bv.zig`, `src/bv_opt.zig`, `src/bv_sls.zig`, `src/bv_prop.zig` | Hashconsed AIG + simulation-guided SAT-sweeping (`6.8×`), `WordBvOpt` (`4,327×`), 64-bit `BvSlsSolver` local search (`9,854×`), and **128-bit `BvPropSolver`** (`BvAbsVal` + 2-adic Newton/ctz invertibility + word-level conflict learning: `0.85 µs` 128b `UNSAT`, `2.64 µs` 128b `SAT`). |
| **Hybrid IEEE-754 `QF_FP` & Alive2** | `src/fp.zig`, `src/alive.zig` | Full SMT-LIB2 `(_ FloatingPoint eb sb)` (`FP8`, `BF16`, `Float16`, `Float32`, `Float64`), all 5 rounding modes (`RNE`/`RNA`/`RTP`/`RTN`/`RTZ` + symbolic `RoundingMode`), `fp.sqrt`/`fp.div`/`fp.fma`/`fp.roundToIntegral`, **3-tier `FpTheoryEngine`** (`FpAbsVal` forward/backward pruning **`2,218×` faster** -> 0-ULP `u128` `SoftFloat` witness search -> exact `FpBuilder` bit-blasting + RUP proof), and Alive2 0-ULP rewrite verifier. |
| **Quantifiers (`E-Matching` + `MBQI`)** | `src/quant.zig`, `src/mbqi.zig` | Trigger-based E-matching + Z3-grade Ge–de Moura **MBQI** (finite EUF compression, piecewise/affine `FuncInterp` completion, nested counterexample synthesis, `define-fun-rec`). |
| **Preprocessed Multivariate `NLSAT` (`QF_NRA`/`QF_NIA`)** | `src/nlsat.zig`, `src/nia.zig` | Up to 12-variable `MultiPoly` + **unit linear variable elimination, even-power symmetry reduction (`x^{2k} -> u^k >= 0`), Stage-0 SOS/orthant-cone definiteness refutation, and degree-aware CAD ordering** (`17.3×` 4D friction cone, `4.3×` 3D sphere–plane) + McCallum resultant/discriminant projection + `SturmCad` + McCormick `NiaSolver`. |
| **Strings/Regex, Interpolation & IC3/PDR CHC** | `src/strings.zig`, `src/interpolant.zig`, `src/chc.zig` | `QF_S`/`QF_SLIA` Levi word equations + Parikh invariants + Brzozowski Concat-DFA regexes; McMillan/Pudlák RUP & Farkas LIA Craig interpolants; unbounded (`forall k >= 0`) `LiaPdr` & `PropPdr` invariant synthesizers. |
| **Core-Guided `RC2` MaxSAT / OMT** | `src/omt.zig` | Stratified UNSAT-core-guided `RC2` with lazy `TotNode` Totalizer trees, core trimming, exhaustion & hardening (`46×–57×` faster than linear search) + pseudo-Boolean `ite` OMT. |
| **Parallel Portfolio, Proof I/O, CLI & Incremental C99 ABI** | `src/portfolio.zig`, `src/proof_io.zig`, `src/smtlib.zig`, `src/cli_runner.zig`, `src/c_abi.zig`, `include/lemma.h` | Multi-threaded `PortfolioSolver` (`solve` & `solveWithProof`) + `CubeAndConquerSolver`, `LMPRF005` / `LEMMA-PROOF-V5` / `Alethe` I/O, standalone `lemma 1.0.0` CLI, and **stateful zero-reparse C99 FFI** (`lemma_push`, `lemma_pop`, `lemma_assert_smtlib`, `lemma_check_sat`, `lemma_check_sat_assuming`, `lemma_get_model_value` in **`0.61–0.95 µs/op`**). |

## Comparison vs Z3, Bitwuzla, and cvc5

| Feature / Metric | `lemma` (`v1.0.0`) | Z3 | Bitwuzla | cvc5 |
| --- | --- | --- | --- | --- |
| **Language, Deps & Incremental C99 FFI** | Pure Zig `0.16.0`, **0 external deps**, CLI + statically-linked **`liblemma.{a,so}`** (`0.61 µs` `check_sat_assuming`, `0.95 µs` `push`/`pop`) | ~600K LoC C++ (`libz3.so` + `libstdc++`) | ~110K LoC C++ + GMP/CaDiCaL/SymFPU | ~450K LoC C++ + GMP/CaDiCaL/Poly/SymFPU |
| **Auditable Proof Kernel & Formats** | **624 lines** (`src/proof.zig < 700L`) + `LMPRF005` + **Carcara `Alethe`** + C99 `lemma_check_proof` | Internal / Alethe (large surface) | DRAT / Alethe (external checkers) | LFSC / Alethe (`carcara` external) |
| **Hybrid SMT-LIB2 `QF_FP` (`FP8`..`Float64`)** | **`65 ns` `FpAbsVal`, `6.2 µs` (`2,218×`) `Float64` `sqrt+fma` safety, `5.8 µs` `RTP`/`RTN` `sqrt(2)` + exact bit-blast proofs** | Generic `(FloatingPoint eb sb)` bit-blasting | `F16`–`F128` via SymFPU | `F16`–`F128` via SymFPU |
| **Preprocessed Multivariate `NLSAT` (`QF_NRA`)** | **`8.59 µs` (`17.3×`) 4D friction cone, `6.59 µs` (`4.3×`) 3D sphere–plane, `11.9 µs` 3D ellipsoid `SAT`** | `nlsat` CAD | Unsupported | `libpoly` CAD + ICP |
| **Core-Guided `RC2` MaxSAT / OMT** | **`23.1 µs` (`46×–57×` vs linear) Stratified `RC2` + lazy Totalizers + `ite` PB OMT** | `z3::optimize` (`MaxRes` / `RC2`) | Unsupported | Unsupported natively |
| **Gomory + Hermite `QF_LIA` (+ ProofCheck)** | **`4.04 µs` (`141.2×` vs B&B) + `9.38 µs` 3D Chvátal polytope (proof-checked!)** | Gomory + Hermite + Cubes | Unsupported | Simplex + cuts (`la_generic`) |
| **64/128-bit Word-Level `QF_BV` & `QF_ABV`** | **`0.85 µs` 128b `UNSAT`, `1.31 µs` (`3,340×–4,943×`) 64b `UNSAT`, `178.3 µs` 64b `as const` + 8 stores** | Bit-blasting stalls on wide mul | `PropEngine` SLS + lazy arrays | Bit-blasting + arrays |
| **Exhaustive OOM Safety** | **`84/84` Zig tests + strict C99 static/shared tests (`checkAllAllocationFailures` verified)** | Unchecked C++ OOM | Unchecked C++ OOM | Unchecked C++ OOM |

## Building, Testing & Benchmarking

Requires Zig `0.16.0` (zero external dependencies):

```bash
# Format check
zig fmt --check src/ bench/ build.zig build.zig.zon

# Build standalone CLI + C99 static/shared libraries -> zig-out/{bin/lemma,lib/liblemma.a,lib/liblemma.so,include/lemma.h}
zig build -Doptimize=ReleaseSafe

# Full unit, integration, CLI subprocess, strict C99 static/shared ABI, QF_FP, NLSAT, and exhaustive OOM tests (84/84 + C99)
zig build test --summary all
zig build test -Doptimize=ReleaseSafe --summary all

# Phase 1 – Phase 10 (v1.0.0) ReleaseFast microbenchmarks
zig build bench -Doptimize=ReleaseFast
```

See [`docs/benchmark-phase2.md`](docs/benchmark-phase2.md), [`docs/benchmark-phase3.md`](docs/benchmark-phase3.md), [`docs/benchmark-phase4.md`](docs/benchmark-phase4.md), [`docs/benchmark-phase5.md`](docs/benchmark-phase5.md), [`docs/benchmark-phase6.md`](docs/benchmark-phase6.md), [`docs/benchmark-phase7.md`](docs/benchmark-phase7.md), [`docs/benchmark-phase8.md`](docs/benchmark-phase8.md), [`docs/benchmark-phase9.md`](docs/benchmark-phase9.md), and [`docs/benchmark-v1.0.md`](docs/benchmark-v1.0.md) for measured `ReleaseFast` latencies and speedups.

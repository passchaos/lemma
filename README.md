# `lemma` (`v1.1.0`)

A standalone, **zero-dependency Zig 0.16.0** symbolic constraint, invariant-synthesis, and proof-producing CDCL(T) SMT solver library, standalone CLI (`zig-out/bin/lemma`), and zero-overhead incremental C99 ABI library (`zig-out/lib/liblemma.a`, `zig-out/lib/liblemma.so`, `zig-out/include/lemma.h`, **`v1.1.0`**).

`lemma` is engineered for deterministic, sub-microsecond to millisecond compiler & GPU schedule verification, **word-level canonicalized 64/128-bit `QF_BV` propagation with non-chronological conflict backjumping (`10.2×`) & local search (`9,854×`)**, **full SMT-LIB2 `QF_FP` (`Float16`/`Float32`/`Float64` + `FP8`/`BF16`, `RNE`/`RNA`/`RTP`/`RTN`/`RTZ`, `fp.sqrt`/`fp.fma`/`fp.div`) with hybrid `FpAbsVal` nanosecond pruning (`2,953×`) + 0-ULP `SoftFloat` + bit-exact AIG lowering**, Z3-grade Model-Based Quantifier Instantiation (`MBQI`), **preprocessed multivariate `NLSAT` Cylindrical Algebraic Decomposition (`QF_NRA`/`QF_NIA`, `17.2×`)**, CaDiCaL-grade SAT inprocessing, **memoized Brzozowski DFA + Levi length-coupled Theory of Strings & Regular Expressions (`QF_S`/`QF_SLIA`, `25.6×`)**, Craig interpolation & unbounded IC3/PDR Constrained Horn Clause (`CHC`) safety synthesis, Algebraic Datatypes (`QF_DT`), first-class Arrays & 64-bit Pointer-Offset Memory (`QF_AX`/`QF_AUFLIA`/`QF_ABV` + `as const`), Core-Guided `RC2` Weighted MaxSAT & Optimization Modulo Theories (OMT), Proof-Producing Gomory/Hermite Cutting-Plane `QF_LIA`, and **backward-cone trimmed (`3.98×–5.58×` smaller, `9.44×` faster verify)** parallel/SMT proof export (`LMPRF005`, `LEMMA-PROOF-V5`, and Carcara `Alethe`) — verified by an untouched **624-line** (`< 700`-line) `ProofChecker` kernel.

## Standalone CLI (`zig-out/bin/lemma`) & Incremental C99 ABI (`liblemma`)

```bash
# Build CLI + C99 static/shared libraries -> zig-out/bin/lemma, zig-out/lib/liblemma.{a,so}, zig-out/include/lemma.h
zig build

# Solve SMT-LIB2 file or interactive stdin REPL (QF_FP, QF_NRA, QF_BV, QF_ABV, QF_SLIA, QF_UFDTLIA, UFLIA, OMT, ...)
./zig-out/bin/lemma problem.smt2
./zig-out/bin/lemma --timeout-ms=5000 --portfolio=4 --stats problem.smt2

# Emit backward-cone trimmed binary (LMPRF005) or Carcara-compatible Alethe proofs & verify with 624-line ProofChecker!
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

/* Sub-microsecond (`0.60 us`) zero-reparse incremental assumptions + model query */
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

## Architecture & Modules (`v1.1.0`)

| Module | File | Responsibility |
| --- | --- | --- |
| **Symbolic Expression Arena** | `src/expr.zig` | Flat hashconsed arena (`ExprId: u32`, `VarId: u32`, `ExprArena`) with canonical sorted affine sums, `add`/`sub`/`mul`/`floordiv`/`mod`/`min`/`max`/`select`, comparisons, boolean connectives, and deterministic `simplify()`. |
| **Interval + Modular Analyzer** | `src/analyzer.zig` | Halide/TVM-grade signed 128-bit `Interval { lo, hi }` + `Modular { rem, mod }`, CRT `meet`, scoped `pushScope`/`popScope`, and **zero-allocation hot queries** (`canProve`, `canProveBounds`, `canProveAligned` in `1.7 µs`). |
| **Presburger / Gomory `QF_LIA` & `LRA`** | `src/lia.zig` | Exact rational (`i128`/`i256`) Simplex (`solve` & `solveRational`) + **two-sided Gomory cuts, `snapToExtremeVertex`, Hermite multi-equation Diophantine GCD elimination, proof-producing bound tightening & Branch-and-Cut** (`144.2×` speedup vs pure B&B + `ProofChecker`). |
| **Exact 0-1 ILP Solver** | `src/ilp.zig` | Branch-and-Bound with fixpoint 0-1 propagation and exact `i128` dual-certified LP relaxation bounds (`solveEgraphDagExtraction`, `solveSpmdSharding`). |
| **Trusted Proof Checker (`624L`)** | `src/proof.zig` | Self-contained **624-line** (`< 700`-line hard limit, untouched) stdlib-only trusted kernel (`ProofChecker.verifyChecked`) verifying Farkas, Chvátal–Gomory, Presburger B&B, interval/modular, EUF congruence, DRAT/RUP SAT, and combined CDCL(T) `.smt` certificates. |
| **Compiler Verification Helpers** | `src/compiler.zig` | `verifyTmaAndVectorAlignment`, `verifyMbarrierProtocol` (`0.50 µs` Blackwell `.noinc` deadlock check), and proof-carrying `verifyViewInjectivity`. |
| **CDCL SAT Core + CaDiCaL Inprocessing** | `src/sat.zig`, `src/inprocess.zig` | Flat SoA 2-Watched-Literal CDCL with EVSIDS + rephasing, 1-UIP minimization, tiered LBD DB, BVE (`bve_stack` witness reconstruction), ELS, SSR, vivification, failed-literal probing + HBR, incremental `push`/`pop` & assumptions, and backward-cone trimmed RUP proof bundles. |
| **EUF, Arrays & Datatypes** | `src/euf.zig`, `src/arrays.zig`, `src/datatypes.zig` | Nieuwenhuis–Oliveras $O(\log N)$ LCA proof-forest Congruence Closure (`EUF`), McCarthy RoW + `as const` + 64-bit pointer-offset `QF_AX`/`QF_AUFLIA`/`QF_ABV` Arrays, and inductive `QF_DT` constructors/selectors/testers/occurs-check. |
| **Bit-Vectors (`QF_BV` up to 128-Bit)** | `src/bv.zig`, `src/bv_opt.zig`, `src/bv_sls.zig`, `src/bv_prop.zig` | **Word-level algebraic canonicalization** (`(x+y)-y->x`, `(x&y)\|(x&~y)->x`, shift-mask folding, bit-extract slicing, `2^k±1` mul strength reduction), AIG SAT-sweeping, `WordBvOpt`, 64-bit `BvSlsSolver` (`9,854×`), and **incremental 128-bit `BvPropSolver`** (`push`/`pop`/`solveAssuming` + root-box live-cone non-chronological conflict backjumping: **`10.2×` TMA speedup**, `0.92 µs` 128b `UNSAT`). |
| **Hybrid IEEE-754 `QF_FP` & Alive2** | `src/fp.zig`, `src/alive.zig` | Full SMT-LIB2 `(_ FloatingPoint eb sb)` (`FP8`, `BF16`, `Float16`, `Float32`, `Float64`), all 5 rounding modes (`RNE`/`RNA`/`RTP`/`RTN`/`RTZ` + symbolic `RoundingMode`), `fp.sqrt`/`fp.div`/`fp.fma`/`fp.roundToIntegral`, **3-tier `FpTheoryEngine`** (`FpAbsVal` forward/backward pruning **`2,953×` faster** -> 0-ULP `u128` `SoftFloat` witness search -> exact `FpBuilder` bit-blasting + RUP proof), and Alive2 0-ULP rewrite verifier. |
| **Quantifiers (`E-Matching` + `MBQI`)** | `src/quant.zig`, `src/mbqi.zig` | Trigger-based E-matching + Z3-grade Ge–de Moura **MBQI** (finite EUF compression, piecewise/affine `FuncInterp` completion, nested counterexample synthesis, `define-fun-rec`). |
| **Preprocessed Multivariate `NLSAT` (`QF_NRA`/`QF_NIA`)** | `src/nlsat.zig`, `src/nia.zig` | Up to 12-variable `MultiPoly` + **unit linear variable elimination, even-power symmetry reduction (`x^{2k} -> u^k >= 0`), Stage-0 SOS/orthant-cone definiteness refutation, and degree-aware CAD ordering** (`17.2×` 4D friction cone, `4.3×` 3D sphere–plane) + McCallum resultant/discriminant projection + `SturmCad` + McCormick `NiaSolver`. |
| **Strings/Regex, Interpolation & IC3/PDR CHC** | `src/strings.zig`, `src/interpolant.zig`, `src/chc.zig` | **`QF_S`/`QF_SLIA` memoized Brzozowski `dfaSummary` (`min_len`, `max_len`, `period_gcd` LIA coupling -> `25.6×` speedup)**, 8-byte chunk-memoized `derivWord`, `re.diff`/`re.^`/`re.loop`, `Sigma*` Levi equal-length cancellation, forward–backward regex slot propagation; McMillan/Pudlák RUP & Farkas LIA Craig interpolants; unbounded `LiaPdr` & `PropPdr` CHC invariant synthesizers. |
| **Core-Guided `RC2` MaxSAT / OMT** | `src/omt.zig` | Stratified UNSAT-core-guided `RC2` with lazy `TotNode` Totalizer trees, core trimming, exhaustion & hardening (`45.6×` faster than linear search) + pseudo-Boolean `ite` OMT. |
| **Parallel Portfolio, Proof Trimming, CLI & C99 ABI** | `src/portfolio.zig`, `src/proof_io.zig`, `src/smtlib.zig`, `src/cli_runner.zig`, `src/c_abi.zig`, `include/lemma.h` | Multi-threaded `PortfolioSolver` (`solve` & `solveWithProof`) + `CubeAndConquerSolver`, **`BackwardRupTrimmer` (`5.58×` smaller `LMPRF005`, `3.98×` smaller `Alethe`, `9.44×` faster `ProofChecker`)**, standalone `lemma 1.1.0` CLI, and **stateful zero-reparse C99 FFI** (`0.60–1.00 µs/op`). |

## Comparison vs Z3, Bitwuzla, and cvc5

| Feature / Metric | `lemma` (`v1.1.0`) | Z3 | Bitwuzla | cvc5 |
| --- | --- | --- | --- | --- |
| **Language, Deps & Incremental C99 FFI** | Pure Zig `0.16.0`, **0 external deps**, CLI + statically-linked **`liblemma.{a,so}`** (`0.60 µs` `check_sat_assuming`, `1.00 µs` `push`/`pop`) | ~600K LoC C++ (`libz3.so` + `libstdc++`) | ~110K LoC C++ + GMP/CaDiCaL/SymFPU | ~450K LoC C++ + GMP/CaDiCaL/Poly/SymFPU |
| **Auditable Proof Kernel & Trimmed Formats** | **624 lines** (`src/proof.zig < 700L`) + **Backward-cone trimmed `LMPRF005` (`5.58×`) & Carcara `Alethe` (`3.98×`, `9.44×` faster verify)** | Internal / Alethe (large surface) | DRAT / Alethe (external checkers) | LFSC / Alethe (`carcara` external) |
| **64/128-Bit Word-Level `QF_BV` & `QF_ABV`** | **Algebraic slicing + live-cone backjump `BvProp` (`27.6 µs = 10.2×` 128b TMA, `0.92 µs` 128b `UNSAT`, `3,459×` 64b `UNSAT`)** | Bit-blasting stalls on wide mul | `PropEngine` SLS + lazy arrays | Bit-blasting + arrays |
| **`QF_SLIA` Strings & Brzozowski Regex DFA** | **Memoized `dfaSummary` (`min`/`max`/`period_gcd`) + Hermite LIA (`31.5 µs = 25.6×`) + 8B `derivWord` + Levi split + SlotProp** | `seq` / `str3` derivatives | Unsupported | Strings +Thompson/Brzozowski |
| **Hybrid SMT-LIB2 `QF_FP` (`FP8`..`Float64`)** | **`65 ns` `FpAbsVal`, `7.2 µs` (`2,953×`) `Float64` `sqrt+fma` safety, `6.0 µs` `RTP`/`RTN` `sqrt(2)` + exact bit-blast proofs** | Generic `(FloatingPoint eb sb)` bit-blasting | `F16`–`F128` via SymFPU | `F16`–`F128` via SymFPU |
| **Preprocessed Multivariate `NLSAT` (`QF_NRA`)** | **`8.63 µs` (`17.2×`) 4D friction cone, `6.66 µs` (`4.3×`) 3D sphere–plane, `12.1 µs` 3D ellipsoid `SAT`** | `nlsat` CAD | Unsupported | `libpoly` CAD + ICP |
| **Core-Guided `RC2` MaxSAT & Gomory `QF_LIA`** | **`23.4 µs` (`45.6×`) Stratified `RC2`; `4.00 µs` (`144.2×`) Gomory + Hermite `QF_LIA` (+ `ProofChecker`)** | `RC2` + Gomory/Hermite | Unsupported | Simplex + cuts (`la_generic`) |
| **Exhaustive OOM Safety** | **`89/89` Zig tests + strict C99 static/shared tests (`checkAllAllocationFailures` verified)** | Unchecked C++ OOM | Unchecked C++ OOM | Unchecked C++ OOM |

## Building, Testing & Benchmarking

Requires Zig `0.16.0` (zero external dependencies):

```bash
# Format check
zig fmt --check src/ bench/ build.zig build.zig.zon

# Build standalone CLI + C99 static/shared libraries -> zig-out/{bin/lemma,lib/liblemma.a,lib/liblemma.so,include/lemma.h}
zig build -Doptimize=ReleaseSafe

# Full unit, integration, CLI subprocess, strict C99 static/shared ABI, QF_BV, QF_SLIA, QF_FP, NLSAT, proof-trimming & OOM tests (89/89 + C99)
zig build test --summary all
zig build test -Doptimize=ReleaseSafe --summary all

# Phase 1 – Phase 11 (v1.1.0) ReleaseFast microbenchmarks
zig build bench -Doptimize=ReleaseFast
```

See [`docs/benchmark-phase2.md`](docs/benchmark-phase2.md), [`docs/benchmark-phase3.md`](docs/benchmark-phase3.md), [`docs/benchmark-phase4.md`](docs/benchmark-phase4.md), [`docs/benchmark-phase5.md`](docs/benchmark-phase5.md), [`docs/benchmark-phase6.md`](docs/benchmark-phase6.md), [`docs/benchmark-phase7.md`](docs/benchmark-phase7.md), [`docs/benchmark-phase8.md`](docs/benchmark-phase8.md), [`docs/benchmark-phase9.md`](docs/benchmark-phase9.md), [`docs/benchmark-v1.0.md`](docs/benchmark-v1.0.md), and [`docs/benchmark-v1.1.md`](docs/benchmark-v1.1.md) for measured `ReleaseFast` latencies and speedups.

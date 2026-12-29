# `lemma` (`v1.2.0`)

A standalone, **zero-dependency Zig 0.16.0** symbolic constraint, invariant-synthesis, and proof-producing CDCL(T) SMT solver library, standalone CLI (`zig-out/bin/lemma`), and zero-overhead incremental C99 ABI library (`zig-out/lib/liblemma.a`, `zig-out/lib/liblemma.so`, `zig-out/include/lemma.h`, **`v1.2.0`**).

`lemma` is engineered for deterministic, sub-microsecond to millisecond compiler & GPU schedule verification, **word-level `<= 128`-bit `QF_BV` Warren known-bits + interval reduced product with signed/unsigned `div`/`rem`/`mod` & XOR swizzle propagation (`301.6×` vs AIG bit-blast, `7.12 µs` C99 `lemma_bv_query_bounds64`) & local search (`8,594×`)**, **Buchberger/Gröbner ideal reduction + incremental sub-box `NLSAT` CAD (`QF_NRA`/`QF_NIA`, `9.8×` 4-sphere trilateration, `0.30 µs` incremental `push`/`pop`)**, **fingerprint + compiled `CodeTree` E-matching (`4.9×`) + piecewise Array `MBQI` (`const-array`, `(_ map f)`, symbolic `10^12`-domain range invariants in `26.9 µs`)**, **full SMT-LIB2 `QF_FP` (`Float16`/`Float32`/`Float64` + `FP8`/`BF16`, `RNE`/`RNA`/`RTP`/`RTN`/`RTZ`, `fp.sqrt`/`fp.fma`/`fp.div`) with hybrid `FpAbsVal` nanosecond pruning (`2,605×`) + 0-ULP `SoftFloat` + bit-exact AIG lowering**, CaDiCaL-grade SAT inprocessing, **memoized Brzozowski DFA + Levi length-coupled Theory of Strings & Regular Expressions (`QF_S`/`QF_SLIA`, `24.8×`)**, Craig interpolation & unbounded IC3/PDR Constrained Horn Clause (`CHC`) safety synthesis, Algebraic Datatypes (`QF_DT`), Core-Guided `RC2` Weighted MaxSAT & OMT, Proof-Producing Gomory/Hermite Cutting-Plane `QF_LIA`, and **backward-cone trimmed (`3.98×–5.58×` smaller, `10.0×` faster verify)** parallel/SMT proof export (`LMPRF005`, `LEMMA-PROOF-V5`, and Carcara `Alethe`) — verified by an untouched **624-line** (`<= 700`-line) `ProofChecker` kernel.

## Standalone CLI (`zig-out/bin/lemma`) & Incremental C99 ABI (`liblemma`)

```bash
# Build CLI + C99 static/shared libraries -> zig-out/bin/lemma, zig-out/lib/liblemma.{a,so}, zig-out/include/lemma.h
zig build

# Solve SMT-LIB2 file or interactive stdin REPL (QF_BV, QF_ABV, QF_NRA, QF_NIA, QF_FP, QF_SLIA, AUFLIA, UFLIA, OMT, ...)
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

/* 1. Incremental Word-Level QF_BV Known-Bits + Interval Reduced-Product Bounds (`7.1 us`) */
lemma_set_bv_word_prop(ctx, 1);
lemma_assert_smtlib(ctx, "(declare-const row (_ BitVec 64)) (declare-const col (_ BitVec 64))");
lemma_assert_smtlib(ctx, "(bvult row #x0000000000000010)");
lemma_assert_smtlib(ctx, "(bvult col #x0000000000000080)");
uint64_t umin = 0, umax = 0, kz = 0, ko = 0;
lemma_bv_query_bounds64(ctx, "(bvxor row (bvlshr col #x0000000000000003))", &umin, &umax, &kz, &ko);
/* umin == 0, umax == 15, upper 60 bits proven zero without bit-blasting! */

/* 2. Stateful `lemma_push` / `lemma_pop` (`0.94 us`) + `<700L` ProofChecker verification */
lemma_reset(ctx);
lemma_assert_smtlib(ctx, "(declare-const x Int) (declare-const y Int)");
lemma_assert_smtlib(ctx, "(= (+ x y) 10)");
lemma_assert_smtlib(ctx, "(>= x 3)");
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

Supported incremental SMT-LIB2 commands include `(set-logic ...)`, `(set-option :produce-models / :produce-proofs / :produce-unsat-cores / :proof-format / :bv-word-prop / :print-success)`, `(get-info ...)`, `(declare-sort ...)`, `(declare-datatype ...)` / `(declare-datatypes ...)`, `(declare-const ...)`, `(declare-fun ...)`, `(define-fun ...)`, `(define-fun-rec ...)` / `(define-funs-rec ...)`, `(assert ...)` (including `(! phi :named sym)`), `(push)` / `(pop)`, `(check-sat)`, `(check-sat-assuming (...))`, `(get-unsat-core)`, `(get-value (...))`, `(get-model)`, `(get-proof)`, `(minimize ...)` / `(maximize ...)` / `(assert-soft ... :weight W)` / `(get-objectives)`, `(echo ...)`, `(reset)` / `(reset-assertions)`, and `(exit)`.

## Architecture & Modules (`v1.2.0`)

| Module | File | Responsibility |
| --- | --- | --- |
| **Symbolic Expression Arena** | `src/expr.zig` | Flat hashconsed arena (`ExprId: u32`, `VarId: u32`, `ExprArena`) with canonical sorted affine sums, `add`/`sub`/`mul`/`floordiv`/`mod`/`min`/`max`/`select`, comparisons, boolean connectives, and deterministic `simplify()`. |
| **Interval + Modular Analyzer** | `src/analyzer.zig` | Halide/TVM-grade signed 128-bit `Interval { lo, hi }` + `Modular { rem, mod }`, CRT `meet`, scoped `pushScope`/`popScope`, and **zero-allocation hot queries** (`canProve`, `canProveBounds`, `canProveAligned` in `1.7 µs`). |
| **Presburger / Gomory `QF_LIA` & `LRA`** | `src/lia.zig` | Exact rational (`i128`/`i256`) Simplex (`solve` & `solveRational`) + **two-sided Gomory cuts, `snapToExtremeVertex`, Hermite multi-equation Diophantine GCD elimination, proof-producing bound tightening & Branch-and-Cut** (`143.2×` speedup vs pure B&B + `ProofChecker`). |
| **Exact 0-1 ILP Solver** | `src/ilp.zig` | Branch-and-Bound with fixpoint 0-1 propagation and exact `i128` dual-certified LP relaxation bounds (`solveEgraphDagExtraction`, `solveSpmdSharding`). |
| **Trusted Proof Checker (`624L`)** | `src/proof.zig` | Self-contained **624-line** (`<= 700`-line hard limit, untouched) stdlib-only trusted kernel (`ProofChecker.verifyChecked`) verifying Farkas, Chvátal–Gomory, Presburger B&B, interval/modular, EUF congruence, DRAT/RUP SAT, and combined CDCL(T) `.smt` certificates. |
| **Compiler Verification Helpers** | `src/compiler.zig` | `verifyTmaAndVectorAlignment`, `verifyMbarrierProtocol` (`0.50 µs` Blackwell `.noinc` deadlock check), and proof-carrying `verifyViewInjectivity`. |
| **CDCL SAT Core + CaDiCaL Inprocessing** | `src/sat.zig`, `src/inprocess.zig` | Flat SoA 2-Watched-Literal CDCL with EVSIDS + rephasing, 1-UIP minimization, tiered LBD DB, BVE (`bve_stack` witness reconstruction), ELS, SSR, vivification, failed-literal probing + HBR, incremental `push`/`pop` & assumptions, and backward-cone trimmed RUP proof bundles. |
| **EUF, Combinator Arrays & Datatypes** | `src/euf.zig`, `src/arrays.zig`, `src/datatypes.zig` | Nieuwenhuis–Oliveras $O(\log N)$ LCA proof-forest Congruence Closure (`EUF`), McCarthy RoW + **`((as const (Array ...)) v)` + `((_ map f) a b)`** + 64-bit pointer-offset `QF_AX`/`QF_AUFLIA`/`QF_ABV` Arrays (with `ArrayElemKind.bv_prop`), and inductive `QF_DT` constructors/selectors/testers/occurs-check. |
| **Bit-Vectors (`QF_BV` up to 128-Bit)** | `src/bv.zig`, `src/bv_opt.zig`, `src/bv_sls.zig`, `src/bv_prop.zig` | **Warren `<= 128`-bit known-bits (`zero_mask`/`one_mask`) + `[umin, umax]`/`[smin, smax]` reduced product** across `&`, `\|`, `^`, `<<`, `>>u`, `>>s`, `+`, `-`, `*`, **`udiv`/`urem`/`sdiv`/`srem`/`smod`/`slt`/`sle`** (**`301.6×` speedup** on 64-bit TMA XOR + `sdiv`/`srem`), 4-way XOR cancellation, algebraic slicing, 64-bit `BvSlsSolver` (`8,594×`), and incremental `BvPropSolver` exposed through `SmtSolver`, `smtlib.zig`, and C99 `liblemma`. |
| **Hybrid IEEE-754 `QF_FP` & Alive2** | `src/fp.zig`, `src/alive.zig` | Full SMT-LIB2 `(_ FloatingPoint eb sb)` (`FP8`, `BF16`, `Float16`, `Float32`, `Float64`), all 5 rounding modes (`RNE`/`RNA`/`RTP`/`RTN`/`RTZ` + symbolic `RoundingMode`), `fp.sqrt`/`fp.div`/`fp.fma`/`fp.roundToIntegral`, **3-tier `FpTheoryEngine`** (`FpAbsVal` **`2,605×` faster** -> 0-ULP `u128` `SoftFloat` -> exact `FpBuilder` bit-blasting), and Alive2 0-ULP rewrite verifier. |
| **Code-Tree Quantifiers & Array `MBQI`** | `src/quant.zig`, `src/mbqi.zig` | **64-bit signature Bloom filter + shared-prefix compiled `CodeTree` VM + inverted argument-posting multi-trigger joins (`4.9×` speedup)**, quantified `select`/`store`/LIA range-boundary instantiation (`26.9 µs` on `10^12` domain), and Z3-grade Ge–de Moura **MBQI** over `store`/`as const`/`(_ map f)` arrays. |
| **Gröbner Ideal + Incremental `NLSAT` (`QF_NRA`/`QF_NIA`)** | `src/poly.zig`, `src/nlsat.zig`, `src/nia.zig` | **Bounded sugar-ordered Buchberger/Gröbner S-polynomial ideal reduction (`computeBoundedGroebnerBasis`, `9.8×` 4D 4-sphere trilateration speedup)**, pure-square & linear elimination (`16.3×` 4D friction cone), **incremental `NlsatSolver` `push`/`pop`/`solveAssuming` (`0.30 µs`) + learned-lemma & `SubBoxConflict` caching**, McCallum CAD projection, and `NiaSolver.tryRealGroebnerRefutation`. |
| **Strings/Regex, Interpolation & IC3/PDR CHC** | `src/strings.zig`, `src/interpolant.zig`, `src/chc.zig` | **`QF_S`/`QF_SLIA` memoized Brzozowski `dfaSummary` (`min_len`, `max_len`, `period_gcd` LIA coupling -> `24.8×` speedup)**, 8-byte chunk-memoized `derivWord`, `re.diff`/`re.^`/`re.loop`, `Sigma*` Levi cancellation; McMillan/Pudlák RUP & Farkas LIA Craig interpolants; unbounded `LiaPdr` & `PropPdr` CHC invariant synthesizers. |
| **Core-Guided `RC2` MaxSAT / OMT** | `src/omt.zig` | Stratified UNSAT-core-guided `RC2` with lazy `TotNode` Totalizer trees, core trimming, exhaustion & hardening (`45.0×` faster than linear search) + pseudo-Boolean `ite` OMT. |
| **Parallel Portfolio, Proof Trimming, CLI & C99 ABI** | `src/portfolio.zig`, `src/proof_io.zig`, `src/smtlib.zig`, `src/cli_runner.zig`, `src/c_abi.zig`, `include/lemma.h` | Multi-threaded `PortfolioSolver` + `CubeAndConquerSolver`, **`BackwardRupTrimmer` (`5.58×` smaller `LMPRF005`, `3.98×` smaller `Alethe`, `10.0×` faster `ProofChecker`)**, standalone `lemma 1.2.0` CLI, and **stateful C99 FFI** (`0.60–0.94 µs/op` + `7.12 µs` `lemma_bv_query_bounds64`). |

## Comparison vs Z3, Bitwuzla, and cvc5

| Feature / Metric | `lemma` (`v1.2.0`) | Z3 | Bitwuzla | cvc5 |
| --- | --- | --- | --- | --- |
| **Language, Deps & Incremental C99 FFI** | Pure Zig `0.16.0`, **0 external deps**, CLI + statically-linked **`liblemma.{a,so}`** (`0.60 µs` `assuming`, `7.12 µs` `bv_query_bounds64`) | ~600K LoC C++ (`libz3.so` + `libstdc++`) | ~110K LoC C++ + GMP/CaDiCaL/SymFPU | ~450K LoC C++ + GMP/CaDiCaL/Poly/SymFPU |
| **Auditable Proof Kernel & Trimmed Formats** | **624 lines** (`src/proof.zig <= 700L`) + **Backward-cone trimmed `LMPRF005` (`5.58×`) & Carcara `Alethe` (`3.98×`, `10.0×` faster verify)** | Internal / Alethe (large surface) | DRAT / Alethe (external checkers) | LFSC / Alethe (`carcara` external) |
| **64/128-Bit Word-Level `QF_BV` & `QF_ABV`** | **Warren known-bits + interval reduced product + `sdiv`/`srem`/`udiv`/`urem`/XOR (`301.6×` 64b TMA+div, `10.9×` 128b TMA, `8,594×` SLS)** | Bit-blasting stalls on wide mul/div | `PropEngine` SLS + lazy arrays | Bit-blasting + arrays |
| **Gröbner Ideal + Multivariate `NLSAT` (`QF_NRA`)** | **Buchberger S-poly ideal reduction (`9.8×` 4-sphere, `16.3×` 4D cone) + `0.30 µs` incremental `push`/`pop` + `SubBoxConflict` cache** | `nlsat` + `nla.grobner` | Unsupported | `libpoly` CAD + CoCoA/ICP |
| **Quantifiers (`CodeTree` E-Matching + Array `MBQI`)** | **Compiled `CodeTree` + inverted arg-posting join (`4.9×`) + `(_ map f)`/`as const` + `26.9 µs` `10^12` symbolic range invariants** | Code-tree E-matching + MBQI | Quantified BV only | E-matching + CEGQI / Enum |
| **`QF_SLIA` Strings & Hybrid `QF_FP`** | **`31.7 µs` (`24.8×`) Brzozowski `dfaSummary` + Hermite LIA; `6.7 µs` (`2,605×`) `Float64` `sqrt+fma` `FpAbsVal`** | `seq`/`str3` + FP bit-blasting | `F16`–`F128` via SymFPU (no strings) | Strings + SymFPU |
| **Exhaustive OOM Safety** | **`94/94` Zig tests + strict C99 static/shared tests (`checkAllAllocationFailures` verified)** | Unchecked C++ OOM | Unchecked C++ OOM | Unchecked C++ OOM |

## Building, Testing & Benchmarking

Requires Zig `0.16.0` (zero external dependencies):

```bash
# Format check
zig fmt --check src/ bench/ build.zig build.zig.zon

# Build standalone CLI + C99 static/shared libraries -> zig-out/{bin/lemma,lib/liblemma.a,lib/liblemma.so,include/lemma.h}
zig build -Doptimize=ReleaseSafe

# Full unit, integration, CLI subprocess, strict C99 static/shared ABI, QF_BV, Gröbner NLSAT, CodeTree Quant/Arrays & OOM tests (94/94 + C99)
zig build test --summary all
zig build test -Doptimize=ReleaseSafe --summary all

# Phase 1 – Phase 12 (v1.2.0) ReleaseFast microbenchmarks
zig build bench -Doptimize=ReleaseFast
```

See [`docs/benchmark-phase2.md`](docs/benchmark-phase2.md), [`docs/benchmark-phase3.md`](docs/benchmark-phase3.md), [`docs/benchmark-phase4.md`](docs/benchmark-phase4.md), [`docs/benchmark-phase5.md`](docs/benchmark-phase5.md), [`docs/benchmark-phase6.md`](docs/benchmark-phase6.md), [`docs/benchmark-phase7.md`](docs/benchmark-phase7.md), [`docs/benchmark-phase8.md`](docs/benchmark-phase8.md), [`docs/benchmark-phase9.md`](docs/benchmark-phase9.md), [`docs/benchmark-v1.0.md`](docs/benchmark-v1.0.md), [`docs/benchmark-v1.1.md`](docs/benchmark-v1.1.md), and [`docs/benchmark-v1.2.md`](docs/benchmark-v1.2.md) for measured `ReleaseFast` latencies and speedups.

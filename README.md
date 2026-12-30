# `lemma` (`v1.6.0`)

A standalone, **zero-dependency Zig 0.16.0** symbolic constraint, `SPACER` CHC invariant-synthesis, transcendental enclosure, quantifier-elimination, and proof-producing CDCL(T) SMT solver library, standalone CLI (`zig-out/bin/lemma`), and zero-overhead incremental C99 ABI library (`zig-out/lib/liblemma.a`, `zig-out/lib/liblemma.so`, `zig-out/include/lemma.h`, **`v1.6.0`**).

`lemma` is engineered for deterministic, nanosecond-to-millisecond compiler, GPU TensorCore/TMA/`tcgen05`, and physics verification:
- **`SPACER`-Style `CHC` / Inductive Loop-Invariant Synthesis (`v1.6.0`, `src/chc.zig`)**: Unifies `QeArena.projectLiaCube` Model-Based Projection (`MBP`), `LiaPdr` IC3/PDR, Dual Farkas cones, and McMillan Craig interpolation into a multi-predicate & non-linear **`ChcSolver`** supporting SMT-LIB2 `(set-logic HORN)` (`declare-rel`/`declare-var`/`rule`/`query` + `get-model`) and C99 `lemma_chc_solve` (**`1.11 ms`** on non-linear 4-predicate `HORN`, **`43.25 ms`** on 4-warp-group Blackwell `tcgen05` `s=2..7`, `n_tmem_bufs=2` pipelines), with **every synthesized invariant verified by the untouched `624`-line `ProofChecker`**.
- **Directed-Rounding Taylor-Model / Chebyshev `QF_NRA_TRANS` Solver (`v1.6.0`, `src/transcendental.zig`)**: Exact TwoSum/`@mulAdd` + `SoftFloat` outward-rounded `RealInterval`, degree-6 `TaylorModel1D`, `HC4` contractor, and pointwise Mean-Value Lipschitz factorization across **`exp`, `log`/`ln`, `tanh`, `sigmoid`, `silu`, `rsqrt`, `sqrt`, `sin`, `cos`, `abs`, `min`, `max`** — proving 2D `SiLU` Lipschitz bounds in **`27.55 µs` (`362.4×` faster** than 4,096-box interval grids) and 4D `softmax` `[0, 1]` enclosures in **`568.60 µs`** via C99 `lemma_check_transcendental_bound`.
- **Zero-Copy Batch Incremental Compiler Guard C99 API (`v1.6.0`, `lemma_solver_check_batch`)**: Pins warm `SparseTableau` + 4-model integer ring + warm-tableau B&B + `BvPropSolver` once across `N` compiler saturation guards, solving 64-guard polyhedral TMA batches in **`512.64 µs` (`8.01 µs/guard` = `109.9×` faster** than `64×` `lemma_check_sat_assuming`).
- **Hardware TensorCore `QF_FP`, `QF_ABV` Memory Regions & Exact `LIA`/`LRA` QE (`v1.5.0`)**: `FP4 E2M1` / `FP8 E4M3FN` / `FP8 E5M2` / `BF16` / `F16` / `F32` / 106-bit `F64` FMA & `NVFP4` `0-ULP` (**`41.8 ns`**), `AbvMemoryArena` (`134.8×` 64-store `QF_ABV`, **`825 ns`** 64-buffer sweep), and Dual Cooper + Gauss–Presburger `LIA` QE (**`1.49 µs` = `149,977×`**) + Loos–Weispfenning `LRA` QE with `LMPRF005` & Carcara `Alethe` proofs.
- **Word-Level `1..128`-Bit `QF_BV`, `O(Δ)` `push()`/`pop()`, Gröbner `NLSAT` & Core-Guided `RC2` (`v1.0`–`v1.4`)**: `word_bv_opt` modular congruence + Euclidean `udiv`/`urem` (`394.0×`), warm `SparseTableau` (`4.67 µs` = `699.9×`), `O(Δ)` `BvPropSolver` (`631 ns`), CSR+CSC + MIR `QF_LIA` (`131.7×`), Gröbner + CAD `NLSAT` (`9.8×`–`17.3×`), `CodeTree` E-matching + `MBQI`, `QF_SLIA` Brzozowski DFA (`25.6×`), `QF_DT`, and Stratified `RC2` MaxSAT/OMT (`56.9×`).

## Standalone CLI (`zig-out/bin/lemma`) & Incremental C99 ABI (`liblemma`)

```bash
# Build CLI + C99 static/shared libraries -> zig-out/bin/lemma, zig-out/lib/liblemma.{a,so}, zig-out/include/lemma.h
zig build

# Check CLI version (`lemma 1.6.0 ...`) and solve SMT-LIB2 / HORN / QF_NRA_TRANS files or interactive REPL
./zig-out/bin/lemma --version
./zig-out/bin/lemma problem.smt2
./zig-out/bin/lemma --timeout-ms=5000 --portfolio=4 --stats problem.smt2

# Emit backward-cone trimmed binary (LMPRF005) or Carcara-compatible Alethe proofs & verify with 624-line ProofChecker!
./zig-out/bin/lemma --proof-format=lmprf --emit-proof=out.lmprf unsat_query.smt2
./zig-out/bin/lemma --check-proof=out.lmprf                              # prints "valid" (exit 0)
./zig-out/bin/lemma --proof-format=alethe --emit-proof=out.alethe unsat_query.smt2
./zig-out/bin/lemma --check-proof=out.alethe                             # prints "valid" (exit 0)
```

```c
/* Embed from C99 / C++ / Rust / Python ctypes / MLIR / LLVM with zero runtime dependencies (`ldd -> statically linked`) */
#include "lemma.h"

LemmaSolver *s = lemma_new();

/* 1. SPACER CHC / Inductive Invariant Synthesis (`v1.6.0`, verified by 624L ProofChecker!) */
int chc_st = lemma_chc_solve(
    s,
    "(set-logic HORN) (declare-rel Inv (Int Int)) (declare-rel Err ()) "
    "(declare-var p Int) (declare-var c Int) (declare-var p1 Int) "
    "(rule (=> (and (= p 0) (= c 0)) (Inv p c))) "
    "(rule (=> (and (Inv p c) (< (- p c) 4) (= p1 (+ p 1))) (Inv p1 c))) "
    "(rule (=> (and (Inv p c) (> (- p c) 4)) Err)) (query Err)",
    32
); /* chc_st == LEMMA_SAT (safe); lemma_last_output(s) holds verified `(define-fun Inv ...)` */

/* 2. Directed-Rounding Taylor/Chebyshev Transcendental Bound Verification (`v1.6.0`) */
lemma_reset(s);
lemma_assert_smtlib(s, "(declare-const x Real) (and (>= x (- 6.0)) (<= x 6.0))");
double enc_lo = 0.0, enc_hi = 0.0;
int silu_ok = lemma_check_transcendental_bound(s, "(silu x)", -0.278465, 6.0, &enc_lo, &enc_hi); /* silu_ok == 1 */

/* 3. Zero-Copy Batch Incremental Compiler Guard Checking (`v1.6.0`, 109.9x faster!) */
lemma_reset(s);
lemma_assert_smtlib(s, "(declare-const cta Int) (declare-const tid Int) (and (>= cta 0) (< cta 16) (>= tid 0) (< tid 128))");
const char *guards[3] = { "(< (+ (* cta 4096) (* tid 32)) 0)", "(= cta 7)", "(>= (+ (* cta 4096) (* tid 32)) 65536)" };
int batch_res[3];
lemma_solver_check_batch(s, guards, 3, batch_res); /* { LEMMA_UNSAT, LEMMA_SAT, LEMMA_UNSAT } */

(void)chc_st; (void)silu_ok;
lemma_free(s);
```

## Architecture & Modules (`v1.6.0`)

| Module | File | Responsibility |
| --- | --- | --- |
| **Symbolic Expression Arena** | `src/expr.zig` | Flat hashconsed arena (`ExprId: u32`, `VarId: u32`, `ExprArena`) with canonical sorted affine sums, `add`/`sub`/`mul`/`floordiv`/`mod`/`min`/`max`/`select`, comparisons, boolean connectives, and deterministic `simplify()`. |
| **Interval + Modular Analyzer** | `src/analyzer.zig` | Halide/TVM-grade signed 128-bit `Interval { lo, hi }` + `Modular { rem, mod }`, CRT `meet`, scoped `pushScope`/`popScope`, and **zero-allocation hot queries** (`canProve`, `canProveBounds`, `canProveAligned` in `1.7 µs`). |
| **`SPACER` `CHC` & `tcgen05` Invariant Engine** | `src/chc.zig`, `src/interpolant.zig` | **Multi-predicate & non-linear `ChcSolver` (`(set-logic HORN)` `declare-rel`/`rule`/`query`, `1.11 ms` non-linear 4-pred `HORN`)** combining `QeArena.projectLiaCube` MBP, `LiaPdr` IC3/PDR, Dual Farkas cones, McMillan Craig interpolation, and Blackwell `tcgen05` `s=2..7` `n_tmem_bufs=2` verification, 100% checked by `624L` `ProofChecker`. |
| **Directed-Rounding `QF_NRA_TRANS` Solver** | `src/transcendental.zig`, `src/smtlib.zig` | **TwoSum/`@mulAdd` + `SoftFloat` outward-rounded `RealInterval`, degree-6 `TaylorModel1D`, `HC4` contractor, and MVT Lipschitz factorization (`27.55 µs` = `362.4×` speedup)** over `exp`, `log`, `tanh`, `sigmoid`, `silu`, `rsqrt`, `sqrt`, `sin`, `cos`, `abs`, `min`, `max`. |
| **Incremental Sparse Simplex + Batch `QF_LIA`** | `src/simplex.zig`, `src/lia.zig`, `src/smt.zig` | **CSR+CSC `SparseTableau` with steepest-edge pricing, warm `O(Δ)` `push`/`pop` (`4.67 µs`), `tryBatchCheckPinnedGuards` (`8.01 µs/guard` = `109.9×` batch speedup)**, Watch-FBBT, `c-MIR`/`k-MIR`, Hermite GCD & cone-trimmed `PresburgerProof`. |
| **Exact `LIA` / `LRA` Quantifier Elimination (`QE`)** | `src/qe.zig`, `src/smtlib.zig` | **Positive-NNF Dual Cooper + Gauss–Presburger Equality Substitution (`1.49 µs` = `149,977×` speedup)**, single-cube $O(|C|)$ **MBP (`projectLiaCube`)**, **Loos–Weispfenning `LRA` virtual substitution**, and `LMPRF005`/`Alethe` proof export. |
| **Exact 0-1 ILP Solver** | `src/ilp.zig` | Branch-and-Bound with fixpoint 0-1 propagation and exact `i128` dual-certified LP relaxation bounds (`solveEgraphDagExtraction`, `solveSpmdSharding`). |
| **Trusted Proof Checker (`624L`)** | `src/proof.zig` | Self-contained **624-line** (`<= 700`-line hard limit, **untouched**) stdlib-only trusted kernel (`ProofChecker.verifyChecked`) verifying Farkas, Chvátal–Gomory/MIR, Presburger B&B, interval/modular, EUF congruence, DRAT/RUP SAT, and combined CDCL(T) `.smt` certificates. |
| **Hardware TensorCore & Mixed-Precision `QF_FP`** | `src/fp_mixed.zig`, `src/fp.zig`, `src/alive.zig` | **`FP4 E2M1` (`1-2-1`), `FP8 E4M3FN`, `FP8 E5M2`, `BF16`, `F16`, `F32`, and bit-exact 106-bit two-limb `F64` FMA**, `.satfinite` (`to_fp_sat`), `NVFP4`/`MX` TensorCore dot-product ULP verification (`41.8 ns`), 3-tier `FpTheoryEngine`, and Alive2 rewrite prover. |
| **`QF_ABV` Memory-Region & Pointer-Alias Solver** | `src/abv_memory.zig`, `src/arrays.zig` | **`MemRegion` + `AbvMemoryArena` ($O(N \log N)$ `825 ns` across 64 buffers / `2,016` pairs)**, 2-adic difference-polynomial GCD congruence + `ModResidue` store-chain forwarding (`134.8×` on 64-store `QF_ABV`), plus McCarthy RoW / `as const` / `(_ map f)`. |
| **Word-Level `1..128`-Bit `QF_BV` & Modular Congruence** | `src/word_bv_opt.zig`, `src/bv_prop.zig`, `src/bv.zig`, `src/bv_opt.zig`, `src/bv_sls.zig` | **$\mathbb{Z}/2^w\mathbb{Z}$ `AffinePoly16` linearizer + 2-adic Hensel elimination + mask fusion + `Known-Bits × Interval × ModResidue` CRT reduced product + Euclidean `udiv`/`urem` (`394.0×` 64b TMA, `252.3×` 128b `udiv`)**, `O(Δ)` `push`/`pop` (`631 ns`), and `bv2nat`/`int2bv` bridge. |
| **CDCL SAT Core + CaDiCaL Inprocessing** | `src/sat.zig`, `src/inprocess.zig` | Flat SoA 2-Watched-Literal CDCL with EVSIDS + rephasing, 1-UIP minimization, tiered LBD DB, BVE, ELS, SSR, vivification, probing + HBR, scoped `orig_clauses_log`, and conflict-driven `analyzeFinal` `unsatCore()`. |
| **EUF, Datatypes, Code-Tree Quantifiers & `MBQI`** | `src/euf.zig`, `src/datatypes.zig`, `src/quant.zig`, `src/mbqi.zig` | Nieuwenhuis–Oliveras $O(\log N)$ LCA Congruence Closure (`EUF`), inductive `QF_DT` datatypes, **compiled `CodeTree` VM (`4.8×`)**, and Ge–de Moura **MBQI**. |
| **Gröbner Ideal + Incremental `NLSAT` (`QF_NRA`/`QF_NIA`)** | `src/poly.zig`, `src/nlsat.zig`, `src/nia.zig` | **Buchberger/Gröbner S-polynomial ideal reduction (`9.8×` 4-sphere, `17.3×` 4D friction cone)**, `0.30 µs` incremental `NlsatSolver` `push`/`pop`, and McCallum CAD projection. |
| **Strings/Regex & `RC2` MaxSAT/OMT** | `src/strings.zig`, `src/omt.zig`, `src/portfolio.zig` | **`QF_S`/`QF_SLIA` Brzozowski DFA (`25.6×`)**, Stratified `RC2` MaxSAT/OMT (`56.9×`), and multi-threaded proof-producing `PortfolioSolver`. |
| **Unified `Solver`, Proof I/O, CLI & C99 `liblemma`** | `src/smtlib.zig`, `src/proof_io.zig`, `src/cli_runner.zig`, `src/c_abi.zig`, `include/lemma.h` | **`root.Solver` + C99 `lemma_chc_solve` / `lemma_check_transcendental_bound` / `lemma_solver_check_batch` / `lemma_qe_lia` / `lemma_fp_check_mixed_ulp` / `lemma_abv_check_disjoint`**, `LMPRF005` & `Alethe` export, and standalone `lemma 1.6.0` CLI. |

## Building, Testing & Benchmarking

Requires Zig `0.16.0` (zero external dependencies):

```bash
# Format check
zig fmt --check src/ bench/ build.zig build.zig.zon

# Build standalone CLI + C99 static/shared libraries -> zig-out/{bin/lemma,lib/liblemma.a,lib/liblemma.so,include/lemma.h}
zig build -Doptimize=ReleaseSafe

# Full unit, integration, CLI subprocess, strict C99 static/shared -Werror -pedantic ABI, & exhaustive OOM tests (114/114 + C99)
zig build test --summary all
zig build test -Doptimize=ReleaseSafe --summary all

# Phase 1 – Phase 16 (v1.6.0) ReleaseFast microbenchmarks
zig build bench -Doptimize=ReleaseFast
```

See [`docs/benchmark-v1.0.md`](docs/benchmark-v1.0.md), [`docs/benchmark-v1.1.md`](docs/benchmark-v1.1.md), [`docs/benchmark-v1.2.md`](docs/benchmark-v1.2.md), [`docs/benchmark-v1.3.md`](docs/benchmark-v1.3.md), [`docs/benchmark-v1.4.md`](docs/benchmark-v1.4.md), [`docs/benchmark-v1.5.md`](docs/benchmark-v1.5.md), and [`docs/benchmark-v1.6.md`](docs/benchmark-v1.6.md) for measured `ReleaseFast` latencies and speedups.

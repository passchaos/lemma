# `lemma` (`v1.5.0`)

A standalone, **zero-dependency Zig 0.16.0** symbolic constraint, invariant-synthesis, quantifier-elimination, and proof-producing CDCL(T) SMT solver library, standalone CLI (`zig-out/bin/lemma`), and zero-overhead incremental C99 ABI library (`zig-out/lib/liblemma.a`, `zig-out/lib/liblemma.so`, `zig-out/include/lemma.h`, **`v1.5.0`**).

`lemma` is engineered for deterministic, nanosecond-to-millisecond compiler, GPU TensorCore/TMA, and physics verification:
- **Hardware TensorCore & Mixed-Precision `QF_FP` Engine (`v1.5.0`, `src/fp_mixed.zig` + `src/fp.zig`)**: First-class bit-exact **`FP4 E2M1` (`1-2-1`), `FP8 E4M3FN` (`1-4-3`), `FP8 E5M2` (`1-5-2`), `BF16` (`1-8-7`), `F16` (`1-5-10`), `F32`, and 106-bit two-limb `F64` FMA**, PTX `.satfinite` saturating casts (`to_fp_sat`), `NVFP4` (`UE4M3`) / `MX` (`E8M0`) micro-block scaled dot-products (**`41.8 ns/op` = `21,691,282×` faster** than bit-blasting), and C99 `lemma_fp_check_mixed_ulp` (**`4.10 µs/op`**).
- **Interval-Indexed `QF_ABV` Symbolic Memory-Region & Pointer-Alias Solver (`v1.5.0`, `src/abv_memory.zig`)**: Unifies $\mathbb{Z}/2^w\mathbb{Z}$ `AffinePoly16` modular differences, **2-adic difference-polynomial GCD congruence**, CRT `ModResidue` (`x ≡ r mod stride`), and `Known-Bits × Interval` domains — fast-forwarding 64-store `QF_ABV` chains **`118.5×` faster** (`348 µs` vs `41.25 ms`), sweeping all `2,016` pairs of 64 TMA/TMEM buffers in **`830.3 ns`**, and exposing C99 `lemma_abv_check_disjoint`.
- **Exact `LIA` / `LRA` Quantifier Elimination + Proof-Carrying `LMPRF005` / `Alethe` Export (`v1.5.0`, `src/qe.zig`)**: Positive-NNF **Dual Cooper + Gauss–Presburger Equality Substitution** (**`1.48 µs/op` = `151,086×` faster** than pure Cooper on `4096B`-strided TMA schedules; **`3.71 µs/op`** via C99 `lemma_qe_lia`), single-cube $O(|C|)$ **Model-Based Projection (`projectLiaCube`)**, **Loos–Weispfenning `LRA` virtual substitution**, and full `LMPRF005` + Carcara `Alethe` proof generation verified by the **untouched `624`-line** `src/proof.zig` kernel (`<= 700L`).
- **Word-Level `1..128`-Bit `QF_BV` & True `O(Δ)` Incremental `push()`/`pop()` (`v1.4.0`)**: `word_bv_opt` modular congruence + Euclidean `udiv`/`urem` (**`352.6×`** 64b TMA, **`251.7×`** 128b `udiv`), level-0-pinned warm `SparseTableau` (**`4.55 µs/op` = `738.1×` faster** than fresh re-solve), `O(Δ)` `BvPropSolver` `push`/`pop` (**`612 ns/op` = `190.4×`**), CSR+CSC + MIR `QF_LIA` (`161.2×`), Gröbner + `NLSAT` CAD `QF_NRA`/`QF_NIA` (`9.9×`–`16.2×`), `CodeTree` E-matching + `MBQI`, `QF_SLIA` Brzozowski DFA (`23.4×`), `QF_DT`, Craig interpolation, IC3/PDR CHC, and Stratified `RC2` MaxSAT/OMT.

## Standalone CLI (`zig-out/bin/lemma`) & Incremental C99 ABI (`liblemma`)

```bash
# Build CLI + C99 static/shared libraries -> zig-out/bin/lemma, zig-out/lib/liblemma.{a,so}, zig-out/include/lemma.h
zig build

# Check CLI version (`lemma 1.5.0 ...`) and solve SMT-LIB2 files or interactive REPL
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

/* 1. Exact Presburger LIA Quantifier Elimination (`v1.5.0`) */
const char *qf = lemma_qe_lia(s, "(exists ((k Int)) (and (= n (* 2 k)) (>= k 0)))");
/* qf => "(and (>= n 0) (= (mod n 2) 0))" */

/* 2. Hardware Mixed-Precision QF_FP ULP Verification (`FP4 E2M1` / `FP8 E4M3` / `BF16` / `F16` / `F32` / `F64`, `v1.5.0`) */
lemma_reset(s);
lemma_assert_smtlib(s, "(declare-const a Float8E4M3) (declare-const b Float8E4M3) (declare-const c Float32)");
uint64_t worst_ulp = 0;
int ok_fp = lemma_fp_check_mixed_ulp(
    s,
    "(fp.fma RNE ((_ to_fp 8 24) RNE a) ((_ to_fp 8 24) RNE b) c)",
    "(fp.add RNE (fp.mul RNE ((_ to_fp 8 24) RNE a) ((_ to_fp 8 24) RNE b)) c)",
    0,
    &worst_ulp
); /* ok_fp == 1, worst_ulp == 0 */

/* 3. Symbolic QF_ABV Memory-Slice Disjointness (`v1.5.0`) */
lemma_reset(s);
lemma_set_bv_word_prop(s, 1);
lemma_assert_smtlib(s, "(declare-const smem (_ BitVec 64)) (declare-const k (_ BitVec 64)) (declare-const m (_ BitVec 64))");
int disjoint = lemma_abv_check_disjoint(
    s,
    "(bvadd smem (bvshl k #x0000000000000009))", 256,
    "(bvadd smem (bvadd (bvshl m #x0000000000000009) #x0000000000000100))", 256
); /* disjoint == 1 across all 2^64 pointers & stage indices! */

(void)qf; (void)ok_fp; (void)disjoint;
lemma_free(s);
```

## Architecture & Modules (`v1.5.0`)

| Module | File | Responsibility |
| --- | --- | --- |
| **Symbolic Expression Arena** | `src/expr.zig` | Flat hashconsed arena (`ExprId: u32`, `VarId: u32`, `ExprArena`) with canonical sorted affine sums, `add`/`sub`/`mul`/`floordiv`/`mod`/`min`/`max`/`select`, comparisons, boolean connectives, and deterministic `simplify()`. |
| **Interval + Modular Analyzer** | `src/analyzer.zig` | Halide/TVM-grade signed 128-bit `Interval { lo, hi }` + `Modular { rem, mod }`, CRT `meet`, scoped `pushScope`/`popScope`, and **zero-allocation hot queries** (`canProve`, `canProveBounds`, `canProveAligned` in `1.7 µs`). |
| **Incremental Sparse Simplex + MIR `QF_LIA`/`LRA`** | `src/simplex.zig`, `src/lia.zig`, `src/smt.zig` | **CSR+CSC `SparseTableau` with steepest-edge pricing, Steinitz `push()`/`pop()`, `addUnboundedSlackRow` warm incremental basis (`4.55 µs` = `738.1×` speedup)**, Watch-FBBT, `c-MIR`/`k-MIR`, Hermite GCD & cone-trimmed `PresburgerProof` (`161.2×` on 356-var ILP). |
| **Exact `LIA` / `LRA` Quantifier Elimination (`QE`)** | `src/qe.zig`, `src/smtlib.zig` | **Positive-NNF Dual Cooper + Gauss–Presburger Equality Substitution (`1.48 µs` = `151,086×` speedup)**, single-cube $O(|C|)$ **MBP (`projectLiaCube`)**, **Loos–Weispfenning `LRA` virtual substitution**, polarity-safe Euclidean `div`/`mod`/`divisible`, and `LMPRF005`/`Alethe` proof export. |
| **Exact 0-1 ILP Solver** | `src/ilp.zig` | Branch-and-Bound with fixpoint 0-1 propagation and exact `i128` dual-certified LP relaxation bounds (`solveEgraphDagExtraction`, `solveSpmdSharding`). |
| **Trusted Proof Checker (`624L`)** | `src/proof.zig` | Self-contained **624-line** (`<= 700`-line hard limit, **untouched**) stdlib-only trusted kernel (`ProofChecker.verifyChecked`) verifying Farkas, Chvátal–Gomory/MIR, Presburger B&B, interval/modular, EUF congruence, DRAT/RUP SAT, and combined CDCL(T) `.smt` certificates. |
| **Hardware TensorCore & Mixed-Precision `QF_FP`** | `src/fp_mixed.zig`, `src/fp.zig`, `src/alive.zig` | **`FP4 E2M1` (`1-2-1`), `FP8 E4M3FN`, `FP8 E5M2`, `BF16`, `F16`, `F32`, and bit-exact 106-bit two-limb `F64` FMA**, `.satfinite` (`to_fp_sat`), `NVFP4`/`MX` TensorCore dot-product ULP verification (`41.8 ns`), 3-tier `FpTheoryEngine`, and Alive2 rewrite prover. |
| **`QF_ABV` Memory-Region & Pointer-Alias Solver** | `src/abv_memory.zig`, `src/arrays.zig` | **`MemRegion` + `AbvMemoryArena` ($O(N \log N)$ `830.3 ns` across 64 buffers / `2,016` pairs)**, 2-adic difference-polynomial GCD congruence + `ModResidue` store-chain forwarding (`118.5×` on 64-store `QF_ABV`), plus McCarthy RoW / `as const` / `(_ map f)`. |
| **Word-Level `1..128`-Bit `QF_BV` & Modular Congruence** | `src/word_bv_opt.zig`, `src/bv_prop.zig`, `src/bv.zig`, `src/bv_opt.zig`, `src/bv_sls.zig` | **$\mathbb{Z}/2^w\mathbb{Z}$ `AffinePoly16` linearizer + 2-adic Hensel elimination + mask fusion + `Known-Bits × Interval × ModResidue` CRT reduced product + Euclidean `udiv`/`urem` (`352.6×` 64b TMA, `251.7×` 128b `udiv`)**, `O(Δ)` `push`/`pop` (`612 ns`), and `bv2nat`/`int2bv` bridge. |
| **CDCL SAT Core + CaDiCaL Inprocessing** | `src/sat.zig`, `src/inprocess.zig` | Flat SoA 2-Watched-Literal CDCL with EVSIDS + rephasing, 1-UIP minimization, tiered LBD DB, BVE, ELS, SSR, vivification, probing + HBR, scoped `orig_clauses_log`, and conflict-driven `analyzeFinal` `unsatCore()`. |
| **EUF, Datatypes, Code-Tree Quantifiers & `MBQI`** | `src/euf.zig`, `src/datatypes.zig`, `src/quant.zig`, `src/mbqi.zig` | Nieuwenhuis–Oliveras $O(\log N)$ LCA Congruence Closure (`EUF`), inductive `QF_DT` datatypes, **compiled `CodeTree` VM (`4.8×`)**, and Ge–de Moura **MBQI**. |
| **Gröbner Ideal + Incremental `NLSAT` (`QF_NRA`/`QF_NIA`)** | `src/poly.zig`, `src/nlsat.zig`, `src/nia.zig` | **Buchberger/Gröbner S-polynomial ideal reduction (`9.9×` 4-sphere, `16.2×` 4D friction cone)**, `0.30 µs` incremental `NlsatSolver` `push`/`pop`, and McCallum CAD projection. |
| **Strings/Regex, Interpolation, CHC & `RC2` OMT** | `src/strings.zig`, `src/interpolant.zig`, `src/chc.zig`, `src/omt.zig` | **`QF_S`/`QF_SLIA` Brzozowski DFA (`23.4×`)**, Craig interpolants, unbounded `LiaPdr`/`PropPdr` CHC, and Stratified `RC2` MaxSAT/OMT. |
| **Unified `Solver`, Proof I/O, CLI & C99 `liblemma`** | `src/smtlib.zig`, `src/proof_io.zig`, `src/cli_runner.zig`, `src/c_abi.zig`, `include/lemma.h` | **`root.Solver` + C99 `lemma_qe_lia` / `lemma_fp_check_mixed_ulp` / `lemma_abv_check_disjoint` / `lemma_solver_*`**, zero-replay `LMPRF005` & `Alethe` export, `BackwardRupTrimmer`, and standalone `lemma 1.5.0` CLI. |

## Building, Testing & Benchmarking

Requires Zig `0.16.0` (zero external dependencies):

```bash
# Format check
zig fmt --check src/ bench/ build.zig build.zig.zon

# Build standalone CLI + C99 static/shared libraries -> zig-out/{bin/lemma,lib/liblemma.a,lib/liblemma.so,include/lemma.h}
zig build -Doptimize=ReleaseSafe

# Full unit, integration, CLI subprocess, strict C99 static/shared -Werror -pedantic ABI, & exhaustive OOM tests (109/109 + C99)
zig build test --summary all
zig build test -Doptimize=ReleaseSafe --summary all

# Phase 1 – Phase 15 (v1.5.0) ReleaseFast microbenchmarks
zig build bench -Doptimize=ReleaseFast
```

See [`docs/benchmark-v1.0.md`](docs/benchmark-v1.0.md), [`docs/benchmark-v1.1.md`](docs/benchmark-v1.1.md), [`docs/benchmark-v1.2.md`](docs/benchmark-v1.2.md), [`docs/benchmark-v1.3.md`](docs/benchmark-v1.3.md), [`docs/benchmark-v1.4.md`](docs/benchmark-v1.4.md), and [`docs/benchmark-v1.5.md`](docs/benchmark-v1.5.md) for measured `ReleaseFast` latencies and speedups.

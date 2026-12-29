# `lemma` (`v1.4.0`)

A standalone, **zero-dependency Zig 0.16.0** symbolic constraint, invariant-synthesis, and proof-producing CDCL(T) SMT solver library, standalone CLI (`zig-out/bin/lemma`), and zero-overhead incremental C99 ABI library (`zig-out/lib/liblemma.a`, `zig-out/lib/liblemma.so`, `zig-out/include/lemma.h`, **`v1.4.0`**).

`lemma` is engineered for deterministic, sub-microsecond to millisecond compiler & GPU schedule verification:
- **Word-Level `1..128`-Bit `QF_BV` Modular/Algebraic Rewriter & Congruence Engine (`v1.4.0`, `src/word_bv_opt.zig` + `src/bv_prop.zig`)**: $\mathbb{Z}/2^w\mathbb{Z}$ `AffinePoly16` linearizer + 2-adic Hensel Gauss–Jordan elimination + complementary mask fusion + `Known-Bits × Interval × ModResidue (x ≡ r mod stride)` CRT reduced product + Euclidean `(q*S + r) /u S` & `%u S` (**`349.7×` speedup** vs bit-blasting on 64-bit TMA `4096B/384B` VCs, **`251.4×` speedup** on 128-bit `384B` Euclidean `bvudiv`, **`301.6×`** on 64-bit XOR+`sdiv`/`srem`, **`10,989×`** on 64-bit `BvSLS`).
- **True `O(Δ)` Incremental `push()`/`pop()` & Assumption-Driven Unsat Cores (`v1.4.0`, `Solver` + C99 `lemma_solver_*`)**: Level-0-pinned warm `SparseTableau` Simplex (**`4.57 µs/op` = `681.6×` faster** than fresh re-solve, **`54.0×` faster** than cold Simplex on 120-var compiler schedules) + event-driven `O(Δ)` `BvPropSolver` worklist (**`609.5 ns/op` = `191.3×` faster** than full-DAG reset) + conflict-pruned QuickXplain assumption cores across `CDCL(T)`, `QF_LIA`, `QF_BV`, and `QF_FP`.
- **Proof-Carrying `LMPRF005` & Carcara `Alethe` Certificates Verified by an Untouched `624`-Line Kernel (`src/proof.zig <= 700L`)**: Zero-replay incremental `push`/`pop`/`checkSatAssuming` core proofs (**`2.1×` faster** emitting & checking both `LMPRF005` + `Alethe`), `1..128`-bit word-level `QF_BV` proof synthesis (**`94.8 µs/op`** on 128-bit `384B` `bvudiv`), and `BackwardRupTrimmer` (`5.58×` smaller `LMPRF005`, `3.98×` smaller `Alethe`, `10.1×` faster verify).
- **Rich Multi-Theory Engine**: CSR+CSC `SparseTableau` + Watch-FBBT + `c-MIR`/`k-MIR` `QF_LIA` (`149.1×` on 356-var/820-row scheduling+spill ILPs), word-level `bv2nat`/`(_ int2bv w)` bridge, hybrid `FpAbsVal` + `SoftFloat` + bit-exact IEEE-754 `QF_FP` (`2,534×`), Buchberger/Gröbner + `NLSAT` CAD `QF_NRA`/`QF_NIA` (`9.8×`–`16.1×`, `0.30 µs` `push`/`pop`), compiled `CodeTree` E-matching + Array `MBQI`, `QF_SLIA` Brzozowski DFA (`23.5×`), `QF_DT`, Craig interpolation, IC3/PDR CHC, and Stratified `RC2` MaxSAT/OMT.

## Standalone CLI (`zig-out/bin/lemma`) & Incremental C99 ABI (`liblemma`)

```bash
# Build CLI + C99 static/shared libraries -> zig-out/bin/lemma, zig-out/lib/liblemma.{a,so}, zig-out/include/lemma.h
zig build

# Check CLI version (`lemma 1.4.0 ...`) and solve SMT-LIB2 files or interactive REPL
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

/* 1. Incremental O(delta) push/pop + check_assuming + minimized unsat core + LMPRF005/Alethe proof (`v1.4.0`) */
lemma_assert_smtlib(s, "(declare-const s0 Int) (declare-const s1 Int) (>= (- s1 s0) 16) (>= s0 0)");
lemma_solver_push(s, 1);
const char *assumps[2] = { "(<= s0 64)", "(<= s1 8)" };
if (lemma_solver_check_assuming(s, assumps, 2) == LEMMA_UNSAT) {
    size_t core_count = 0, lm_len = 0, al_len = 0;
    const uint8_t *lm_bytes = NULL;
    const char *core = lemma_solver_unsat_core(s, &core_count); /* core_count == 1, "((<= s1 8))" */
    lemma_emit_proof(s, LEMMA_PROOF_LMPRF, &lm_bytes, &lm_len);
    const char *alethe = lemma_get_proof_alethe(s, &al_len);
    int ok_lm = lemma_verify_proof_buffer(lm_bytes, lm_len);                   /* 1 == valid */
    int ok_al = lemma_verify_proof_buffer((const uint8_t *)alethe, al_len);    /* 1 == valid */
    (void)core; (void)ok_lm; (void)ok_al;
}
lemma_solver_pop(s, 1);
lemma_free(s);
```

## Architecture & Modules (`v1.4.0`)

| Module | File | Responsibility |
| --- | --- | --- |
| **Symbolic Expression Arena** | `src/expr.zig` | Flat hashconsed arena (`ExprId: u32`, `VarId: u32`, `ExprArena`) with canonical sorted affine sums, `add`/`sub`/`mul`/`floordiv`/`mod`/`min`/`max`/`select`, comparisons, boolean connectives, and deterministic `simplify()`. |
| **Interval + Modular Analyzer** | `src/analyzer.zig` | Halide/TVM-grade signed 128-bit `Interval { lo, hi }` + `Modular { rem, mod }`, CRT `meet`, scoped `pushScope`/`popScope`, and **zero-allocation hot queries** (`canProve`, `canProveBounds`, `canProveAligned` in `1.7 µs`). |
| **Incremental Sparse Simplex + MIR `QF_LIA`/`LRA`** | `src/simplex.zig`, `src/lia.zig`, `src/smt.zig` | **CSR+CSC `SparseTableau` with steepest-edge pricing, Steinitz `push()`/`pop()`, `addUnboundedSlackRow` warm incremental basis (`4.57 µs` = `681.6×` speedup)**, Watch-FBBT, `c-MIR`/`k-MIR`, Hermite GCD & cone-trimmed `PresburgerProof` (`149.1×` on 356-var ILP). |
| **Exact 0-1 ILP Solver** | `src/ilp.zig` | Branch-and-Bound with fixpoint 0-1 propagation and exact `i128` dual-certified LP relaxation bounds (`solveEgraphDagExtraction`, `solveSpmdSharding`). |
| **Trusted Proof Checker (`624L`)** | `src/proof.zig` | Self-contained **624-line** (`<= 700`-line hard limit, **untouched**) stdlib-only trusted kernel (`ProofChecker.verifyChecked`) verifying Farkas, Chvátal–Gomory/MIR, Presburger B&B, interval/modular, EUF congruence, DRAT/RUP SAT, and combined CDCL(T) `.smt` certificates. |
| **Word-Level `1..128`-Bit `QF_BV` & Modular Congruence** | `src/word_bv_opt.zig`, `src/bv_prop.zig`, `src/bv.zig`, `src/bv_opt.zig`, `src/bv_sls.zig` | **$\mathbb{Z}/2^w\mathbb{Z}$ `AffinePoly16` linearizer + 2-adic Hensel elimination + mask fusion + `Known-Bits × Interval × ModResidue` CRT reduced product + Euclidean `udiv`/`urem` (`349.7×` 64b TMA, `251.4×` 128b `udiv`)**, **`O(Δ)` `users` worklist `push`/`pop` (`609.5 ns`)**, `1..128`-bit `LMPRF005`/`Alethe` proof synthesis (`94.8 µs`), and `bv2nat`/`int2bv` bridge. |
| **CDCL SAT Core + CaDiCaL Inprocessing** | `src/sat.zig`, `src/inprocess.zig` | Flat SoA 2-Watched-Literal CDCL with EVSIDS + rephasing, 1-UIP minimization, tiered LBD DB, BVE, ELS, SSR, vivification, probing + HBR, scoped `orig_clauses_log`, and conflict-driven `analyzeFinal` `unsatCore()`. |
| **EUF, Combinator Arrays & Datatypes** | `src/euf.zig`, `src/arrays.zig`, `src/datatypes.zig` | Nieuwenhuis–Oliveras $O(\log N)$ LCA Congruence Closure (`EUF`), McCarthy RoW + `as const` + `(_ map f)` `QF_AX`/`QF_AUFLIA`/`QF_ABV` Arrays, and inductive `QF_DT` datatypes. |
| **Hybrid IEEE-754 `QF_FP` & Alive2** | `src/fp.zig`, `src/alive.zig` | Full SMT-LIB2 `(_ FloatingPoint eb sb)` (`FP8`, `BF16`, `Float16`, `Float32`, `Float64`), all 5 rounding modes, `fp.sqrt`/`fp.div`/`fp.fma`, **3-tier `FpTheoryEngine`** (`FpAbsVal` `2,534×` -> 0-ULP `SoftFloat` -> `FpBuilder`), incremental `push`/`pop`/`checkSatAssuming` cores, and Alive2 verifier. |
| **Code-Tree Quantifiers & Array `MBQI`** | `src/quant.zig`, `src/mbqi.zig` | **Compiled `CodeTree` VM + inverted argument-posting multi-trigger joins (`5.1×`)**, quantified `select`/`store`/LIA range invariants (`28.7 µs` on `10^12` domain), and Ge–de Moura **MBQI**. |
| **Gröbner Ideal + Incremental `NLSAT` (`QF_NRA`/`QF_NIA`)** | `src/poly.zig`, `src/nlsat.zig`, `src/nia.zig` | **Buchberger/Gröbner S-polynomial ideal reduction (`9.8×` 4-sphere, `16.1×` 4D friction cone)**, `0.30 µs` incremental `NlsatSolver` `push`/`pop`, and McCallum CAD projection. |
| **Strings/Regex, Interpolation, CHC & `RC2` OMT** | `src/strings.zig`, `src/interpolant.zig`, `src/chc.zig`, `src/omt.zig` | **`QF_S`/`QF_SLIA` Brzozowski DFA (`23.5×`)**, Craig interpolants, unbounded `LiaPdr`/`PropPdr` CHC, and Stratified `RC2` MaxSAT/OMT. |
| **Unified `Solver`, Proof I/O, CLI & C99 `liblemma`** | `src/smtlib.zig`, `src/proof_io.zig`, `src/cli_runner.zig`, `src/c_abi.zig`, `include/lemma.h` | **`root.Solver` + C99 `lemma_solver_push`/`pop`/`check_assuming`/`unsat_core`**, zero-replay `LMPRF005` & `Alethe` export, `BackwardRupTrimmer`, and standalone `lemma 1.4.0` CLI. |

## Building, Testing & Benchmarking

Requires Zig `0.16.0` (zero external dependencies):

```bash
# Format check
zig fmt --check src/ bench/ build.zig build.zig.zon

# Build standalone CLI + C99 static/shared libraries -> zig-out/{bin/lemma,lib/liblemma.a,lib/liblemma.so,include/lemma.h}
zig build -Doptimize=ReleaseSafe

# Full unit, integration, CLI subprocess, strict C99 static/shared -Werror ABI, & exhaustive OOM tests (104/104 + C99)
zig build test --summary all
zig build test -Doptimize=ReleaseSafe --summary all

# Phase 1 – Phase 14 (v1.4.0) ReleaseFast microbenchmarks
zig build bench -Doptimize=ReleaseFast
```

See [`docs/benchmark-v1.0.md`](docs/benchmark-v1.0.md), [`docs/benchmark-v1.1.md`](docs/benchmark-v1.1.md), [`docs/benchmark-v1.2.md`](docs/benchmark-v1.2.md), [`docs/benchmark-v1.3.md`](docs/benchmark-v1.3.md), and [`docs/benchmark-v1.4.md`](docs/benchmark-v1.4.md) for measured `ReleaseFast` latencies and speedups.

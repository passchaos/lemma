# `lemma v1.9.0` (Phase 19) Benchmark & Verification Report

## Environment & Compiled Closure (`v1.9.0`)

- **Compiler**: `/nav_env/tmp/opencode/zig-aarch64-linux-0.16.0/zig` (`0.16.0`, `aarch64-linux`, CPU-only, 0 GPU runs)
- **External Dependencies (`build.zig.zon`)**: **None (`0`)** — pure Zig `std` only; zero `libc` linkage; zero C ABI (`@cImport`/`@cInclude`/`extern`/`export`); static ReleaseSafe CLI (`NO_INTERP_NO_DYNAMIC`, verified via `readelf -l`).
- **Trusted Proof Kernel (`src/proof.zig`)**: **624 lines** (SHA-256 `7e8252fc9507fd3d56d180fbff40951835e204aafcae1322c44952120e0ead6c`, strictly byte-identical).
- **New & Upgraded `v1.9.0` Modules (`src/root.zig`, `pub const version = "1.9.0"`)**:
  - **FP `satfinite` `.bv` & Exact Scientific `BigRat` Closure (`src/fp.zig`, `src/rational_simplex.zig`, `src/smtlib.zig`)**: Complete signed/unsigned bitvector-to-FP `satfinite` overflow clamping (`±max_finite`, never `±Inf`) across all 7 FP formats (`FP4 E2M1`, `FP8 E4M3FN`, `FP8 E5M2`, `BF16`, `F16`, `F32`, `F64`) × all 5 IEEE-754 rounding modes (`RNE`, `RNA`, `RTP`, `RTN`, `RTZ`); exact arbitrary-precision scientific-notation `BigRat.parseDecimal` (`1.0e-400`, `1e-17`, `-2.5e350`) with zero lossy `f64` fallback.
  - **Incremental Push/Pop Exact-Rational Dual Simplex + Theory Propagation & Minimal Farkas IIS (`src/rational_simplex.zig`, `src/lia.zig`, `src/smtlib.zig`)**: Persistent warm-basis `RationalSimplex` (`push()` / zero-alloc `pop()` with lazy Steinitz basis exchange & Dutertre–de Moura non-basic invariant restoration), exact-rational row-level bound-tightening propagation (`propagateBounds`), verified inclusion-minimal Farkas UNSAT-core extraction (`extractMinimalFarkasConflict`, strictly checked by `verifyFarkasCertificate`), `LiaSolver` incremental rational API, and SMT-LIB2 `QF_LRA` persistent warm-basis solving (`enable_inc_lra`) with minimal Farkas CDCL conflict clauses.
  - **Word-Level `QF_BV` / `QF_UFBV` Structural Pre-Simplifier + Nelson-Oppen EUF-BV Combination (`src/bv_simplify.zig`, `src/smt.zig`, `src/smtlib.zig`)**: Hashconsed `1..128`-bit `BvSimplifier` with `Known-Bits × Unsigned/Signed Interval` (`BvDomain`) transfer functions, `concat`/`extract`/`zero_extend`/`sign_extend` slicing & low-bit ring pushdown, constant-shift/alignment-mask/power-of-two `mul`/`udiv`/`urem` folding, wrapping `mod 2^w` linear cancellation + 2-adic GCD infeasibility + odd-coefficient inversion, `solveBvPropWordFallback` equality-substitution & topological witness verification for `1..128`-bit `BvPropSolver`, and bidirectional Nelson-Oppen EUF-BV equality & congruence-inferred disequality sharing sound under `push`/`pop` and `check-sat-assuming`.

---

## Phase 19 (`v1.9.0`) Paired `ReleaseSafe` Measurements

Command:
```bash
CUDA_VISIBLE_DEVICES="" zig build -Doptimize=ReleaseSafe
CUDA_VISIBLE_DEVICES="" ./zig-out/bin/lemma-bench --v19
```

### 1. Paired Incremental Warm-Basis `RationalSimplex` vs Non-Incremental Rebuild Baseline

| Workload | Mode | Iters | Latency (`µs/op`) | Paired Speedup | Notes |
| --- | --- | ---: | ---: | ---: | --- |
| `RationalSimplex 16v 32-probe` (Axiom/Forge/Elen tiling schedule) | Baseline (`solve()` rebuild) | 25 | `41,158.065` | `1.00×` | Rebuilds 16-var, 30-constraint exact `BigRat` tableau 32 times |
| `RationalSimplex 16v 32-probe` (Axiom/Forge/Elen tiling schedule) | **v1.9.0 (`push`/`checkIncremental`/`pop`)** | 25 | **`9,035.315`** | **`4.56×`** | Persistent warm Dual Simplex basis + zero-alloc `pop()` |
| `SMT-LIB2 QF_LRA 20-probe` (`push`/`pop` schedule) | Baseline (`enable_inc_lra = false`) | 15 | `14,175.206` | `1.00×` | Full SMT-LIB2 parse + SAT + fresh `RationalSimplex` per `check-sat` |
| `SMT-LIB2 QF_LRA 20-probe` (`push`/`pop` schedule) | **v1.9.0 (`enable_inc_lra = true`)** | 15 | **`8,540.375`** | **`1.66×`** | Persistent level-0 factored basis + minimal Farkas conflict lemmas |
| `RationalSimplex Minimal Farkas IIS (25 -> 3)` | **v1.9.0 (`extractMinimalFarkasConflict`)** | 200 | **`961.087`** | — | Inclusion-minimal 3-constraint IIS verified by `verifyFarkasCertificate` |

### 2. Paired Word-Level `QF_BV` / `QF_UFBV` Structural Pre-Simplifier vs Raw Bit-Blasting Baseline

| Workload | Mode | Iters | Latency (`µs/op`) | Paired Speedup | Notes |
| --- | --- | ---: | ---: | ---: | --- |
| `QF_BV 64-bit TMA Index VC` (shift/div/mask/add) | Baseline (`enable_bv_simplify = false`) | 50 | `371.364` | `1.00×` | Raw 64-bit AIG bit-blasting + CDCL |
| `QF_BV 64-bit TMA Index VC` (shift/div/mask/add) | **v1.9.0 (`enable_bv_simplify = true`)** | 1,000 | **`216.160`** | **`1.72×`** | Folded to `const(1, 0)` before AIG bit-blasting (~200 µs runner init) |
| `QF_UFBV 64-bit TMA/egraph` (shift/add + `push`/`pop` + `assuming`) | Baseline (`enable_bv_simplify = false`) | 50 | `7,596.113` | `1.00×` | Bit-blasts `addr = base + (idx << 3)` equality |
| `QF_UFBV 64-bit TMA/egraph` (shift/add + `push`/`pop` + `assuming`) | **v1.9.0 (`enable_bv_simplify = true`)** | 500 | **`7,253.279`** | **`1.05×`** | Honest note: dominated by SAT bit-blasting of `addr == base + (idx<<3)` |
| `QF_BV 64-bit Strided-Mul Cancel` (`3a+5b-(3a+4b) != b`) | Baseline (`enable_bv_simplify = false`) | 5 | `596,897.501` | `1.00×` | Bit-blasts 64-bit multipliers into CDCL |
| `QF_BV 64-bit Strided-Mul Cancel` (`3a+5b-(3a+4b) != b`) | **v1.9.0 (`enable_bv_simplify = true`)** | 1,000 | **`156.837`** | **`3,805.84×`** | Wrapping `mod 2^64` linear cancellation eliminates all 64-bit multipliers |
| `QF_UFBV 64-bit Strided-Mul Guard` (`tile_ptr(3r+5c-4c) != tile_ptr(c+3r)`) | Baseline (`enable_bv_simplify = false`) | 5 | `868,620.521` | `1.00×` | Bit-blasts 64-bit multipliers + lazy EUF-BV split |
| `QF_UFBV 64-bit Strided-Mul Guard` (`tile_ptr(3r+5c-4c) != tile_ptr(c+3r)`) | **v1.9.0 (`enable_bv_simplify = true`)** | 200 | **`318.208`** | **`2,729.72×`** | Word-level canonicalization collapses arguments to identical EUF term |

### 3. Milestone 1 Closure Latency (`ReleaseSafe`)

| Workload | Iters | Latency (`µs/op`) | Notes |
| --- | ---: | ---: | --- |
| `QF_FP to_fp_sat .bv + Exact 1.0e-400 BigRat` | 500 | `214.408` | FP4/FP8/F16 `to_fp_sat .bv` saturation + exact `1.0e-400` `BigRat` solve |

---

## Soundness, Oracles & Verification Gates (`v1.9.0`)

- **Independent Python `Fraction` Oracle (`to_fp_sat .bv`)**: **`1,180/1,180`** concrete + **`280/280`** symbolic (Debug) and **`925/925`** concrete + **`70/70`** symbolic (static ReleaseSafe CLI) bit-exact matches (`0` mismatches) across all 7 FP formats × 5 IEEE-754 rounding modes × signed/unsigned (`0`, `±1`, `±max_finite`, `±max_finite+1`, `min_i128`, `max_u128`, subnormals, midpoint ties).
- **Word-Level `BvSimplifier` Oracles**: **4-bit EXHAUSTIVE** (`16 × 16` binary ops + `16 × 16 × 16 = 4,096` triples across slicing, shifts, masks, 2-adic GCD, odd-inverse, and linear cancellation; `0` mismatches) + **64-bit randomized differential oracle** (`16,608` evaluations + `BvDomain.contains` invariant checks; `0` mismatches).
- **Randomized Guaranteed-SAT Fuzz (ReleaseSafe CLI)**: `100/100` incremental/scientific `QF_LRA` SAT + `150/150` 64-bit & 128-bit `QF_BV`/`QF_UFBV` (`0` false `unsat`).
- **Primitive Boundary Corpus**: **`937/937`** PASS (`891 ENCLOSED`, `46 EMPTY_DOMAIN_REJECTED`, `default_gate_exit = 0`, `/nav_env/Temp/lemma_primitive_boundary_1ddf/run.py`).
- **Build & OOM Gates**: `zig fmt --check .`, `git diff --check`, static ReleaseSafe CLI (`NO_INTERP_NO_DYNAMIC`), fresh-cache **Debug** (`150/150` PASS, `0` leaks) & **ReleaseSafe** (`150/150` PASS, `0` leaks) `zig build test`, including exhaustive `std.testing.checkAllAllocationFailures` OOM sweeps on every new v1.9.0 API.

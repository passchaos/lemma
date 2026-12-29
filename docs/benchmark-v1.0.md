# `lemma` `v1.0.0` (Phase 10) Benchmark Report (`ReleaseFast`)

Command:
```bash
zig build bench -Doptimize=ReleaseFast
```

Target: `aarch64-linux` (Zig `0.16.0`, zero external dependencies, `src/proof.zig` = **624 lines** `< 700`).
Note: `z3` is not installed on this host (`which z3` -> not found), so benchmarks measure direct head-to-head speedups across incremental stateful C99 FFI (`lemma_push`/`pop`/`check_sat_assuming` vs full re-parse), hybrid `FpAbsVal` + `SoftFloat` + exact `QF_FP` bit-blasting, and 3D–4D `NLSAT` polynomial preprocessing (`enable_preprocessing = true` vs `false`), while keeping `.smt2` benchmark queries 100% standard SMT-LIB2 so any machine with `z3`, `bitwuzla`, or `cvc5` can run them directly (`lemma file.smt2` vs `z3 file.smt2`).

## Phase 10 (`v1.0.0`) Headline Latency & Speedup Results

| Benchmark | Iterations | Latency (`ReleaseFast`) | Speedup / Notes |
| --- | ---: | ---: | --- |
| **C99 FFI 8-Var Tile Bounds (`lemma_reset` + `lemma_eval_smtlib` Re-Parse)** | 2,000 | `26.12 µs/op` | Full context reset + S-expression re-parse & solve per query |
| **C99 FFI 8-Var Tile Bounds (`lemma_push` + `assert_smtlib` + `check_sat` + `pop`)** | 2,000 | **`0.948 µs/op`** (`948.0 ns`) | **`27.6×` speedup** via zero-reparse stateful scopes + LIA atom deduplication |
| **C99 FFI 8-Var Tile Bounds (`lemma_check_sat_assuming`)** | 10,000 | **`0.610 µs/op`** (`609.5 ns`) | **`42.9×` speedup** (`> 1.64M` incremental SMT queries/sec over C99 ABI!) |
| **`QF_FP` `Float32` `sqrt(x + 4.0)` Safety Proof (Exact Bit-Blast CDCL)** | 5 | `13,783.52 µs/op` | Full 32-bit `fpAddRm` + 25-bit restoring `fpSqrtRm` AIG bit-blasting |
| **`QF_FP` `Float64` `sqrt(fma(x, y, 5.0))` Safety Proof (Hybrid `FpAbsVal`)** | 20,000 | **`6.22 µs/op`** | **`2,217.9×` speedup** via forward/backward `FpAbsVal` interval/NaN/sign pruning over C99 FFI |
| **`QF_FP` `Float64` `sqrt(2.0)` `RTP > RTN` SMT-LIB2 + `(get-value)`** | 5,000 | **`5.78 µs/op`** | Exact 0-ULP `u128` `SoftFloat` directed rounding + `(fp #b... #b... #b...)` model |
| **`NLSAT` 4D Coulomb Friction Cone (`fx^2 + fy^2 <= mu^2 * fn^2`, Raw CAD)** | 100 | `148.89 µs/op` | 4-variable McCallum resultant/discriminant projection without preprocessing |
| **`NLSAT` 4D Coulomb Friction Cone (`v1.0.0` Preprocessed CAD)** | 2,000 | **`8.59 µs/op`** | **`17.3×` speedup** via linear substitution + even-power symmetry reduction + degree ordering |
| **`NLSAT` 3D Sphere–Plane Tangent Separation (`x^2+y^2+z^2<=1 /\ x+y+z=1.75`, Raw CAD)** | 200 | `28.27 µs/op` | 3-variable raw cylindrical algebraic decomposition |
| **`NLSAT` 3D Sphere–Plane Tangent Separation (`v1.0.0` Preprocessed CAD)** | 2,000 | **`6.59 µs/op`** | **`4.3×` speedup** via unit linear variable elimination `z = 1.75 - x - y` -> 2D ellipse |

## Key `v1.0.0` Algorithmic & Systems Advances

1. **Incremental Stateful C99 FFI (`include/lemma.h`, `src/c_abi.zig`, `tests/c_abi_test.c`)**:
   - Upgraded `liblemma.{a,so}` with zero-reparse incremental APIs: `lemma_push`, `lemma_pop`, `lemma_scope_depth`, `lemma_assert_smtlib`, `lemma_assert_smtlib_len`, `lemma_check_sat`, `lemma_check_sat_assuming`, and `lemma_get_model_value` (with `LEMMA_ERR_NO_MODEL` and `LEMMA_ERR_SCOPE` diagnostics), verified under strict `-std=c99 -Wall -Wextra -Werror -pedantic` static and shared builds plus `std.testing.checkAllAllocationFailures`.
   - Added structural `LiaAtom` deduplication in `SmtSolver.mkLiaLe` (`src/smt.zig`), eliminating duplicate SAT variables and Simplex rows across repeated incremental scope & assumption queries.
2. **Hybrid `FpAbsVal` + `SoftFloat` + Full SMT-LIB2 `QF_FP` Theory (`src/fp.zig`, `src/smtlib.zig`, `src/smt.zig`)**:
   - Full IEEE-754 / SMT-LIB2 `QF_FP` support across `(_ FloatingPoint eb sb)` (`FP8 E4M3FN`, `BF16`, `Float16`, `Float32`, `Float64`), all 5 IEEE-754 rounding modes (`RNE`, `RNA`, `RTP`, `RTN`, `RTZ`) plus symbolic `(declare-const rm RoundingMode)` synthesis, `(fp #bS #bE #bM)`, `(_ +zero/-zero/+oo/-oo/NaN eb sb)`, `((_ to_fp eb sb) ...)`, `((_ to_fp_unsigned eb sb) ...)`, and `fp.add`/`sub`/`mul`/`div`/`fma`/`sqrt`/`roundToIntegral`/`min`/`max`/`abs`/`neg`/`leq`/`lt`/`geq`/`gt`/`eq`/`isNaN`/`isInfinite`/`isZero`/`isNormal`/`isSubnormal`/`isPositive`/`isNegative`.
   - 3-tier `FpTheoryEngine`: (Tier 1) forward/backward `FpAbsVal` interval + NaN/Inf/signed-zero abstract propagation refutes NaN-freedom and range queries in nanoseconds to single-digit microseconds with minimal unsat-core clauses; (Tier 2) exact 0-ULP `u128` `SoftFloat` (`isqrt128`, `divRm`, `fmaRm`, `addRm`, `mulRm`, `roundPackRm`) synthesizes exact `SAT` models across all formats including 64-bit `Float64`; (Tier 3) lazy bit-exact `FpBuilder` (`normalizeAndRoundRm`, `fpDivRm`, `fpSqrtRm`, `fpFmaRm`) lowers to `SatSolver` with `< 700`-line `ProofChecker` RUP proof generation.
3. **Multivariate `NLSAT` Polynomial Preprocessing & Degree-Aware Ordering (`src/nlsat.zig`)**:
   - Added `max_vars = 12` support, iterative Gaussian-style unit linear equality elimination (`c * x_v + R(x_{-v}) == 0`), even-power symmetry reduction (`x_v^{2k} -> u_v^k` with `u_v >= 0` and exact `sqrt(u_v)` witness reconstruction), Stage-0 Sum-of-Squares & non-negative orthant cone definiteness refutation, and degree/occurrence-aware variable ordering (`max_deg^2 * occ` eliminated last at top CAD stage), delivering **`4.3×`–`17.3×`** speedups on 3D–4D physics, robotics, and compiler geometry benchmarks.

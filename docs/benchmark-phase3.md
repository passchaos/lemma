# `lemma` Phase 3 Benchmarks (`ReleaseFast`)

Measured with Zig `0.16.0` (`zig build bench -Doptimize=ReleaseFast`) on `aarch64-linux` (zero external dependencies, pure Zig stdlib + `std.Thread`).
(`z3` is not installed on this host, so benchmarks report `lemma`'s own reproducible `ReleaseFast` latencies and multi-core speedup.)

## Phase 3 — `QF_FP` + Alive2 0-ULP Prover + Quantifier E-Matching + Parallel Portfolio

| Benchmark | Iterations | Latency (µs/op) | Notes |
| --- | ---: | ---: | --- |
| Alive2 `BF16` `x + (-0.0) === x` (**PROVED**) | 200 | **311.8 µs** | Universal 0-ULP proof across all $2^{16}$ `BF16` bit patterns (`canonical_nan`) |
| Alive2 `BF16` `x + (+0.0) === x` (**CEX `x = -0.0`**) | 200 | **323.0 µs** | Disproved with exact bit-level counterexample `x = 0x8000` (`lhs = +0.0`, `rhs = -0.0`) |
| Alive2 `F16` `x + (-0.0) === x` (**PROVED**) | 100 | **367.1 µs** | Universal 0-ULP IEEE-754 `F16` proof across all $2^{16}$ bit patterns |
| Alive2 `FP8 E4M3FN` `fma(a, b, -0.0) === a * b` (**PROVED**) | 50 | **1,131.1 µs** | Bitwise-exact 0-ULP FMA vs MUL proof across all $2^{16}$ `FP8 E4M3FN` pairs |
| Alive2 `BF16` `x * 1.0 === x` (**PROVED**) | 50 | **4,775.1 µs** | Universal 0-ULP proof across all $2^{16}$ `BF16` inputs (incl. `-0.0`, subnormals, `Inf`, `NaN`) |
| Alive2 `F32` Axiom G32 `min(-0.0, +0.0)` bug ($2^{64}$ pairs) | 500 | **1,235.7 µs** | Exact counterexample `x = 0x8000_0000`, `y = 0x0000_0000` across $2^{64}$ `F32` pairs |
| Alive2 `F64` Axiom G32 `min(-0.0, +0.0)` bug ($2^{128}$ pairs) | 200 | **4,765.3 µs** | Exact counterexample `x = 0x8000_0000_0000_0000`, `y = 0` across $2^{128}$ `F64` pairs |
| Alive2 `F16` Axiom G42 canonical NaN (`0x7E00`) | 2,000 | **196.6 µs** | Proves `0x7E00` canonical qNaN; disproves non-canonical `0x7FFF` |
| Quantifier E-Matching: McCarthy Array RoW (SMT-LIB2) | 1,000 | **13.9 µs** | Full SMT-LIB2 `forall` + `:pattern` triggers + E-matching + EUF + CDCL UNSAT |
| Quantifier E-Matching: Assoc + Comm lemma (SMT-LIB2) | 500 | **10.1 µs** | Full SMT-LIB2 `forall` automatic trigger extraction + E-matching UNSAT |

## Multi-Threaded Parallel Portfolio & Cube-and-Conquer Speedup (`PHP(8,7)` UNSAT — 56 vars, 204 clauses)

| Configuration | Iterations | Latency (ms/op) | Speedup vs 1T |
| --- | ---: | ---: | ---: |
| `PortfolioSolver` — 1 thread baseline | 10 | **44.57 ms** | `1.00x` |
| `PortfolioSolver` — 4 threads + `SharedClauseBus` (`LBD <= 2`) | 10 | **30.72 ms** | **`1.45x`** |
| `CubeAndConquerSolver` — 4 threads, 16 cubes (`split_depth=4`) | 10 | **22.93 ms** | **`1.94x`** |

## Regression Check (Phase 1 & Phase 2 Benchmarks in Same `ReleaseFast` Run)

- **Phase 1**: `verifyMbarrierProtocol` `1.10 µs`, `Analyzer` hot query `3.40 µs`, `LiaSolver + ProofChecker` `5.90 µs`, `verifyTmaAndVectorAlignment` `28.5 µs`, `IlpSolver` E-Graph DAG `29.5 µs` / SPMD sharding `942 µs`.
- **Phase 2**: `QF_BV` BF16 `0.61 µs`, `EufSolver` 16-node LCA `3.72 µs`, `SatSolver` PHP(5,4) `13.8 µs` (`32.4 µs` with RUP `ProofChecker`), SMT-LIB2 `QF_LIA` `27.8 µs`, `QF_UFLIA` Nelson-Oppen 3-pigeonhole `343.1 µs`, 32-bit Hacker's Delight `3.79 ms`.
- **Test & OOM Coverage**: `37/37` tests pass in both `Debug` and `ReleaseSafe`, including native IEEE-754 `f16` 0-ULP differential tests (`add`, `mul`, `fma`, `eq`, `lt`), multi-threaded 4-thread SAT/UNSAT verification, and exhaustive `std.testing.checkAllAllocationFailures` across every Phase 1, 2, and 3 module.

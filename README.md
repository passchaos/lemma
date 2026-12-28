# `lemma`

A standalone, zero-dependency Zig 0.16.0 symbolic constraint & proof-producing CDCL(T) SMT solver library.

`lemma` is built for deterministic, microsecond-scale compiler verification, exact combinatorial optimization, and proof-producing SMT solving (serving `axiom`, `axial`, `forge`, `elen`, and `hetu`).

## Architecture & Modules

### Phase 1 — Symbolic Analysis, Presburger LIA, 0-1 ILP & Compiler Verification
| Module | File | Responsibility |
| --- | --- | --- |
| **Symbolic Expression Arena** | `src/expr.zig` | Flat hashconsed arena (`ExprId: u32`, `VarId: u32`, `ExprArena`) with canonical sorted affine sums, `add`/`sub`/`mul`/`floordiv`/`mod`/`min`/`max`/`select`, comparisons, boolean connectives, and deterministic `simplify()`. |
| **Interval + Modular Analyzer** | `src/analyzer.zig` | Halide/TVM-grade signed 128-bit `Interval { lo, hi }` + `Modular { rem, mod }` (`mod == 0` = exact constant), CRT `meet`, scoped `pushScope`/`popScope`, symbolic bound cancellation (`d * floordiv(E, d) <= E`), and infallible **zero-allocation hot queries** (`canProve`, `canProveZero`, `canProveBounds`, `canProveAligned`). |
| **Presburger / LIA Solver** | `src/lia.zig` | Exact rational (`i128`/`i256`) Dutertre–de Moura Simplex + GCD/Gomory fractional cuts + Branch-and-Bound + Fourier–Motzkin elimination returning exact integer `Model` on `sat` and verifiable `ProofCertificate` on `unsat`. |
| **Exact 0-1 ILP Solver** | `src/ilp.zig` | Branch-and-Bound with fixpoint 0-1 propagation and exact `i128` dual-certified LP relaxation bounds + reduced-cost fixing, including `solveEgraphDagExtraction` and `solveSpmdSharding`. |
| **Trusted Proof Checker** | `src/proof.zig` | Self-contained `< 500`-line stdlib-only trusted kernel (`ProofChecker.verify`) independently verifying Farkas, Chvátal–Gomory, Branch-and-Bound Presburger, interval/modular, EUF congruence, and DRAT/RUP SAT certificates. |
| **Compiler Verification Helpers** | `src/compiler.zig` | `verifyTmaAndVectorAlignment`, `verifyMbarrierProtocol` (catching Blackwell G73 `.noinc` deadlocks), and proof-carrying `verifyViewInjectivity`. |

### Phase 2 — Modern High-Performance CDCL(T) SMT Core
| Module | File | Responsibility |
| --- | --- | --- |
| **CDCL SAT Core** | `src/sat.zig` | Flat SoA 2-Watched-Literal SAT engine with blocking literals, inline binary-clause fast path, EVSIDS binary max-heap + phase saving, 1-UIP conflict analysis + recursive clause minimization, tiered LBD clause DB (core/tier2/local), Glucose EMA + Luby restarts, incremental `push`/`pop` & assumptions, DRAT/RUP proof logging, and native CDCL(T) theory callbacks. |
| **EUF Theory Solver** | `src/euf.zig` | Incremental backtrackable union-by-size Congruence Closure with **Nieuwenhuis–Oliveras O(log N) LCA proof forest** for minimal conflict explanations, eager theory propagation, and `ProofChecker.verify` congruence certificate export. |
| **Bit-Vector (`QF_BV`) Engine** | `src/bv.zig` | Fixed-width bit-vectors (`1..64` bits: `u8`/`u16`/`u32`/`u64`, FP16/BF16/FP8/NVFP4 bit-packing) supporting `add`/`sub`/`mul`/`udiv`/`urem`/`and`/`or`/`xor`/`shl`/`lshr`/`ashr`/`concat`/`extract`/`ult`/`slt`/`eq` with algebraic simplification, power-of-2 strength reduction, structurally hashconsed **AIG**, and lazy Tseitin bit-blasting into `SatSolver`. |
| **CDCL(T) + Nelson–Oppen Engine** | `src/smt.zig` | Unified SMT solver combining `SatSolver`, `EufSolver`, incremental backtracking `LiaSolver` (with Farkas-derived minimal conflict clauses), `BvBuilder`, and Nelson–Oppen model-based equality sharing + splitting-on-demand (`QF_UF`, `QF_LIA`, `QF_BV`, `QF_UFLIA`). |
| **SMT-LIB2 Parser & Runner** | `src/smtlib.zig` | Zero-dependency SMT-LIB2 parser and command runner supporting `set-logic`, `declare-sort`, `declare-const`, `declare-fun`, `assert`, `let`, `push`/`pop`, `check-sat`, and `get-model`. |

## Building, Testing & Benchmarking

Requires Zig `0.16.0` (zero external dependencies):

```bash
# Format check
zig fmt --check src/ bench/ build.zig build.zig.zon

# Full unit, integration, differential fuzzing, and exhaustive OOM tests
zig build test --summary all
zig build test -Doptimize=ReleaseSafe --summary all

# Phase 1 + Phase 2 microbenchmarks
zig build bench -Doptimize=ReleaseFast
```

See [`docs/benchmark-phase2.md`](docs/benchmark-phase2.md) for measured `ReleaseFast` latencies and throughput.

## Roadmap (Phase 3)
- `QF_FP` IEEE-754 / BF16 / FP8 / NVFP4 rounding & FMA verification over `bv.zig` + `sat.zig`.
- E-matching & MBQI quantifier instantiation and optional `../egraph` bidirectional congruence bridge.
- Parallel portfolio / cube-and-conquer SAT & unified end-to-end SMT-level proof certificates checked by `src/proof.zig`.

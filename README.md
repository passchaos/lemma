# `lemma`

A standalone, zero-dependency Zig 0.16.0 symbolic constraint & proof-producing SMT solver library.

`lemma` is built for deterministic, microsecond-scale compiler verification and exact combinatorial optimization (serving `axiom`, `axial`, `forge`, `elen`, and `hetu`), with a clean layered architecture designed to evolve into a full proof-producing CDCL(T) SMT engine surpassing Z3.

## Phase 1 Architecture & Capabilities

| Module | File | Responsibility |
| --- | --- | --- |
| **Symbolic Expression Arena** | `src/expr.zig` | Flat hashconsed arena (`ExprId: u32`, `VarId: u32`, `ExprArena`) supporting `i64`/`i128` constants, variables, canonical sorted affine sums, `add`/`sub`/`mul`/`floordiv`/`mod`/`min`/`max`/`select`, comparisons, boolean connectives, and deterministic `simplify()`. |
| **Interval + Modular Analyzer** | `src/analyzer.zig` | Halide/TVM-grade signed 128-bit `Interval { lo, hi }` + `Modular { rem, mod }` (`mod == 0` = exact constant) with CRT `meet`, interval-modular tightening, scoped `pushScope`/`popScope`, symbolic bound cancellation (`d * floordiv(E, d) <= E`), and infallible **zero-allocation hot queries** (`canProve`, `canProveZero`, `canProveBounds`, `canProveAligned`). |
| **Presburger / LIA Solver** | `src/lia.zig` | Exact rational (`i128`/`i256`) Dutertre–de Moura Simplex + GCD/Chvátal–Gomory fractional cuts + Branch-and-Bound + Fourier–Motzkin elimination over `sum(a_i * x_i) <= c` and `d \| (sum(a_i * x_i) + c)`. Returns exact integer `Model` on `sat` and a verifiable `ProofCertificate` on `unsat`. |
| **Exact 0-1 ILP Solver** | `src/ilp.zig` | Branch-and-Bound with fixpoint 0-1 constraint propagation and exact `i128` dual-certified LP relaxation bounds & reduced-cost fixing. Includes domain helpers for **multi-root exact E-Graph DAG extraction** (`solveEgraphDagExtraction`) and **memory-budgeted SPMD sharding** (`solveSpmdSharding`). |
| **Trusted Proof Checker** | `src/proof.zig` | Self-contained `< 400`-line stdlib-only trusted kernel (`ProofChecker.verify`) independently verifying every UNSAT Farkas, Chvátal–Gomory cutting-plane, Branch-and-Bound Presburger tree, interval/modular contradiction, and EUF congruence certificate. |
| **Compiler Verification Helpers** | `src/compiler.zig` | `verifyTmaAndVectorAlignment` (16B/128B alignment + symbolic M/K tail elimination), `verifyMbarrierProtocol` (Blackwell warp-specialized `mbarrier` phase/parity/tx checker catching G73 `.noinc` deadlocks), and `verifyViewInjectivity` (proof-carrying exact affine strided tensor view aliasing verifier). |

## Proof-Producing SMT Design

Every `UNSAT` result from `LiaSolver` and every `.injective` verdict from `verifyViewInjectivity` is backed by an explicit `ProofCertificate` checked by `src/proof.zig` (`< 400` lines, zero imports beyond `std`). Soundness therefore depends solely on the tiny checker kernel—not on Simplex pivoting, Gomory cut generation, or heuristic search.

## Building, Testing & Benchmarking

Requires Zig `0.16.0` (zero external dependencies):

```bash
# Format check
zig fmt --check src/ bench/ build.zig build.zig.zon

# Full unit, integration, soundness, and exhaustive OOM tests
zig build test --summary all
zig build test -Doptimize=ReleaseSafe --summary all

# Microbenchmarks
zig build bench -Doptimize=ReleaseFast
```

## Roadmap (Phases 2–3)

- **Phase 2 — CDCL(T) + EUF + Incremental LRA/LIA**:
  - Conflict-Driven Clause Learning (2-watched-literals, 1-UIP learning, LBD restarts, phase saving) with DRAT/RUP proof logging.
  - Congruence Closure / EUF theory solver with optional `../egraph` integration and proof emission directly targeting `ProofChecker.verifyCongruence`.
  - Incremental push/pop Simplex theory solver (`QF_LRA` / `QF_LIA`) with theory propagation and minimal Farkas conflict explanations.
- **Phase 3 — Bitvectors, Floating-Point & Quantifiers**:
  - `QF_BV` word-level algebraic rewriting + bit-blasting with AIG/CNF simplification.
  - `QF_FP` IEEE-754 / BF16 / FP8 rounding & fused-multiply-add verification for GPU tensor kernels.
  - E-matching & MBQI quantifier instantiation with unified proof certificates checked by the small trusted kernel.

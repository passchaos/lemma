# `lemma` Phase 8 Benchmark Report (`ReleaseFast`)

Command:
```bash
zig build bench -Doptimize=ReleaseFast
```

Target: `aarch64-linux` (Zig `0.16.0`, zero external dependencies, `src/proof.zig` = **624 lines** `< 700`).
Note: `z3` is not installed on this host (`which z3` -> not found), so benchmarks measure direct head-to-head bit-blasting / interval-splitting / 1-thread baselines vs Phase 8's 64/128-bit word-level `BvPropSolver`, multivariate McCallum-CAD `NlsatSolver`, and parallel proof-producing `PortfolioSolver` + `Alethe` S-expression proof pipeline.

## Phase 8 Headline Latency & Speedup Results

| Benchmark | Iterations | Latency (`ReleaseFast`) | Speedup / Notes |
| --- | ---: | ---: | --- |
| **`QF_BV` 64-bit `Mul + Sign/Ushr` `UNSAT` (Bit-Blast CDCL)** | 20 | `6,674.82 µs/op` | 64-bit multiplier + signed/unsigned shift contradiction |
| **`QF_BV` 64-bit `Mul + Sign/Ushr` `UNSAT` (`BvPropSolver`)** | 20,000 | **`1.319 µs/op`** | **`5,061.3×` speedup** via mutual signed/unsigned + known-bits `BvAbsVal` fixpoint |
| **`QF_BV` 128-bit `MulAddXor` Hash Inversion `SAT` (`BvPropSolver`)** | 20,000 | **`2.615 µs/op`** | Exact 6-step Newton–Raphson `modInverseOdd128` mod $2^{128}$ (`0` decisions) |
| **`QF_BV` 128-bit 2-Adic `bvmul` Invertibility `UNSAT` (`BvPropSolver`)** | 20,000 | **`0.850 µs/op` (`850.1 ns`)** | Exact Niemetz–Preiner–Biere `@ctz` 2-adic IC refutation across $2^{128}$ inputs |
| **`QF_NRA` 2D Near-Tangent `x^2 + y^2 <= 1 /\ xy >= 0.5 + 1e-7` (`IvSplit`)** | 10 | `302.47 µs/op` | Interval branch-and-bound on bounded `[-100, 100]^2` |
| **`QF_NRA` 2D Near-Tangent `x^2 + y^2 <= 1 /\ xy >= 0.5 + 1e-7` (`NLSAT`)** | 5,000 | **`27.00 µs/op`** | **`11.2×` speedup** (proves `UNSAT` over all $\mathbb{R}^2$ in 1 McCallum CAD cell!) |
| **`QF_NRA` 3D Cauchy–Schwarz Sphere `x^2 + y^2 + z^2 <= 1 /\ xy + yz + zx >= 1.001` (`IvSplit`)** | 3 | `9,550.07 µs/op` | Exhausts `65,536` 3D interval box splits |
| **`QF_NRA` 3D Cauchy–Schwarz Sphere `x^2 + y^2 + z^2 <= 1 /\ xy + yz + zx >= 1.001` (`NLSAT`)** | 200 | **`1,339.64 µs/op` (`1.34 ms`)** | **`7.1×` speedup** via exact $z \to (x, y) \to x$ resultant/discriminant CAD over $\mathbb{R}^3$ |
| **`QF_NRA` 3D Ellipsoid + Hyperboloid `x^2 + 2y^2 + 3z^2 <= 6 /\ xyz >= 0.5` (`SAT`)** | 1,000 | **`10.16 µs/op`** | Full SMT-LIB2 parse + 3D `NLSAT` CAD witness synthesis |
| **`PortfolioSolver.solveWithProof` 7-bit Mul Miter + `ProofChecker` + `Alethe` (1T -> 4T)** | 3 | **`3.91 s` -> `3.37 s`** (`2.99 s` @ 10 iters) | **`1.16×–1.30×` parallel speedup** with 100% `<700L` `ProofChecker`-verified RUP + Alethe export |
| **CLI Unified `QF_UFLIA` Solve + `Alethe` Export + `ProofChecker` Roundtrip** | 1,000 | **`51.36 µs/op`** | End-to-end `(assume ...)` + `:rule eq_congruent / la_disequality / rup` roundtrip |

## Key Phase 8 Algorithmic Advances

1. **64/128-Bit Word-Level `QF_BV` Propagation & CDCL (`src/bv_prop.zig`)**:
   - Unified 128-bit `BvAbsVal` lattice simultaneously tracking 3-valued known bits (`known_zero`, `known_one`), unsigned bounds `[umin, umax]`, and two's-complement signed bounds `[smin, smax]` with $O(1)$ fast-path compatibility checks (`minCompatibleAbove`, `maxCompatibleBelow`) and mutual sign-straddling collapse.
   - Exact Niemetz–Preiner–Biere invertibility conditions (`Invertibility`, exhaustively truth-table verified over all 4-bit pairs for `mul`, `udiv`, `urem`, `shl`, `lshr`, `ashr`, `and`, `or`) + 6-step Newton–Raphson `modInverseOdd128` mod $2^{128}$, word-level trail backjumping, conflict-driven interval/bit lemma learning, and full SMT-LIB2 `(_ BitVec w)` (`w <= 128`) support.
2. **Multivariate `NLSAT` Cylindrical Algebraic Decomposition (`src/nlsat.zig` + `src/nia.zig`)**:
   - Sparse graded-lex multivariate polynomial ring (`MultiPoly`), pseudo-remainder `pseudoRemainder`, Bezout/Sylvester resultant (`resultantInVar`), discriminant (`discriminantInVar`), and McCallum projection (`projectMcCallum`).
   - CDCL-style variable-by-variable real algebraic `SturmCad` cell isolation, conflict-core extraction, projected polynomial sign-invariant conflict clause learning with non-chronological backjumping, and Gauss–Newton irrational equality polishing.
3. **Proof-Producing Parallel `PortfolioSolver` & Standard `Alethe` Proof Export (`src/portfolio.zig`, `src/proof_io.zig`, `src/cli_runner.zig`)**:
   - Lock-free per-worker RUP logging with CaDiCaL inprocessing + level-0 1-step RUP import verification (`isLevel0ImmediateRup`) on `SharedClauseBus`, so every parallel portfolio winner exports a compact `ProofChecker`-verified `OwnedProofBundle` (`LMPRF005` / `LEMMA-PROOF-V5` / `Alethe`) with zero global lock contention.
   - Carcara/SMT-LIB-compatible `Alethe` S-expression proof exporter & verifier (`--proof-format=alethe`, `(set-option :proof-format "alethe")`, `(get-proof)`, `--check-proof=out.alethe`) emitting `(assume h_i ...)` and `(step t_j (cl ...) :rule rup | la_generic | eq_congruent | eq_transitive ...)`, while keeping `src/proof.zig` untouched at **624 lines** (`< 700`).

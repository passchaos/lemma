# `lemma` `v1.6.0` (Phase 16) Benchmark Report (`ReleaseFast`)

> **SAFETY RETRACTION & CORRECTION NOTICE (`v1.7.0`, 2026-12-30)**: Published `lemma v1.6.0` (`2dd1b6c`, `src/transcendental.zig` SHA-256 `56ba7fded15e2331c093a52ce502369bb1e3fb01ef35c548a05ad075ec2a152f`) contains non-outward interval defects in `src/transcendental.zig` (`SiLU` derivative tail `x < -40`, `silu(-746)` tail cutoff, subnormal `exp` `ldexp`, negative odd `powNat`, and partial-domain algebraic cancellation `log(x) - log(x)`). Blanket claims of `"100% sound outward"` enclosure for `v1.6.0` are **retracted**. All listed defects are fixed in `v1.7.0`; see [`docs/safety-advisory-v1.6.md`](safety-advisory-v1.6.md) for affected versions, exact mathematical root causes, counterexamples, and scope boundaries.

- **Compiler**: Zig `0.16.0` (`/nav_env/tmp/opencode/zig-aarch64-linux-0.16.0/zig`)
- **Optimization**: `-Doptimize=ReleaseFast` (`zig build bench -Doptimize=ReleaseFast`)
- **External Dependencies**: **0** (`build.zig.zon` pure Zig stdlib; `liblemma.so` statically linked)
- **Trusted Proof Checker Kernel**: `src/proof.zig` = **624 lines** (`<= 700` lines hard limit, **untouched**)
- **Host External Solvers Check**: `which z3 bitwuzla cvc5` -> not installed on this machine; all comparisons below are reproducible, apples-to-apples paired runs inside `bench/main.zig`.

## Phase 16 (`v1.6.0`) Headline Latency & Speedup Results

| Benchmark (`bench/main.zig`, Benchmarks 68–70) | Iterations | Measured Latency (`ReleaseFast`) | Paired Speedup & Notes |
| --- | ---: | ---: | --- |
| **`CHC` Batch-128 TMA Ring (`v0.6.0` Point-Cube `IC3/PDR`)** | 2 | `3,879.38 µs/op` (`3.88 ms`) | Enumerates concrete predecessor point obligations without existential projection |
| **`CHC` Batch-128 TMA Ring (`v1.6.0` `SPACER` + `QeArena.projectLiaCube` MBP + `ProofChecker`)** | 200 | **`1,218.99 µs/op` (`1.22 ms`)** | **`3.2×` speedup** on bounded ring (and scales to **unbounded** `prod, cons >= 0` where point-cube diverges!) + `624L` `ProofChecker` verification |
| **`CHC` Blackwell `tcgen05` `s=7`, `n_tmem_bufs=2` Persistent 4-Warp-Group Pipeline + `ProofChecker`** | 100 | **`43,250.26 µs/op` (`43.25 ms`)** | Synthesizes 6-variable SMEM/TMEM/mbarrier inductive invariant across all `s=2..7` stages and verifies every Horn clause via `624L` `ProofChecker` |
| **C99 `lemma_chc_solve` Non-Linear 4-Predicate `HORN` (`Prod -> Cons -> Join × Join -> Err`)** | 200 | **`1,108.03 µs/op` (`1.11 ms`)** | Komuravelli–Bjørner–Gurfinkel `SPACER` `must`/`may` sibling summary instantiation + Dual Farkas interpolation + `ProofChecker` |
| **2D `SiLU` Lipschitz `\|silu(x) - silu(y)\| <= 1.1 \|x - y\|` (`4,096`-Box Naive Interval Grid)** | 200 | `9,984.83 µs/op` (`9.98 ms`) | $64 \times 64$ sub-box interval evaluation (still over-approximates diagonal `x == y` due to interval dependency!) |
| **2D `SiLU` Lipschitz `\|silu(x) - silu(y)\| <= 1.1 \|x - y\|` (`v1.6.0` `TransSolver` MVT + `TaylorModel1D`)** | 50,000 | **`27.55 µs/op`** | **`362.4×` speedup** — exact pointwise Mean-Value Theorem factorization $(\|f'(\xi)\| - L)\,\|x - y\|$ certifies `[-6, 6]^2` on the root box (`0` splits!) |
| **C99 `lemma_check_transcendental_bound` 4-Way `softmax` Simplex `[0, 1]` (`[-8, 8]^4`)** | 10,000 | **`568.60 µs/op`** | Directed-rounding `RealInterval` + monotone ratio tightening `A / (A + B)` over 4D `exp` logits |
| **64-Guard Polyhedral Compiler Saturation Batch (`64×` Fresh Re-Solve)** | 3 | `16,915.97 µs/op` (`16.92 ms`) | 64 independent `SmtLibRunner` parses + Simplex/CDCL(T) solves |
| **64-Guard Polyhedral Compiler Saturation Batch (`64×` Sequential `lemma_check_sat_assuming`)** | 30 | `56,327.78 µs/op` (`56.33 ms`) | 64 sequential incremental assumption solves over 81-var coupled `4096*cta + 32*tid` equalities |
| **64-Guard Batch (`v1.6.0` C99 `lemma_solver_check_batch` Zero-Copy Pinned `SparseTableau`)** | 2,000 | **`512.64 µs/op` (`8.01 µs/guard`)** | **`109.9×` faster** than `64×` `check_sat_assuming` (**`33.0×` faster** than `64×` fresh) — pins `SparseTableau` + 4-model integer ring + warm 6-level tableau B&B |

## Key `v1.6.0` Architectural Advances

1. **`SPACER`-Style `CHC` / Inductive Loop-Invariant Synthesis Engine (`src/chc.zig`, `src/smtlib.zig`, `src/c_abi.zig`)**:
   - Combines `v1.5.0`'s `QeArena.projectLiaCube` Model-Based Projection (`MBP`), `v0.6.0`'s `LiaPdr` IC3/PDR, Dual Farkas invariant synthesis, and McMillan Craig interpolation (`src/interpolant.zig`) into a first-class multi-predicate & non-linear **`SPACER` `ChcSolver`**.
   - Supports full SMT-LIB2 `(set-logic HORN)` (`declare-rel`, `declare-var`, `rule`, `query`, plus standard `declare-fun` + universally quantified `assert` clauses, `check-sat`, and `get-model` emitting verified `(define-fun P (...) Bool ...)` invariants).
   - Implements Komuravelli–Bjørner–Gurfinkel `must`/`may` sibling summary instantiation (`appendSiblingBodyContext`) for non-linear multi-body Horn clauses (`P(x) /\ Q(y) => H(z)`), plus `verifyTcgen05PipelineProtocol` proving persistent 4-warp-group Blackwell `tcgen05` `s = 2..7` SMEM + `n_tmem_bufs = 2` TMEM software pipelines with **every synthesized invariant verified by the untouched `624`-line `ProofChecker`**.
2. **Directed-Rounding Taylor-Model / Chebyshev Transcendental Solver (`QF_NRA_TRANS`, `src/transcendental.zig`)**:
   - Zero-dependency IEEE-754 `f64` outward-rounded interval arithmetic (`addDown`/`addUp`, `mulDown`/`mulUp`, `divDown`/`divUp`, `sqrtDown`/`sqrtUp` via exact Knuth TwoSum + hardware `@mulAdd` FMA error-free transformations with `u128` `SoftFloat` subnormal/overflow fallback and branch-free bit-level `nextDown`/`nextUp`).
   - 100-digit verified dyadic Cody–Waite range reduction (`LN2_CW_HEAD` + bracketed tail, `PIO2_CW_HEAD` + bracketed tail), degree-6 `TaylorModel1D` with sound Lagrange remainder enclosures, `HC4` forward-backward hull consistency contraction, algebraic identity & $SO(2)$ rotation norm canonicalization, and exact pointwise Mean-Value Theorem difference/Lipschitz factorization across `exp`, `log`/`ln`, `tanh`, `sigmoid`, `silu`, `rsqrt`, `sqrt`, `sin`, `cos`, `abs`, `min`, and `max`.
   - Integrated end-to-end into `SmtLibRunner` (`(set-logic QF_NRA_TRANS)` / mixed `QF_NRA` transcendental terms) and C99 `lemma_check_transcendental_bound`.
3. **Zero-Copy Batch Incremental Compiler Guard C99 API (`src/smt.zig`, `src/smtlib.zig`, `src/c_abi.zig`, `include/lemma.h`)**:
   - Exports `lemma_chc_solve`, `lemma_check_transcendental_bound`, and `lemma_solver_check_batch` in `liblemma.{a,so}` (verified under `-std=c99 -O2 -Wall -Wextra -Werror -pedantic` static and shared builds).
   - `SmtSolver.tryBatchCheckPinnedGuards` + `SmtLibRunner.checkBatchGuards` pin the active `push`/`pop` scope on warm `SparseTableau` + `BvPropSolver` once per batch, screen `SAT` guards in nanoseconds against a 4-model integer ring cache, and resolve fractional LP vertices via bounded in-place warm-tableau Branch-and-Bound (`8.01 µs/guard` = **`109.9×` speedup** over sequential `lemma_check_sat_assuming`).

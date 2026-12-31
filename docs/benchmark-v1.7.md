# `lemma v1.7.0` (Phase 17) Benchmark, Verification & Audit Rework Report

> **Safety Advisory Notice**: `lemma v1.7.0` includes mandatory soundness fixes for outward interval rounding and partial-domain definedness that also affected published `lemma v1.6.0` (`2dd1b6c`). See [`docs/safety-advisory-v1.6.md`](safety-advisory-v1.6.md) for the formal retraction of blanket `"100% sound outward"` claims on `v1.6.0` and exact technical details.

## Environment & Actual Compiled Dependency Closure

- **Compiler**: `/nav_env/tmp/opencode/zig-aarch64-linux-0.16.0/zig` (`0.16.0`, `aarch64-linux`, 12 logical ARM64 cores)
- **External Dependencies (`build.zig.zon`)**: **None (`0`)** — pure Zig `std` only; no `libc` linkage; `z3` / `cvc5` / `bitwuzla` not installed on host (all speedups below are strictly internal `lemma` comparisons, never extrapolated to external solvers). Package `.paths` includes `build.zig`, `build.zig.zon`, `src`, `bench`, `docs`, `LICENSE`, and `README.md`.
- **Pure-Zig Interface Closure (`v1.7.0`)**:
  - Removed all C99 ABI files and build targets (`src/c_abi.zig`, `include/lemma.h`, `tests/c_abi_test.c`, `liblemma.a`, `liblemma.so`, `lemma-c99-*-test`).
  - Public module root: `src/root.zig` (`lemma` module, `pub const version = "1.7.0"`), importing 37 internal `.zig` modules (`abv_memory.zig`, `alive.zig`, `analyzer.zig`, `arrays.zig`, `bv.zig`, `bv_opt.zig`, `bv_prop.zig`, `bv_sls.zig`, `chc.zig`, `cli_runner.zig`, `compiler.zig`, `datatypes.zig`, `euf.zig`, `expr.zig`, `fp.zig`, `fp_mixed.zig`, `ilp.zig`, `inprocess.zig`, `interpolant.zig`, `lia.zig`, `mbqi.zig`, `nia.zig`, `nlsat.zig`, `omt.zig`, `poly.zig`, `portfolio.zig`, `proof.zig`, `proof_io.zig`, `qe.zig`, `quant.zig`, `sat.zig`, `simplex.zig`, `smt.zig`, `smtlib.zig`, `strings.zig`, `transcendental.zig`, `word_bv_opt.zig`).
  - CLI executable: `src/cli.zig` -> `zig-out/bin/lemma` (`lemma 1.7.0`).
  - Test & benchmark entrypoints: `src/tests.zig` (`126/126` Debug & ReleaseSafe), `bench/main.zig` (`ReleaseFast`).
- **Trusted Proof Kernel (`src/proof.zig`)**: **624 lines** (`<= 700` ceiling; `git diff src/proof.zig` empty / untouched).

---

## Phase 17 (`v1.7.0`) Raw `ReleaseFast` Measurements

Command:
```bash
TMPDIR=/nav_env/tmp zig build bench -Doptimize=ReleaseFast --cache-dir /nav_env/tmp/zig-cache-v2 --global-cache-dir /nav_env/tmp/zig-global-cache
```

### 1. Word-Level Modular `QF_BV` & Bounded-Array `ChcSolver` + `PortfolioChc` (`src/chc.zig`)

| Workload | Iters | Latency (`µs/op`) | Latency (`ns/op`) | Notes |
| --- | ---: | ---: | ---: | --- |
| `CHC 64b TMA s=5 K=17 (phase^1) Wrap+ProofCheck` | 12 | `323,067.007` (`323.07 ms`) | `323,067,007.1` | 64-bit `QF_BV` multi-chunk TMA ring (`17 % 5 != 0`) + `(bvxor phase #b1)` parity (`4T PortfolioChc`, lowered LIA/modular invariant checked by `624L` `ProofChecker`) |
| `CHC QF_ABV 4-Stage Ring Array (1T Sequential)` | 5 | `168,723.101` (`168.72 ms`) | `168,723,100.8` | `(Array (_ BitVec 2) (_ BitVec 1))` scalarized 4-slot ring parity, single-thread `.mbp_spacer` |
| `CHC QF_ABV 4-Stage Ring Array (4T PortfolioChc)` | 30 | `227,274.378` (`227.27 ms`) | `227,274,377.5` | 4-strategy `PortfolioChc` (`dual_farkas_modular`, `bmc_kind`, `mbp_spacer`, `interp_spacer`), `0.74×` vs 1T on this small instance |

**Methodological, Audit & Scope Notes (`CHC`)**:
- **Supported Fragment & Fail-Closed Gates**: `ChcSolver` lowers `(_ BitVec w)` (`1 <= w <= 64`) via `[0, 2^w)` wraparound branch-splitting on `bvadd`/`bvsub`, exact sign-filling `bvashr` (`shift >= w` -> `0` or `2^w - 1`), zero-filling `bvshl`/`bvlshr`, SMT-LIB total `bvudiv`/`bvurem` (`y == 0` -> `2^w - 1` / `x`), `u128`-safe constant-factor `bvmul`, simultaneous alpha-renamed lexical `let`, fresh restored `forall`/`exists` scopes (shadowing 0-arity predicates), sort-checked `=`/`distinct`, and finite-index bit-vector arrays up to `idx_width <= 4` (`<= 16` slots). Non-linear bit-vector ops (`bvsdiv`/`bvsrem`/`bvsmod`, symbolic `bvmul`/shifts, general multi-bit `bvand`/`bvor`/`bvxor`), wide arrays (`idx_width > 4`), and mixed global `declare-const` in CHC mode fail closed with `error.UnsupportedChcConstruct` rather than over/under-approximating.
- **Proof & Model Scope**: `624`-line `ProofChecker.verifyChecked` verifies the **lowered integer/modular LIA Horn clauses** (`proof_checked == true` is required before any `.safe` result is accepted), NOT the SMT-LIB bit-vector/array-to-LIA frontend translation itself. Accordingly, CLI `--proof` / `--emit-proof` / `(get-proof)` fail closed with `(error "ProofUnavailable")` on `(set-logic HORN)` scripts instead of emitting unrelated propositional SAT bundles. `(get-model)` lifts scalarized array predicates back to their original `(Array (_ BitVec idx) (_ BitVec elem))` SMT-LIB2 signatures via `(select x_i (_ bvK w))`.
- **Independent Oracle Validation**: Against the independent finite-domain CHC audit suites (`46,402` expression-query checks + `816` solver runs across `204` finite-state transition systems × `4` modes `default`/`bmc`/`mod`/`p4` + `26` rework-v2 edge probes + multi-thread OOM/error join sweeps), reworked `v1.7.0` achieved **`0` wrong statuses, `0` non-source-inductive SAFE invariants (`256/256` source-verified), `0` incomplete UNSAFE traces (`500/500` initial-to-bad verified, including multi-relation `P -> Q` pipelines), and `0` arithmetic overflows** (resolving the pre-release draft's `782` direct shift/let/quantifier mismatches, `4` 64-bit `bvmul` overflows, `8` wrong FSM statuses, `40` non-source-inductive models, `100` truncated witness traces, `PortfolioChc`/`PortfolioSolver`/`CubeAndConquer` post-join `spawned = 0` error handling, and `PortfolioChc.solveFromTemplate` `result_allocator` ownership).
- **Parallel Overhead Disclosure**: On the small 4-slot `QF_ABV` ring benchmark, 4-thread `PortfolioChc` measures `227.27 ms` vs `168.72 ms` 1-thread (`0.74×`) because `std.Thread.join` waits for all four strategy threads to hit cooperative `cancel_flag` checkpoints after a winner finishes. `PortfolioChc`'s primary value is **algorithmic portfolio coverage** across `dual_farkas_modular`, `bmc_kind`, `mbp_spacer`, and `interp_spacer`.

### 2. Multivariate `TaylorModelND` (`2D`–`6D`) & Certified Tri-State `OMT_TRANS` (`src/transcendental.zig`)

| Workload | Iters | Latency (`µs/op`) | Latency (`ns/op`) | Notes |
| --- | ---: | ---: | ---: | --- |
| `4D FlashAttn Softmax Diff (4096-Box Naive IA)` | 40 | `56,947.066` (`56.95 ms`) | `56,947,065.6` | `8^4 = 4,096` sub-box interval evaluation of `p0_online(x0..x3) - p0_ref(x0..x3)` on `[-6, 6]^4` (cannot certify `1e-15` due to interval dependency bloat) |
| `4D FlashAttn Softmax Exact DAG Cancel (v1.7)` | 5,000 | `14.984` | `14,983.9` | Genuine 4-variable (`x0..x3`, `var_domains.len == 4`) `p0_online - p0_ref` via `isTotalEverywhere`-guarded `exp` telescoping + positivity check (`[0, 0]` proved) |
| `5D Softmax Perturbation Enclosure (TaylorND)` | 20 | `11,714.283` (`11.71 ms`) | `11,714,283.1` | Non-canceling 5-variable (`x0..x3 in [-0.2, 0.2]`, `dx in [-1e-3, 1e-3]`) `p0(x0+dx, x1..x3) - p0(x0..x3)` enclosed in `[-1.563e-3, +1.562e-3]` via `TaylorModelND` |
| `Elen 2D Lyapunov/CBF sin+cos+tanh (TaylorND)` | 400 | `7,420.707` (`7.42 ms`) | `7,420,707.2` | `V_dot(q, dq) + 0.2 * V(q, dq) <= -1e-3` on `[-0.8, 0.8] × [0.3, 1.2]` via 2D `TaylorModelND` + Bernstein hull |
| `OMT_TRANS SiLU Global Min Bracket (v1.7)` | 2,000 | `769.142` | `769,142.2` | Tri-state `TransSolver.optimize(.minimize, ..., tol=1e-6)` (`status = .sat`, verified witness `x = -1.2779356`, bracket `[-0.27846454, -0.27846451]`) |

**Methodological, Correction & Scope Notes (`QF_NRA_TRANS` / `OMT_TRANS`)**:
- **Retraction of Draft `0.212 µs` / `160,178×` Softmax Figure**: An earlier pre-release `v1.7.0` draft called `addVar("x", ...)` four times (aliasing all four inputs to variable ID `0`, i.e. 1D) and compared `p0` range width on the grid against `p0_online - p0_ref`. That `160,178×` figure is **retracted**. Above, both rows use 4 distinct variables (`x0, x1, x2, x3`, `var_domains.items.len == 4`) and evaluate the identical `p0_online - p0_ref` quantity (`14.984 µs` via DAG telescoping + positivity verification vs `56.95 ms` uncertified `4,096`-box IA), alongside a non-canceling 5-variable (`x0..x3, dx`) `TaylorModelND` perturbation benchmark (`11.71 ms`).
- **Tri-State Optimization & Soundness Contract (`OptStatus = { sat, unsat, unknown }`)**: `TransSolver.solve`, `TransSolver.optimize`, and `(set-logic OMT_TRANS)` return `sat` only with a point-interval verified feasible witness where all active subexpressions (including unconditional `required_defined_nodes` and active branch-scoped `req_node` / `req_vars` partial terms) are totally defined (`isSubtreeTotallyDefinedOnBox`), `unsat` only when every branch is refuted with zero unresolved boxes (never certifying `.unsat` from heuristic `buildNraSubSolver` or floating-point `NlsatSolver` during `Int` fallback), and `unknown` whenever boxes remain unresolved, `Int` variables are referenced without an exact integer/linear refutation, or multi-objective optimization is requested. `verifyAndEncloseBound` requires `isSubtreeTotallyDefinedOnBox` across every feasible sub-box (`proved = false` if any feasible sub-box is partially undefined). `OMT_TRANS` `(get-model)` / `(get-value)` maps witnesses by variable symbol name, resolves `realToVar` affine definitions in `(get-value)`, and formats IEEE-754 Reals as exact binary64 dyadic rationals (`(/ <m>.0 <2^k>.0)` / `<m*2^k>.0`) or lossless decimals with zero `e` scientific notation and zero truncation loss. All `937/937` primitive boundary cases (`891` `ENCLOSED` + `46` `EMPTY_DOMAIN_REJECTED`, `0` misses) pass the independent high-precision rational oracle.
- **Dimension Cap**: `TaylorModelND` tracks up to `max_dim = 6` variables; `TaylorModelND.variable(&domains, var_idx)` for `var_idx >= 6` falls back soundly to `domains[var_idx]` (`[-inf, +inf]` if out-of-bounds).

### 3. Parallel Multi-Thread Batch Guard Engine (`checkBatchGuardsParallel`, `src/smtlib.zig` & `src/smt.zig`)

| Workload | Iters | Batch Latency (`µs/batch`) | Per-Guard Latency | Comparison |
| --- | ---: | ---: | ---: | --- |
| `256-Guard Batch (256x checkSatAssuming)` | 2 | `16,318.282` | `63.743 µs/guard` | Sequential general-purpose `CDCL(T)` assumption calls on shared warm `Solver` |
| `256-Guard Batch (v1.7 Parallel 8T)` | 500 | `315.950` | **`1.234 µs/guard`** | `51.6×` faster than `256× checkSatAssuming` on the same warm `Solver` (specialized batch path) |
| `1024-Guard Batch (v1.7 checkBatchGuards 1T)` | 60 | `9,483.377` | `9.261 µs/guard` | Current `v1.7.0` single-thread pinned `SparseTableau` sequential batch baseline |
| `1024-Guard Batch (v1.7 Parallel 8T)` | 300 | `1,687.430` | **`1.648 µs/guard`** | **`5.62×` faster than `v1.7` 1T sequential** (`< 2.0 µs/guard` target achieved on 8T ARM64) |

**Methodological & Scope Notes (`checkBatchGuardsParallel`)**:
- **Baseline Labeling**: Both `checkBatchGuards` (`1T`, `9.261 µs/guard`) and `checkBatchGuardsParallel` (`8T`, `1.648 µs/guard`) run on the current `v1.7.0` module (`v1.6.0` did **not** have a persistent worker pool). Only `checkBatchGuardsParallel` (`num_threads > 1`) uses the persistent per-`Solver` `ParallelGuardPool` (which amortizes OS thread creation across repeated batch calls on the same `Solver` and cleanly resizes across varying `num_threads`).
- Both `v1.7` `1T` and `v1.7` `8T` share the pinned warm `SparseTableau`, 2-pass exact rational `FBBT` row-bound sweep, and `FastGuardLexer`; `8T` additionally partitions guards across workers using `std.heap.smp_allocator` and lazy per-worker `SparseTableau` cloning (`5.62×` parallel scaling on 8 ARM64 threads). Comparisons against `checkSatAssuming` (`51.6×`) combine warm-tableau amortization + specialized conjunctive-LIA parsing and are **not** cold 1-shot solver speedups.
- Non-LIA or disjunctive `(or ...)` guards fall back deterministically to sequential `checkBatchGuards` / `CDCL(T)` after parallel worker completion, preserving exact `SolveResult` parity across thread counts.

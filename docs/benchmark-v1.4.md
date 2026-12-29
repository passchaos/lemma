# `lemma` `v1.4.0` (Phase 14) Benchmark Report (`ReleaseFast`)

- **Compiler**: Zig `0.16.0` (`/nav_env/tmp/opencode/zig-aarch64-linux-0.16.0/zig`)
- **Optimization**: `-Doptimize=ReleaseFast` (`zig build bench -Doptimize=ReleaseFast`)
- **External Dependencies**: **0** (`build.zig.zon` pure Zig stdlib; `liblemma.so` statically linked)
- **Trusted Proof Checker Kernel**: `src/proof.zig` = **624 lines** (`<= 700` lines hard limit, **untouched**)
- **Host External Solvers Check**: `which z3 bitwuzla cvc5` -> not installed on this machine; all comparisons below are reproducible, apples-to-apples paired runs inside `bench/main.zig`.

## Phase 14 (`v1.4.0`) Headline Latency & Speedup Results

| Benchmark (`bench/main.zig`, Benchmarks 60–62) | Iterations | Measured Latency (`ReleaseFast`) | Paired Speedup & Notes |
| --- | ---: | ---: | --- |
| **64-Bit TMA `4096B / 1024B / 384B / 128B` Mask + `bvudiv` VC (AIG Bit-Blasting)** | 6 | `69,519.28 µs/op` (`69.52 ms`) | Full 64-bit restoring divider + multiplier AIG bit-blasting baseline |
| **64-Bit TMA `4096B / 1024B / 384B / 128B` Mask + `bvudiv` VC (`v1.4.0` `word_bv_opt` + `BvProp`)** | 3,000 | **`198.78 µs/op`** | **`349.7×` speedup** — zero bit-blasting; $\mathbb{Z}/2^{64}\mathbb{Z}$ linearizer + complementary mask fusion + Euclidean `udiv` |
| **128-Bit TMA `384B` Non-Power-of-2 Euclidean `bvudiv` VC (`v1.3` `BvPropSolver`)** | 60 | `2,239.22 µs/op` (`2.24 ms`) | Interval branching without dynamic Euclidean / modular congruence equivalence |
| **128-Bit TMA `384B` Non-Power-of-2 Euclidean `bvudiv` VC (`v1.4.0` `word_bv_opt`)** | 10,000 | **`8.908 µs/op`** | **`251.4×` speedup** — non-wrapping `(tile * 384 + rem) /u 384 == tile` proved at level 0 (`0` branches!) |
| **120-Var / 260-Constraint Schedule Query (Fresh Re-Parse & Re-Solve)** | 24 | `3,113.42 µs/op` (`3.11 ms`) | Rebuilds parser + SAT + Simplex tableau on every candidate compiler rewrite |
| **120-Var / 260-Constraint Schedule `push`/`pop` (Cold Simplex Rebuild)** | 80 | `246.47 µs/op` | Incremental SAT scope, rebuilding `LiaSolver` Simplex per query |
| **120-Var / 260-Constraint C99 `lemma_solver_push` / `check_assuming` / `unsat_core` / `pop` (`v1.4.0`)** | 3,000 | **`4.568 µs/op`** | **`681.6×` faster** than fresh re-solve (**`54.0×` faster** than cold Simplex) — level-0-pinned warm `SparseTableau` (`O(\Delta)` bound undo) |
| **450-Node 128-Bit `BvPropSolver` `push`/`pop` (`v1.3` Full-DAG Reset)** | 1,000 | `116.62 µs/op` | Resets & re-propagates all `450` root domains on every `pop()` |
| **450-Node 128-Bit `BvPropSolver` `push`/`pop` (`v1.4.0` `O(\Delta)` Worklist)** | 20,000 | **`0.610 µs/op` (`609.5 ns`)** | **`191.3×` speedup** — `users`-indexed event-driven delta worklist + scoped `domains`/`residues` undo trail |
| **40-Var Schedule Core + `Alethe` + `ProofChecker` (`v1.3` Full Script Replay)** | 80 | `312.88 µs/op` | Re-parses & re-solves script to emit Alethe proof |
| **40-Var Incremental `checkSatAssuming` + `LMPRF005` + `Alethe` + `ProofChecker` (`v1.4.0`)** | 600 | **`151.39 µs/op`** | **`2.1×` faster** while emitting & verifying **both** `LMPRF005` and `Alethe` directly with zero script replay |
| **128-Bit Word-Level `QF_BV` `384B` `bvudiv` `checkSatAssuming` -> `Alethe` + `ProofChecker` (`v1.4.0`)** | 500 | **`94.82 µs/op`** | Tier-1 non-wrapping Presburger `QF_LIA` lowering verified by untouched **624-line** `ProofChecker` |

## Key `v1.4.0` Architectural Advances

1. **Word-Level Modular Linearizer ($\mathbb{Z}/2^w\mathbb{Z}$), Bit-Mask Fusion & `ModResidue` Congruence Engine (`src/word_bv_opt.zig`, `src/bv_prop.zig`)**:
   - Stack-allocated zero-heap `AffinePoly16` flattens `add`/`sub`/`neg`/`not`/`shl`/`mul(const)` modulo $2^w$, fuses Hacker's Delight complementary masks `(x & m) + (x & ~m) -> x`, `(x & y) + (x | y) -> x + y`, and `(x ^ y) + 2*(x & y) -> x + y`, and solves unary odd-multiplier equations via 7-step quadratic Hensel lifting (`oddInverse128`).
   - Valuation-ordered 2-adic Gauss–Jordan elimination (`propagate2AdicLinearEqualities`) + Chinese Remainder Theorem `ModResidue` (`x === rem (mod stride)`) + structural & dynamic Euclidean `(q * S + r) /u S` and `%u S` equivalence close `128B / 384B / 1024B / 4096B` Blackwell TMA stride/alignment VCs in microseconds without bit-blasting.
2. **True `O(\Delta)` Incremental `push()`/`pop()` & Assumption-Driven Unsat Cores (`src/simplex.zig`, `src/smt.zig`, `src/bv_prop.zig`, `src/c_abi.zig`, `include/lemma.h`)**:
   - `SparseTableau` adds `ensureOrigVars`, `addUnboundedSlackRow`, and Steinitz-exchange `push()`/`pop()`, while `SmtSolver` pins level-0 root bounds on a persistent warm `inc_lia_tab` (`4.57 µs/op` = `681.6×` speedup on 120-var compiler schedules).
   - `BvPropSolver` adds `users` parent adjacency, `node_live`-filtered `propagateDeltaWorklist`, and `O(\Delta)` `scope_dom_nodes`/`scope_res_nodes` undo trails (`609.5 ns/op` = `191.3×` speedup).
   - Fixed global AIG Tseitin scope isolation in `Aig.blastToSat` (`src/bv.zig`) so cached AIG gates lowered inside `push()` remain valid across `pop()` and subsequent scopes.
   - Exported unified `Solver` (`root.Solver`) and stateful C99 FFI `lemma_solver_push`, `lemma_solver_pop`, `lemma_solver_check_assuming`, and `lemma_solver_unsat_core`.
3. **Zero-Replay Incremental Core Proofs & `1..128`-Bit Word-Level `QF_BV` Proof Synthesis (`src/sat.zig`, `src/smt.zig`, `src/word_bv_opt.zig`)**:
   - Scoped `orig_clauses_log` + active scope/assumption unit hypotheses allow `SmtSolver.buildProof` to emit `BackwardRupTrimmer`-compressed `LMPRF005` & `Alethe` proofs directly without script replay.
   - `buildBvPropProof` synthesizes independently verified `LMPRF005` & `Alethe` certificates for `1..128`-bit word-level `QF_BV` (Tier-1 bounded/modular Presburger lowering in `< 95 µs` + Tier-2 `1..128`-bit `WideAigVec` Tseitin RUP fallback) — 100% verified by the **untouched 624-line** `src/proof.zig` kernel.

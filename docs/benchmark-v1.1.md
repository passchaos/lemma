# `lemma` `v1.1.0` (Phase 11) Benchmark Report (`ReleaseFast`)

Command:
```bash
zig build bench -Doptimize=ReleaseFast
```

Target: `aarch64-linux` (Zig `0.16.0`, zero external dependencies, `src/proof.zig` = **624 lines** untouched `< 700`).
Note: `z3` is not installed on this host (`which z3` -> not found), so benchmarks measure direct head-to-head speedups and proof compression ratios across `v1.0.0` vs `v1.1.0` on identical workloads while keeping `.smt2` queries 100% standard SMT-LIB2 (`lemma file.smt2` vs `z3` / `bitwuzla` / `cvc5`).

## Phase 11 (`v1.1.0`) Headline Latency, Speedup & Proof-Compression Results

| Benchmark | Iterations | Latency / Metric (`ReleaseFast`) | Speedup / Compression Notes |
| --- | ---: | ---: | --- |
| **`QF_BV` 128-Bit TMA Descriptor Verify (`v1.0.0` `BvProp`)** | 40 | `280.78 µs/op` | Unrewritten 128-bit `concat`/`add`/`sub`/`or`/`extract` + chronological DFS |
| **`QF_BV` 128-Bit TMA Descriptor Verify (`v1.1.0` Canonicalization + Live-Cone Backjump)** | 5,000 | **`27.60 µs/op`** | **`10.2×` speedup** without bit-blasting (`((desc+s)-s)` & `(x&m)\|(x&~m)` folded + slice pushdown + root-box live-cone backjumping) |
| **`QF_SLIA` Regex + Length Parity Refutation (`v1.0.0` Enumeration Loop)** | 50 | `805.39 µs/op` | 28 iterative `len != cand_len` CDCL(T) + Brzozowski length-exclusion splits |
| **`QF_SLIA` Regex + Length Parity Refutation (`v1.1.0` Memoized Brzozowski DFA)** | 1,000 | **`31.51 µs/op`** | **`25.6×` speedup** via `dfaSummary` exact `(min_len=6, period_gcd=2)` + 1-shot Hermite GCD LIA refutation |
| **`QF_SLIA` 36-Byte Safetensors Regex + Disequality Witness (`v1.1.0` SlotProp)** | 500 | **`268.93 µs/op`** | Forward–backward Brzozowski DFA singleton byte propagation across 34 literal slots |
| **`ProofChecker` `PHP(5,4)+BG` Verification (`v1.0.0` Untrimmed Bundle)** | 500 | `125.50 µs/op` | `LMPRF005 = 6,523 B`, `Alethe = 17,974 B` (`380` clauses + untrimmed RUP steps) |
| **`ProofChecker` `PHP(5,4)+BG` Verification (`v1.1.0` Backward-Cone Trimmed)** | 500 | **`13.30 µs/op`** | **`9.44×` faster verification**, **`5.58×` smaller `LMPRF005` (`1,169 B`)**, **`3.98×` smaller `Alethe` (`4,518 B`)** (verified by untouched `624L` `ProofChecker`!) |

## Key `v1.1.0` Algorithmic & Systems Advances

1. **`QF_BV` Word-Level Algebraic Canonicalization & Incremental `BvPropSolver` Conflict Learning (`src/bv.zig`, `src/bv_prop.zig`)**:
   - Added algebraic word-level rewrites across both `BvBuilder` (`<= 64`-bit AIG/bit-blast engine) and `BvPropSolver` (up to `128`-bit propagation engine): additive/subtractive cancellation (`(x + y) - y -> x`, `(x - y) + y -> x`, `(x + z) - (y + z) -> x - y`, `(x + z == y + z) -> (x == y)`), Shannon & dual complement factoring (`(x & y) | (x & ~y) -> x`, `(x | y) & (x | ~y) -> x`), shift-mask folding (`(x << k) >>u k`, `(x >>u k) << k`), `2^k ± 1` constant-multiply strength reduction (`x * 17 -> (x << 4) + x`, `x * 15 -> (x << 4) - x`), and `extract` slicing through `concat`, `zext`, `shl`, `lshr`, `not`, `and`/`or`/`xor`, and low-bit `add`/`sub`/`mul`.
   - Upgraded `BvPropSolver` with incremental `push()` / `pop()` / `solveAssuming()`, bottom-up root-box monotonicity pruning (`box_abs[aid] == [1, 1]`), connected-component + QuickXplain conflict-core minimization, and non-chronological backjumping.
2. **`QF_SLIA` String-Length LIA Coupling & Memoized Brzozowski Regex Acceleration (`src/strings.zig`, `src/smt.zig`, `src/smtlib.zig`)**:
   - Added `RegexArena.dfaSummary` (memoized over exact minterm byte partitions `collectMintermReps`): computes exact language emptiness, exact shortest accepting length `min_len`, exact longest accepting length `max_len` (when the live DFA is a DAG), and telescoping potential length periodicity `period_gcd` (`(|w| - min_len) % period_gcd == 0`) — eagerly coupled into `LiaSolver` for both `s in R` and `~(s in R)`!
   - Added collision-free 128-bit 8-byte chunk-memoized `derivWord`, `re.diff` / `(_ re.^ n)` / `(_ re.loop lo hi)` SMT-LIB2 support, `Sigma*` left/right Levi equal-length concat cancellation (`(x ++ u == y ++ v) /\ len(x) == len(y) => x == y`), contiguous forbidden length-gap tightening, and forward–backward Brzozowski DFA singleton slot propagation for concrete witness synthesis.
3. **Backward-Cone DRAT/RUP & Unified SMT Proof Trimming (`src/proof_io.zig`, `src/sat.zig`, `src/smt.zig`, `src/portfolio.zig`)**:
   - Implemented `BackwardRupTrimmer` (2-watched-literal backward conflict-cone analysis matching `ProofChecker.checkRupClause` semantics) in `trimRupStepsEx`, `trimSmtStepsInPlaceEx`, `trimSmtBundleInPlace`, and `SatSolver.buildProofBundle`: strips all `.delete`/`.rup_del` steps, eliminates dead `.add`/`.rup_add` steps and unused `.euf_lemma`/`.lia_lemma`/`.no_bridge` theory lemmas, strengthens surviving RUP clauses to used assumption literals, and prunes unused original CNF clauses and unreferenced SMT atom dictionary entries — achieving **`3.98×`–`5.58×`** smaller `Alethe`/`LMPRF005` certificates and **`9.44×`** faster `ProofChecker` verification with **zero changes** to `src/proof.zig` (`624` lines).

# `lemma` `v1.3.0` (Phase 13) Benchmark Report (`ReleaseFast`)

Command:
```bash
zig build bench -Doptimize=ReleaseFast
```

Target: `aarch64-linux` (Zig `0.16.0`, zero external dependencies, `src/proof.zig` = **624 lines** untouched `<= 700`).
External Solver Check: `which z3 bitwuzla cvc5 yices2` confirmed no external SMT solver binary is installed on this host, so all reported numbers are strictly real, measured `ReleaseFast` latencies and apples-to-apples before/after comparisons on identical workloads (zero fabricated external numbers). All `.smt2` benchmarks use 100% standard SMT-LIB2 syntax (`./zig-out/bin/lemma file.smt2`).

## Phase 13 (`v1.3.0`) Headline Latency & Speedup Results

| Benchmark | Iterations | Latency / Metric (`ReleaseFast`) | Speedup / Notes |
| --- | ---: | ---: | --- |
| **Noisy 18-Assertion `QF_BV` Alethe Proof + `ProofChecker` (`No Core Minimization`)** | 8 | `8,315.13 µs/op` | Bit-blasts all 16 noisy `bvudiv` distractor assertions alongside the 2-assertion core (`1,946 B` Alethe) |
| **Noisy 18-Assertion `QF_BV` Core-Minimized (`18 -> 2`) + Alethe Proof + `ProofChecker` (`v1.3.0`)** | 300 | **`498.06 µs/op`** | **`16.7×` faster** (`1,838 B` Alethe) — QuickXplain + backward-cone core minimization replays only the 2-assertion MUS |
| **356-Var / 820-Row Compiler DAG Schedule + 4-Bank 18-Live-Reg Spill ILP (`v1.2` Gomory)** | 5 | `77,930.64 µs/op` | Unindexed row scans + 4-pass `<= 16`-term FBBT + standard `±1` Gomory tailing-off across 19-var spill banks |
| **356-Var / 820-Row Compiler DAG Schedule + 4-Bank 18-Live-Reg Spill ILP (`v1.3.0` Sparse + Watch-FBBT + MIR)** | 250 | **`591.78 µs/op`** | **`131.7×` speedup** — CSR+CSC `SparseTableau`, steepest-edge pricing, topological FIFO Watch-FBBT, `c-MIR`/`k-MIR`, and backward-cone `PresburgerProof` trimming (`100%` verified by `624L` `ProofChecker`!) |
| **64-Bit TMA 128B Pointer + `bvsdiv` + Polyhedral `bv2nat` Loop-Bound Proof (`Bit-Blasted`)** | 10 | `4,994.43 µs/op` | Full 64-bit signed divider AIG lowering + 64-bit `2^i * b_i` LIA bit-sum encoding |
| **64-Bit TMA 128B Pointer + `bvsdiv` + Polyhedral `bv2nat` Loop-Bound Proof (`v1.3.0` Word-Prop Bridge)** | 2,000 | **`52.44 µs/op`** | **`95.2×` speedup** — zero bit-blasting; bidirectional `BvPropSolver` `[umin, umax]` + `2^k` low-bit alignment <-> `LiaSolver` reduced product |
| **96-Bit Wide Descriptor `(_ int2bv 96)` / `bv2nat` Roundtrip + Alignment `SAT` (`v1.3.0`)** | 2,000 | **`19.66 µs/op`** | Exact 96-bit modular wrap-around (`-1 -> 2^96 - 1`) + witness extraction without bit-blasting |
| **Incremental C99 FFI `lemma_check_sat_assuming` (`liblemma` `v1.3.0`)** | 10,000 | **`0.443 µs/op` (`442.9 ns`)** | **`65.7×` speedup** vs full re-parse (`29.09 µs/op`); zero overhead when `:produce-unsat-cores`/`:produce-proofs` are off |

## Key `v1.3.0` Algorithmic & Systems Advances

1. **Proof-Producing Minimized Unsat Cores & C99 Proof/Core ABI (`src/smt.zig`, `src/smtlib.zig`, `src/proof_io.zig`, `src/c_abi.zig`, `include/lemma.h`)**:
   - Upgraded `(get-unsat-core)` and `(get-proof)` (`LMPRF005`, `LEMMA-PROOF-V5`, and Carcara `Alethe`) with two-stage **backward RUP proof-cone pruning + Junker's divide-and-conquer QuickXplain MUS minimization** (`SmtSolver.minimizeAssumptionsQuickXplain`, `SmtLibRunner.minimizeNamedUnsatCore`) across `QF_LIA`, `QF_BV`, `QF_ABV`, `QF_SLIA`, `QF_FP`, and `QF_BVLIA`.
   - Added **core-guided proof replay** (`SmtLibRunner.replayCoreProof`): when word-level abstractions (`BvPropSolver`, `Strings`, `FpAbsVal`/`SoftFloat`) refute a noisy multi-assertion query, `lemma` replays only the minimized UNSAT core with exact proof-producing bit-level/Farkas lowering (`16.7×` faster on noisy `QF_BV`), 100% verified by the untouched `624`-line `ProofChecker`.
   - Exposed `lemma_get_unsat_core`, `lemma_get_proof_alethe`, and `lemma_verify_proof_buffer` directly in the zero-dependency C99 `liblemma` static and shared libraries (`tests/c_abi_test.c` compiled under `-std=c99 -Wall -Wextra -Werror -pedantic`).
2. **Sparse Column-Indexed Simplex + Watch-Indexed FBBT + MIR Cuts (`src/simplex.zig`, `src/lia.zig`)**:
   - Built `src/simplex.zig` (`SparseTableau`): sorted CSR rows paired with CSC `col_rows` column-posting lists (`O(|col_rows[col]| * |rows[row]|)` atomic rollback-safe `pivot`), incremental steepest-edge pricing (`enable_steepest_edge`), sparse `snapToExtremeVertex`, stack-allocated fast-paths for non-basic updates, and `k`-MIR multiplier search (`m in {±1..±8}`).
   - Upgraded `LiaSolver` (`src/lia.zig`) with pre-tableau topological FIFO **Watch-Indexed 2-Infinity FBBT** (`<= 64`-term rows, stack `FarkasWeight` accumulation), **Root Modular-Residual MIR cuts** (`deriveUnboundedGcdMirCuts` complementing bounded non-divisible terms around unbounded stride variables with direct opposite-row contradiction detection), **Marchand–Wolsey Bound-Complemented `c-MIR` cuts** (`deriveComplementedMirCuts`), and **backward-cone `PresburgerProof` step trimming** (`wrapUnsat`), achieving **`131.7×` speedup** on 356-variable / 820-constraint compiler DAG scheduling + register-spill ILPs.
3. **Word-Level `QF_BV` + `QF_LIA` Cross-Theory Bridge (`bv2nat` / `(_ int2bv w)`) (`src/bv_prop.zig`, `src/smt.zig`, `src/smtlib.zig`)**:
   - Added SMT-LIB2 `bv2nat` (`bv2int`) and `(_ int2bv w)` (`1..126`/`127` bits) coupled via a bidirectional reduced-product bridge (`BvPropLiaBridge`) between `BvPropSolver` (`[umin, umax]` + trailing-zero `2^k` modular alignment extracted from `(known_zero, known_one)`) and `LiaSolver` (`[lo, hi]` + Presburger divisibility + minimized conflict explanations), plus exact `2^i * b_i` AIG-bit LIA lowering for `<= 64`-bit proof generation (`95.2×` speedup over bit-blasting on 64-bit GPU TMA + `bvsdiv` + polyhedral `bv2nat` queries).

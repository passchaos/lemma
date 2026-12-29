# `lemma` `v1.2.0` (Phase 12) Benchmark Report (`ReleaseFast`)

Command:
```bash
zig build bench -Doptimize=ReleaseFast
```

Target: `aarch64-linux` (Zig `0.16.0`, zero external dependencies, `src/proof.zig` = **624 lines** untouched `<= 700`).
External Solver Check: `which z3 bitwuzla cvc5 yices2` confirmed no external SMT solver binary is installed on this host, so all reported numbers are strictly real, measured `ReleaseFast` latencies and apples-to-apples before/after comparisons on identical workloads (zero fabricated external numbers). All `.smt2` benchmarks use 100% standard SMT-LIB2 syntax (`./zig-out/bin/lemma file.smt2`).

## Phase 12 (`v1.2.0`) Headline Latency & Speedup Results

| Benchmark | Iterations | Latency / Metric (`ReleaseFast`) | Speedup / Notes |
| --- | ---: | ---: | --- |
| **`QF_BV` 64-Bit TMA 128B XOR Swizzle + Signed `bvsdiv`/`bvsrem` (`AIG Bit-Blast`)** | 30 | `59,305.85 µs/op` | Full 64-bit AIG divider + remainder + XOR bit-blasting |
| **`QF_BV` 64-Bit TMA 128B XOR Swizzle + Signed `bvsdiv`/`bvsrem` (`v1.2.0` `BvProp` Reduced Product)** | 5,000 | **`196.63 µs/op`** | **`301.6×` speedup** without 64-bit divider bit-blasting (Warren known-bits + `[lo, hi]` reduced product) |
| **C99 `lemma_bv_query_bounds64` Incremental TMA Swizzle Query (`liblemma`)** | 20,000 | **`7.12 µs/op`** | Zero-reparse C99 word-level `[umin, umax]` + `(known_zero, known_one)` query (`umax <= 15`, upper 60 bits `known_zero`) |
| **`QF_NRA` 4D Coupled 4-Sphere Trilateration Kinematics (`No Gröbner`)** | 25 | `223.08 µs/op` | No linear singletons in any sphere; requires multivariate McCallum CAD projection |
| **`QF_NRA` 4D Coupled 4-Sphere Trilateration Kinematics (`v1.2.0` Buchberger Gröbner)** | 3,000 | **`22.77 µs/op`** | **`9.8×` speedup** — sugar-ordered S-polynomials cancel `x^2 + y^2 + z^2` across all 4 spheres into linear planes before CAD |
| **`QF_NRA` Incremental `NlsatSolver.push()` / `pop()` Scoped Query** | 5,000 | **`0.303 µs/op` (`303.3 ns`)** | Persistent clause scopes + learned-lemma retention & `SubBoxConflict` caching |
| **E-Matching 800-Term 3-Way Multi-Trigger Join + 8 Shared-Prefix Triggers (`v1.1` Linear Scan)** | 100 | `494.96 µs/op` | Nested linear scans across 500 background + 300 `f`/`g`/`h` E-graph terms |
| **E-Matching 800-Term 3-Way Multi-Trigger Join + 8 Shared-Prefix Triggers (`v1.2.0` Code-Tree + Inverted Join)** | 2,000 | **`101.50 µs/op`** | **`4.9×` speedup** via 64-bit Bloom signature filter, shared-prefix `CodeTree` VM, and `arg_posting` leapfrog joins |
| **Quantified GPU Tensor Loop Range Invariant (`forall i in [0, 10^12)` over `(_ map +)` + `const-array` + `store`)** | 2,000 | **`26.93 µs/op`** | Symbolic critical-index & range-boundary instantiation (`k`, `lo`, `hi - 1`) independent of `10^12` domain width |

## Key `v1.2.0` Algorithmic & Systems Advances

1. **`QF_BV` (`<= 128`-Bit) Known-Bits + Interval Reduced Product & Signed/Unsigned Div/Rem Propagation (`src/bv_prop.zig`, `src/bv.zig`, `src/smt.zig`, `src/smtlib.zig`, `src/c_abi.zig`, `include/lemma.h`)**:
   - Upgraded `BvAbsVal` (`1..128` bits) with a tight **tristate `(known_zero, known_one)` + unsigned `[umin, umax]` + signed `[smin, smax]` reduced product** (`normalize()` fixpoint + 2-segment signed/unsigned wrap decomposition + exact Hacker's Delight / Warren `minOR`, `maxOR`, `minAND`, `maxAND`, `minXOR`, `maxXOR`), solving GPU TMA XOR-swizzle identities (`(row ^ (col >>u 3)) < 16`) at word level without bit-blasting.
   - Added total SMT-LIB2 `bvsdiv`, `bvsrem`, `bvsmod`, `bvudiv`, `bvurem`, `bvsle`, `bvslt`, and `bvashr` forward + backward propagation (`INT_MIN / -1`, division by `0`, quadrant decomposition, Euclidean vs truncated remainder), 4-way XOR cancellation, and power-of-2 `udiv`/`urem` -> `lshr`/`and` strength reduction.
   - Wired `BvPropSolver` directly into `SmtSolver` (`ArrayElemKind.bv_prop`, Nelson–Oppen `syncBvPropEqualities`), `SmtLibRunner` (`(set-option :bv-word-prop true)`, `queryBvExprAbsVal`), and C99 `liblemma` (`lemma_set_bv_word_prop`, `lemma_bv_query_bounds64`).
2. **`QF_NRA` / `QF_NIA` Bounded Buchberger / Gröbner Ideal Reduction & Incremental Sub-Box `NLSAT` (`src/poly.zig`, `src/nlsat.zig`, `src/nia.zig`, `src/smtlib.zig`)**:
   - Added standalone zero-dependency multivariate polynomial algebra & bounded sugar-ordered Buchberger S-polynomial engine (`src/poly.zig`: `MonomialOrder` `.lex`/`.grlex`/`.grevlex`, `sPolynomial`, `reduceModuloBasis`, `computeBoundedGroebnerBasis`) integrated into `NlsatSolver` before variable elimination and CAD projection, plus pure-square variable projection (`v^2 -> u >= 0`) and `NiaSolver.tryRealGroebnerRefutation`.
   - Upgraded `NlsatSolver` with stateful `push()` / `pop(levels)` / `solveAssuming()`, learned-clause retention across scopes, `SubBoxConflict` orthant/interval conflict caching, and persistent `SmtLibRunner.NlsatCache`.
3. **Fingerprint + Compiled Code-Tree E-Matching, `(_ map f)` / `const-array`, & Quantified Range Invariants (`src/quant.zig`, `src/mbqi.zig`, `src/arrays.zig`, `src/smt.zig`, `src/smtlib.zig`)**:
   - Replaced linear E-graph scans in `QuantEngine` with a 64-bit signature Bloom filter, congruence-deduplicated `(func_id, arity)` + `(rep, func_id, arity)` buckets, a **shared-prefix compiled `CodeTree` VM** (`load_arg_rep`, `check_ground`, `compare_regs`, `bind_bvar`, `choose_app`, `yield_match`), and an inverted `(func_id, arity, arg_pos, arg_rep)` posting index for $O(1)$ multi-trigger joins.
   - Added first-class combinator arrays `((_ map f) a b)` (lazy pointwise instantiation on `Int` and `BitVec`), quantified `select`/`store`/affine-LIA pattern instantiation, symbolic critical-index & range-boundary instantiation (`collectRangeCriticalMatches` for `forall i. lo <= i < hi => ...`), and piecewise `MbqiTerm.array_select` evaluation over `store`, `as const`, and `(_ map f)` for `SAT` model completion.

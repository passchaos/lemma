# `lemma` Phase 5 Benchmarks (`ReleaseFast`)

Measured with Zig `0.16.0` (`zig build bench -Doptimize=ReleaseFast`) on `aarch64-linux` (zero external dependencies, pure Zig stdlib).
(`z3` is not installed on this host, so benchmarks document reproducible `lemma` `ReleaseFast` latencies and direct apples-to-apples Phase 4 -> Phase 5 speedups.)

## 1. CaDiCaL-Grade CDCL Inprocessing Speedups (Phase 4 Baseline vs Phase 5)

Phase 5 adds Bounded Variable Elimination (BVE) with exact `bve_stack` model reconstruction and literal-sum growth control (`elimbound = 0`), single-pass $O(V + M)$ Equivalent Literal Substitution (ELS), clause subsumption & self-subsuming resolution (SSR), clause vivification, failed-literal probing + hyper-binary resolution (HBR), bounded hyper-ternary resolution, and periodic target/best rephasing — all incremental `push`/`pop`-safe and DRAT/RUP proof-emitting!

| Benchmark | Iterations | Phase 4 CDCL (µs/op) | Phase 5 + Inprocess (µs/op) | Speedup |
| --- | ---: | ---: | ---: | ---: |
| `SAT PHP(8,7)` UNSAT (1 thread) | 10 | 44,516.4 µs | **38,605.6 µs** | **`1.15×`** |
| `SAT PHP(8,7)` UNSAT (4T Portfolio + Bus) | 10 | 44,516.4 µs | **24,843.3 µs** | **`1.79×`** |
| `SAT PHP(8,7)` UNSAT (4T Cube-and-Conquer, 16 cubes) | 10 | 44,516.4 µs | **15,198.5 µs** | **`2.93×`** |
| `SAT PHP(9,8)` UNSAT (72 vars, 297 clauses, 1T) | 2 | 432,553.5 µs | **413,490.8 µs** | **`1.05×`** |
| `SAT PHP(9,8)` UNSAT (4T Cube-and-Conquer, 16 cubes) | 2 | 432,553.5 µs | **253,374.8 µs** | **`1.71×`** |
| `SAT` Tseitin Parity + Redundant-Cone Miter (12-var XOR + 8-deep MUX cones) | 50 | 2,524.9 µs | **1,792.7 µs** | **`1.41×`** |
| `QF_BV` 7-bit Multiplier Commutativity (`a * b != b * a`) | 25 | 122,036.8 µs | **96,031.5 µs** | **`1.27×`** |
| `QF_FP` IEEE-754 `FP8 E4M3FN` `a * b === b * a` ($2^{16}$ pairs incl. subnormals/qNaN) | 25 | 80,637.6 µs | **51,142.1 µs** | **`1.58×`** |

## 2. Algebraic Datatypes Theory (`QF_DT` / `QF_UFDTLIA`)

Dedicated CDCL(T) `DatatypeSolver` over `EufSolver` enforcing constructor injectivity, constructor disjointness, `is-Ctor` & `(_ is Ctor)` testers, selector projection, lazy exhaustiveness / $\eta$-expansion, and exact Tarjan/DFS occurs-check acyclicity with minimal LCA conflict explanations (`declare-datatype` & mutually recursive `declare-datatypes` in SMT-LIB 2.6 / Z3 2.5 syntax).

| Benchmark | Iterations | Latency (µs/op) | Notes |
| --- | ---: | ---: | --- |
| `QF_DT` 3-step recursive `List` occurs-check (`l0 = Cons(1, l1), l1 = Cons(2, l2), l2 = Cons(3, l0)`) | 2,000 | **14.56 µs** | Full SMT-LIB2 parse + EUF congruence + cycle detection + minimal conflict refutation |
| `QF_UFDTLIA` Mutually Recursive Compiler AST/IR (`Expr`/`Stmt`) pass proof | 1,000 | **43.32 µs** | `declare-datatypes` + nested constructor/selector projection + LIA cancellation (`x - x == 0`) |

## 3. Unified End-to-End SMT Proof Pipeline (`src/proof.zig` + `src/proof_io.zig`)

Unified CDCL(T) `.smt` proof certificates combining `rup_add`/`rup_del`, `euf_lemma` (congruence closure subproofs), `lia_lemma` (Farkas + Chvátal–Gomory + Presburger B&B trees), and `no_bridge` (Nelson–Oppen `Int == EUF` equality bridges), independently verified by the **624-line** (`< 650`-line hard budget) stdlib-only `ProofChecker` kernel with binary (`LMPRF001`) and text (`LEMMA-PROOF-V1`) roundtrip serialization.

| Benchmark | Iterations | Latency (µs/op) | Artifact Size |
| --- | ---: | ---: | --- |
| `QF_UFLIA` Nelson–Oppen Solve + `buildProof` + Binary Serialize/Deserialize + `ProofChecker.verify` | 1,000 | **32.51 µs** | **768 bytes** (`LMPRF001` binary) |

## Regression Check (Phases 1–4 in Same `ReleaseFast` Run)

- **Phase 1**: `verifyMbarrierProtocol` `0.502 µs`, `Analyzer` `1.701 µs`, `LiaSolver + ProofChecker` `5.066 µs`, `verifyTmaAndVectorAlignment` `17.52 µs`, `IlpSolver` DAG `29.36 µs` / SPMD `912.9 µs`.
- **Phase 2**: `QF_BV` BF16 `0.606 µs`, `EufSolver` `3.691 µs`, `SatSolver` PHP(5,4) `14.43 µs` (`31.77 µs` with RUP `ProofChecker`), SMT-LIB2 `QF_LIA` `28.28 µs`, `QF_UFLIA` `344.7 µs`.
- **Phase 3**: Alive2 `BF16` `x+(-0.0)===x` `280.0 µs`, `F16` `292.8 µs`, `F32` Axiom G32 `952.2 µs`, `F64` Axiom G32 `4.76 ms`, `F16` Axiom G42 `168.7 µs`, Quantifier E-Matching `10.56–14.14 µs`.
- **Phase 4**: `32-bit AIG SAT-Sweep` `626.5 µs` (`7.0×`), `64-bit WordBvOpt` `1.014 µs` (`4,300×`), `Arrays QF_AX RoW` `6.50 µs`, `MaxSMT OLL` `6.89 µs`, `OMT Lexicographic` `47.11 µs`, `QF_NIA Blackwell SMEM` `18.23 ms`, `QF_NRA Cauchy-Schwarz` `0.330 µs`.
- **Test & OOM Coverage**: **`51/51`** tests pass in both `Debug` and `ReleaseSafe` (0 fail, 0 skip, 0 leaks), including dedicated exhaustive `std.testing.checkAllAllocationFailures` tests across every Phase 1–5 module and `src/proof.zig` audited at **624 lines** (`< 650`).

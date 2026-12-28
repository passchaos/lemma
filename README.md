# `lemma`

A standalone, zero-dependency Zig 0.16.0 symbolic constraint & proof-producing CDCL(T) SMT solver library.

`lemma` is built for deterministic, microsecond-scale compiler verification, formal 0-ULP IEEE-754 rewrite rule proving, CaDiCaL-grade SAT inprocessing, Algebraic Datatypes (`QF_DT`) for AST/IR verification, first-class memory/array reasoning, word-level & SAT-swept bit-vectors, Optimization Modulo Theories (OMT / MaxSMT), nonlinear GPU schedule bounds (`QF_NIA`/`QF_NRA`), and unified end-to-end proof-producing SMT solving (serving `axiom`, `axial`, `forge`, `elen`, and `hetu`).

## Architecture & Modules

### Phase 1 — Symbolic Analysis, Presburger LIA, 0-1 ILP & Compiler Verification
| Module | File | Responsibility |
| --- | --- | --- |
| **Symbolic Expression Arena** | `src/expr.zig` | Flat hashconsed arena (`ExprId: u32`, `VarId: u32`, `ExprArena`) with canonical sorted affine sums, `add`/`sub`/`mul`/`floordiv`/`mod`/`min`/`max`/`select`, comparisons, boolean connectives, and deterministic `simplify()`. |
| **Interval + Modular Analyzer** | `src/analyzer.zig` | Halide/TVM-grade signed 128-bit `Interval { lo, hi }` + `Modular { rem, mod }` (`mod == 0` = exact constant), CRT `meet`, scoped `pushScope`/`popScope`, symbolic bound cancellation (`d * floordiv(E, d) <= E`), and infallible **zero-allocation hot queries** (`canProve`, `canProveZero`, `canProveBounds`, `canProveAligned`). |
| **Presburger / LIA Solver** | `src/lia.zig` | Exact rational (`i128`/`i256`) Dutertre–de Moura Simplex + GCD/Gomory fractional cuts + Branch-and-Bound + Fourier–Motzkin elimination returning exact integer `Model` on `sat` and verifiable `ProofCertificate` on `unsat`. |
| **Exact 0-1 ILP Solver** | `src/ilp.zig` | Branch-and-Bound with fixpoint 0-1 propagation and exact `i128` dual-certified LP relaxation bounds + reduced-cost fixing, including `solveEgraphDagExtraction` and `solveSpmdSharding`. |
| **Trusted Proof Checker** | `src/proof.zig` | Self-contained **624-line** (`< 650`-line hard limit) stdlib-only trusted kernel (`ProofChecker.verify`) independently verifying Farkas, Chvátal–Gomory, Branch-and-Bound Presburger, interval/modular, EUF congruence, DRAT/RUP SAT, and **combined Nelson–Oppen CDCL(T) `.smt` proof certificates**. |
| **Compiler Verification Helpers** | `src/compiler.zig` | `verifyTmaAndVectorAlignment`, `verifyMbarrierProtocol` (catching Blackwell G73 `.noinc` deadlocks), and proof-carrying `verifyViewInjectivity`. |

### Phase 2 — Modern High-Performance CDCL(T) SMT Core
| Module | File | Responsibility |
| --- | --- | --- |
| **CDCL SAT Core** | `src/sat.zig` | Flat SoA 2-Watched-Literal SAT engine with blocking literals, inline binary-clause fast path, EVSIDS binary max-heap + phase saving + CaDiCaL target/best rephasing, 1-UIP conflict analysis + recursive clause minimization, tiered LBD clause DB, Glucose EMA + Luby restarts, incremental `push`/`pop` & assumptions, `analyzeFinal` UNSAT cores, BVE model reconstruction, DRAT/RUP & unified SMT proof logging, and native CDCL(T) theory callbacks. |
| **EUF Theory Solver** | `src/euf.zig` | Incremental backtrackable union-by-size Congruence Closure with **Nieuwenhuis–Oliveras O(log N) LCA proof forest** for minimal conflict explanations, eager theory propagation, and `ProofChecker.verify` congruence certificate export. |
| **Bit-Vector (`QF_BV`) Engine** | `src/bv.zig` | Fixed-width bit-vectors (`1..64` bits: `u8`/`u16`/`u32`/`u64`, FP16/BF16/FP8/NVFP4 bit-packing) supporting `add`/`sub`/`mul`/`udiv`/`urem`/`and`/`or`/`xor`/`shl`/`lshr`/`ashr`/`concat`/`extract`/`ult`/`slt`/`eq` with algebraic simplification, structurally hashconsed **AIG**, and lazy Tseitin bit-blasting into `SatSolver`. |
| **CDCL(T) + Nelson–Oppen Engine** | `src/smt.zig` | Unified SMT solver combining `SatSolver`, `EufSolver`, `DatatypeSolver`, `ArraySolver`, incremental backtracking `LiaSolver`, `BvBuilder`, `QuantEngine`, Nelson–Oppen equality sharing, and `buildProof()` unified SMT proof export (`QF_UF`, `QF_LIA`, `QF_BV`, `QF_DT`, `QF_UFLIA`, `QF_UFDTLIA`, `QF_AX`, `QF_AUFLIA`, `QF_ABV`, `UF`). |
| **SMT-LIB2 Parser & Runner** | `src/smtlib.zig` | Zero-dependency SMT-LIB2 parser and command runner supporting `set-logic`, `declare-sort`, `declare-datatype`, `declare-datatypes`, `declare-const`, `declare-fun`, `(Array Index Elem)` `select`/`store`, `is-Ctor` & `(_ is Ctor)`, `assert`, `let`, `forall`, `exists`, `minimize`, `maximize`, `assert-soft`, `get-objectives`, `push`/`pop`, `check-sat`, and `get-model`. |

### Phase 3 — `QF_FP` IEEE-754 Theory, Alive2 0-ULP Prover, Quantifier E-Matching & Multi-Threaded Portfolio
| Module | File | Responsibility |
| --- | --- | --- |
| **IEEE-754 Floating-Point (`QF_FP`)** | `src/fp.zig` | Bit-exact IEEE-754-2008 & `FP8 E4M3FN` semantics (`FP8 E4M3FN`, `BF16`, `F16`, `F32`, `F64`) lowered via `BvBuilder` AIG + `SatSolver`: `fpNeg`, `fpAbs`, classification predicates, `fpEq`/`fpBitEq`, `fpLt`/`fpLe`, `fpMin`/`fpMax`, RNE-exact `fpAdd`/`fpSub`/`fpMul`/single-rounding `fpFma`, and `fpCast`. |
| **Alive2-Style 0-ULP Rewrite Prover** | `src/alive.zig` | Formal compiler rewrite verifier (`verifyUnary`, `verifyBinary`, `verifyTernary`) with `.bitwise_exact`, `.canonical_nan`, and `.ieee_eq` equivalence modes and exact bit-level counterexample extraction (signed-zero, FMA, Axiom G32, Axiom G42). |
| **Quantifier E-Matching Engine** | `src/quant.zig` | Trigger-based E-matching instantiation over `EufSolver` congruence classes with explicit `:pattern` triggers, automatic covering-trigger extraction, bounded instantiation rounds, and canonical substitution deduplication. |
| **Multi-Threaded Portfolio & Cube-and-Conquer** | `src/portfolio.zig` | Zero-dep `std.Thread` parallel `PortfolioSolver` (diverse CDCL profiles + lock-light `SharedClauseBus` for unit & `LBD <= 2` glue clauses + atomic cancellation) and `CubeAndConquerSolver` (`2^k` disjoint cubes with incremental clause reuse). |

### Phase 4 — First-Class Arrays, Word-Level BV Opt / AIG SAT-Sweeping, OMT/MaxSMT & Nonlinear Arithmetic
| Module | File | Responsibility |
| --- | --- | --- |
| **First-Class Theory of Arrays** | `src/arrays.zig` | Lazy CDCL(T) McCarthy Read-Over-Write (`select(store(a,i,v),j)`) + Extensionality (`a != b => exists k. select(a,k) != select(b,k)`) over `EufSolver` supporting `QF_AX`, `QF_AUFLIA`, and `QF_ABV`. |
| **Word-Level BV Opt & AIG SAT-Sweeping** | `src/bv_opt.zig` | Hashconsed word-level BV DAG (`WordBvOpt`) with exact `known_zero`/`known_one` + unsigned interval propagation, algebraic normalization, bit-width slicing, and 64-pattern bit-parallel simulation-guided **structural AIG SAT-sweeping (`proveAigUnsatSwept`)** for `7×–4,300×` speedup on 32/64-bit BV proofs. |
| **Optimization Modulo Theories (OMT / MaxSMT)** | `src/omt.zig` | Stratified Core-Guided Weighted MaxSMT (`MaxSmtOptimizer` — Fu-Malik / OLL with arc-consistent Totalizer networks) and exact single / lexicographic multi-objective linear `OmtOptimizer` (`minimize` / `maximize`) over `CDCL(T)`. |
| **Nonlinear Arithmetic (`QF_NIA` / `QF_NRA`)** | `src/nia.zig` | Iterative HC4 forward-backward interval tightening + exact McCormick convex-hull envelope linearization + quadratic tangent-plane cuts + spatial Branch-and-Bound over `LiaSolver` (`NiaSolver` feasibility & global optimization + continuous `NraSolver`). |

### Phase 5 — CaDiCaL-Grade SAT Inprocessing, Algebraic Datatypes (`QF_DT`) & Unified SMT Proof Pipeline
| Module | File | Responsibility |
| --- | --- | --- |
| **CaDiCaL-Grade SAT Inprocessing** | `src/inprocess.zig` | Bounded Variable Elimination (BVE) with exact `bve_stack` witness reconstruction & `elimbound = 0`, single-pass $O(V + M)$ Equivalent Literal Substitution (ELS), clause subsumption & self-subsuming resolution (SSR), clause vivification, failed-literal probing + hyper-binary resolution (HBR), and bounded hyper-ternary resolution — incremental `push`/`pop` & DRAT/RUP compatible! |
| **Algebraic Datatypes (`QF_DT`)** | `src/datatypes.zig` | Dedicated CDCL(T) inductive datatype theory over `EufSolver` for single & mutually recursive datatypes (`declare-datatype` / `declare-datatypes`), constructors, selectors, `is-Ctor` & `(_ is Ctor)` testers, injectivity, disjointness, lazy exhaustiveness / $\eta$-expansion, and exact occurs-check acyclicity. |
| **Proof Certificate Binary & Text I/O** | `src/proof_io.zig` | Self-contained binary (`LMPRF001`) and human-auditable text (`LEMMA-PROOF-V1`) serializer, deserializer, and roundtrip bundle (`OwnedProofBundle`) covering every `Problem` + `ProofCertificate` variant including unified CDCL(T) `.smt` proofs. |

## Building, Testing & Benchmarking

Requires Zig `0.16.0` (zero external dependencies):

```bash
# Format check
zig fmt --check src/ bench/ build.zig build.zig.zon

# Full unit, integration, differential fuzzing, hardware F16 0-ULP, and exhaustive OOM tests (51/51)
zig build test --summary all
zig build test -Doptimize=ReleaseSafe --summary all

# Phase 1 + Phase 2 + Phase 3 + Phase 4 + Phase 5 microbenchmarks
zig build bench -Doptimize=ReleaseFast
```

See [`docs/benchmark-phase2.md`](docs/benchmark-phase2.md), [`docs/benchmark-phase3.md`](docs/benchmark-phase3.md), [`docs/benchmark-phase4.md`](docs/benchmark-phase4.md), and [`docs/benchmark-phase5.md`](docs/benchmark-phase5.md) for measured `ReleaseFast` latencies and speedups.

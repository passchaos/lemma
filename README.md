# `lemma`

A standalone, zero-dependency Zig 0.16.0 symbolic constraint, invariant-synthesis, and proof-producing CDCL(T) SMT solver library.

`lemma` is built for deterministic, microsecond-scale compiler & GPU schedule verification, formal 0-ULP IEEE-754/`FP8`/`BF16` rewrite rule proving, CaDiCaL-grade SAT inprocessing, Theory of Strings & Regular Expressions (`QF_S`/`QF_SLIA`), Craig interpolation & unbounded IC3/PDR Constrained Horn Clause (`CHC`) safety synthesis, Bitwuzla-style 64-bit `QF_BV` Propagation-Based Local Search (`SLS`), Algebraic Datatypes (`QF_DT`), first-class Arrays (`QF_AX`/`QF_AUFLIA`/`QF_ABV`), Optimization Modulo Theories (OMT / MaxSMT), nonlinear arithmetic (`QF_NIA`/`QF_NRA`), and unified end-to-end proof-producing SMT solving (serving `axiom`, `axial`, `forge`, `elen`, and `hetu`).

## Architecture & Modules

### Phase 1 — Symbolic Analysis, Presburger LIA, 0-1 ILP & Compiler Verification
| Module | File | Responsibility |
| --- | --- | --- |
| **Symbolic Expression Arena** | `src/expr.zig` | Flat hashconsed arena (`ExprId: u32`, `VarId: u32`, `ExprArena`) with canonical sorted affine sums, `add`/`sub`/`mul`/`floordiv`/`mod`/`min`/`max`/`select`, comparisons, boolean connectives, and deterministic `simplify()`. |
| **Interval + Modular Analyzer** | `src/analyzer.zig` | Halide/TVM-grade signed 128-bit `Interval { lo, hi }` + `Modular { rem, mod }` (`mod == 0` = exact constant), CRT `meet`, scoped `pushScope`/`popScope`, symbolic bound cancellation (`d * floordiv(E, d) <= E`), and infallible **zero-allocation hot queries** (`canProve`, `canProveZero`, `canProveBounds`, `canProveAligned`). |
| **Presburger / LIA & LRA Solver** | `src/lia.zig` | Exact rational (`i128`/`i256`) Dutertre–de Moura Simplex (`solve` & pure polynomial-time `solveRational`) + GCD/Gomory fractional cuts + Branch-and-Bound + Fourier–Motzkin elimination returning exact witnesses on `sat` and verifiable `ProofCertificate`s on `unsat`. |
| **Exact 0-1 ILP Solver** | `src/ilp.zig` | Branch-and-Bound with fixpoint 0-1 propagation and exact `i128` dual-certified LP relaxation bounds + reduced-cost fixing, including `solveEgraphDagExtraction` and `solveSpmdSharding`. |
| **Trusted Proof Checker** | `src/proof.zig` | Self-contained **624-line** (`< 700`-line hard limit) stdlib-only trusted kernel (`ProofChecker.verify` / `verifyChecked`) independently verifying Farkas, Chvátal–Gomory, Branch-and-Bound Presburger, interval/modular, EUF congruence, DRAT/RUP SAT, and **combined Nelson–Oppen CDCL(T) `.smt` proof certificates**. |
| **Compiler Verification Helpers** | `src/compiler.zig` | `verifyTmaAndVectorAlignment`, `verifyMbarrierProtocol` (catching Blackwell G73 `.noinc` deadlocks), and proof-carrying `verifyViewInjectivity`. |

### Phase 2 — Modern High-Performance CDCL(T) SMT Core
| Module | File | Responsibility |
| --- | --- | --- |
| **CDCL SAT Core** | `src/sat.zig` | Flat SoA 2-Watched-Literal SAT engine with blocking literals, inline binary-clause fast path, EVSIDS binary max-heap + phase saving + CaDiCaL target/best rephasing, 1-UIP conflict analysis + recursive clause minimization, tiered LBD clause DB, Glucose EMA + Luby restarts, incremental `push`/`pop` & assumptions, `unsat_core` extraction, BVE model reconstruction, DRAT/RUP & unified SMT proof logging, and native CDCL(T) theory callbacks. |
| **EUF Theory Solver** | `src/euf.zig` | Incremental backtrackable union-by-size Congruence Closure with **Nieuwenhuis–Oliveras O(log N) LCA proof forest** for minimal conflict explanations, eager theory propagation, and `ProofChecker` congruence certificate export. |
| **Bit-Vector (`QF_BV`) Engine** | `src/bv.zig` | Fixed-width bit-vectors (`1..64` bits) supporting `add`/`sub`/`mul`/`udiv`/`urem`/`and`/`or`/`xor`/`shl`/`lshr`/`ashr`/`concat`/`extract`/`ult`/`slt`/`eq` with algebraic simplification, structurally hashconsed **AIG**, 64-lane SIMD-in-a-register witness finder (`Aig.trySimSat64`), and lazy Tseitin bit-blasting into `SatSolver`. |
| **CDCL(T) + Nelson–Oppen Engine** | `src/smt.zig` | Unified SMT solver combining `SatSolver`, `EufSolver`, `StringSolver`, `DatatypeSolver`, `ArraySolver`, incremental `LiaSolver`, `BvBuilder`, `QuantEngine`, Nelson–Oppen equality/length sharing, and `buildProof()` unified SMT proof export (`QF_UF`, `QF_LIA`, `QF_BV`, `QF_S`, `QF_SLIA`, `QF_DT`, `QF_UFLIA`, `QF_UFDTLIA`, `QF_AX`, `QF_AUFLIA`, `QF_ABV`, `UF`). |
| **SMT-LIB2 Parser & Runner** | `src/smtlib.zig` | Zero-dependency SMT-LIB2 parser and command runner supporting `set-logic`, `declare-sort`, `declare-datatype`/`declare-datatypes`, `declare-const`, `declare-fun`, `String` & `RegLan` (`str.*`, `re.*`), `(Array Index Elem)` `select`/`store`, `is-Ctor` & `(_ is Ctor)`, `assert`, `let`, `forall`/`exists`, `minimize`/`maximize`/`assert-soft`/`get-objectives`, `push`/`pop`, `check-sat`, and `get-model`. |

### Phase 3 — `QF_FP` IEEE-754 Theory, Alive2 0-ULP Prover, Quantifier E-Matching & Multi-Threaded Portfolio
| Module | File | Responsibility |
| --- | --- | --- |
| **IEEE-754 Floating-Point (`QF_FP`)** | `src/fp.zig` | Bit-exact IEEE-754-2008 & `FP8 E4M3FN` semantics (`FP8 E4M3FN`, `BF16`, `F16`, `F32`, `F64`) lowered via `BvBuilder` AIG + `SatSolver`, including single-rounding `fpFma` and exact `fpMin`/`fpMax` signed-zero/NaN semantics. |
| **Alive2-Style 0-ULP Rewrite Prover** | `src/alive.zig` | Formal compiler rewrite verifier (`verifyUnary`, `verifyBinary`, `verifyTernary`) with `.bitwise_exact`, `.canonical_nan`, and `.ieee_eq` modes and exact bit-level counterexample extraction. |
| **Quantifier E-Matching Engine** | `src/quant.zig` | Trigger-based E-matching instantiation over `EufSolver` congruence classes with `:pattern` triggers, automatic covering-trigger extraction, and bounded instantiation rounds. |
| **Multi-Threaded Portfolio & Cube-and-Conquer** | `src/portfolio.zig` | Zero-dep `std.Thread` parallel `PortfolioSolver` (diverse CDCL profiles + `SharedClauseBus` for unit & `LBD <= 2` glue clauses) and `CubeAndConquerSolver` (`2^k` disjoint cubes). |

### Phase 4 — First-Class Arrays, Word-Level BV Opt / AIG SAT-Sweeping, OMT/MaxSMT & Nonlinear Arithmetic
| Module | File | Responsibility |
| --- | --- | --- |
| **First-Class Theory of Arrays** | `src/arrays.zig` | Lazy CDCL(T) McCarthy Read-Over-Write (`select(store(a,i,v),j)`) + Extensionality over `EufSolver` (`QF_AX`, `QF_AUFLIA`, `QF_ABV`). |
| **Word-Level BV Opt & AIG SAT-Sweeping** | `src/bv_opt.zig` | Hashconsed word-level BV DAG (`WordBvOpt`) with exact `known_zero`/`known_one` + unsigned interval propagation, algebraic normalization, bit-width slicing, and 64-pattern simulation-guided **AIG SAT-sweeping (`proveAigUnsatSwept`)**. |
| **Optimization Modulo Theories (OMT / MaxSMT)** | `src/omt.zig` | Stratified Core-Guided Weighted MaxSMT (`MaxSmtOptimizer` — Fu-Malik / OLL with Totalizer networks) and exact single / lexicographic multi-objective `OmtOptimizer`. |
| **Nonlinear Arithmetic (`QF_NIA` / `QF_NRA`)** | `src/nia.zig` | Iterative HC4 interval tightening + McCormick convex-hull linearization + quadratic tangent-plane cuts + spatial Branch-and-Bound (`NiaSolver` & `NraSolver`). |

### Phase 5 — CaDiCaL-Grade SAT Inprocessing, Algebraic Datatypes (`QF_DT`) & Unified SMT Proof Pipeline
| Module | File | Responsibility |
| --- | --- | --- |
| **CaDiCaL-Grade SAT Inprocessing** | `src/inprocess.zig` | Bounded Variable Elimination (BVE) with `bve_stack` witness reconstruction, single-pass $O(V + M)$ Equivalent Literal Substitution (ELS), subsumption & SSR, clause vivification, and failed-literal probing + HBR. |
| **Algebraic Datatypes (`QF_DT`)** | `src/datatypes.zig` | Dedicated CDCL(T) inductive datatype theory over `EufSolver` for single & mutually recursive datatypes, constructors, selectors, testers, exhaustiveness, and occurs-check acyclicity. |
| **Proof Certificate Binary & Text I/O** | `src/proof_io.zig` | Binary (`LMPRF001`) and text (`LEMMA-PROOF-V1`) serializer, deserializer, and roundtrip bundle (`OwnedProofBundle`) for all proof certificates including unified `.smt` proofs. |

### Phase 6 — `QF_S`/`QF_SLIA` Strings & Regex, Craig Interpolation, IC3/PDR CHC & 64-Bit BV Local Search
| Module | File | Responsibility |
| --- | --- | --- |
| **Strings & Regular Expressions (`QF_S` / `QF_SLIA`)** | `src/strings.zig` | Word-equation solver (Levi unification + Parikh character-multiset invariants + Nelson–Oppen `str.len` <-> `LiaSolver` bridge), `str.++`/`str.len`/`str.substr`/`str.indexof`/`str.contains`/`str.prefixof`/`str.suffixof`/`str.replace`/`str.to_int`/`str.from_int`, hashconsed Brzozowski derivative regex engine (`re.++`, `re.union`, `re.inter`, `re.comp`, `re.*`, `re.+`, `re.opt`, `re.range`), and **Symbolic Brzozowski Concat-DFA State-Set Pruning**. |
| **Craig Interpolation** | `src/interpolant.zig` | Propositional **McMillan** & **Pudlák** RUP proof-trace interpolant builder (`computePropInterpolant`) and **LIA Farkas + Chvátal–Gomory** Craig interpolant synthesizer (`computeLiaInterpolant` + `verifyLiaInterpolant`). |
| **IC3/PDR Constrained Horn Clause (`CHC`) Engine** | `src/chc.zig` | Unbounded (`forall k >= 0`) loop & hardware safety invariant synthesizers: **`LiaPdr`** (rational-Simplex Dual Farkas multi-branch relational invariant synthesis, e.g. `verifyUnboundedRingMbarrierProtocol`) and **`PropPdr`** (incremental SAT/BV IC3 with `unsat_core` + MIC generalization, e.g. `verifyUnboundedTmemPhaseFlipProtocol`) — every synthesized invariant verified by `<700L` `ProofChecker`! |
| **64-Bit `QF_BV` Propagation-Based Local Search** | `src/bv_sls.zig` | Bitwuzla-style word-level DAG `BvSlsSolver` (`PropEngine`) with exact 5-step Newton–Raphson modular odd inverse, `@ctz` 2-adic power-of-two stride inverse, consistent/essential target propagation, and lazy AIG/CDCL bit-blasting hybrid fallback (`solveHybrid`) — **`117×–8,525×` faster** than bit-blasted CDCL on 64-bit SAT `QF_BV`! |

## Comparison vs Z3, Bitwuzla, and cvc5

| Feature / Metric | `lemma` | Z3 | Bitwuzla | cvc5 |
| --- | --- | --- | --- | --- |
| **Language & Dependencies** | Pure Zig `0.16.0`, **0 external deps** | ~600K LoC C++ | ~110K LoC C++ + GMP/CaDiCaL/SymFPU | ~450K LoC C++ + GMP/CaDiCaL/Poly/SymFPU |
| **Auditable Proof Kernel** | **624 lines** (`src/proof.zig < 700L`) | External checkers / large surface | External DRAT/Alethe checkers | External LFSC/Alethe checkers |
| **64-bit SAT `QF_BV` (MulAdd / TMA Stride)** | **`0.64 µs` (`8,525×`) / `3.29 µs` (`117×`)** via `BvSlsSolver` | Eager bit-blasting stalls on wide mul | `PropEngine` SLS + bit-blasting | Bit-blasting + intblasting |
| **`QF_SLIA` Parameterized Concat + Regex** | **`809 µs`** (1-pass Symbolic Concat-DFA pruning) | `seq` splits across integer bounds | Unsupported | Normal-form + derivative solver |
| **Unbounded `mbarrier`/Ring CHC (`forall k >= 0`)** | **`7.62 ms`** (`LiaPdr` Dual Farkas + `ProofChecker`) | Spacer CHC (no `<700L` checker) | Unsupported | Unsupported natively |
| **`QF_FP` AI Formats (`FP8 E4M3FN` / `BF16` 0-ULP)** | **Native (`168–957 µs` Alive2 prover)** | Generic `(FloatingPoint eb sb)` | `F16`–`F128` via SymFPU | `F16`–`F128` via SymFPU |
| **Exhaustive OOM Safety** | **`59/59` `checkAllAllocationFailures` verified** | Unchecked C++ OOM | Unchecked C++ OOM | Unchecked C++ OOM |

## Building, Testing & Benchmarking

Requires Zig `0.16.0` (zero external dependencies):

```bash
# Format check
zig fmt --check src/ bench/ build.zig build.zig.zon

# Full unit, integration, differential fuzzing, hardware F16 0-ULP, and exhaustive OOM tests (59/59)
zig build test --summary all
zig build test -Doptimize=ReleaseSafe --summary all

# Phase 1 – Phase 6 ReleaseFast microbenchmarks
zig build bench -Doptimize=ReleaseFast
```

See [`docs/benchmark-phase2.md`](docs/benchmark-phase2.md), [`docs/benchmark-phase3.md`](docs/benchmark-phase3.md), [`docs/benchmark-phase4.md`](docs/benchmark-phase4.md), [`docs/benchmark-phase5.md`](docs/benchmark-phase5.md), and [`docs/benchmark-phase6.md`](docs/benchmark-phase6.md) for measured `ReleaseFast` latencies and speedups.

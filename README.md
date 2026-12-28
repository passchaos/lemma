# `lemma`

A standalone, zero-dependency Zig 0.16.0 symbolic constraint, invariant-synthesis, and proof-producing CDCL(T) SMT solver library & standalone CLI (`zig-out/bin/lemma`).

`lemma` is built for deterministic, sub-microsecond to millisecond compiler & GPU schedule verification, word-level & bit-exact 0-ULP IEEE-754/`FP8`/`BF16`/`F16`/`F32`/`F64` rewrite rule proving, Z3-grade Model-Based Quantifier Instantiation (`MBQI`), CaDiCaL-grade SAT inprocessing, Theory of Strings & Regular Expressions (`QF_S`/`QF_SLIA`), Craig interpolation & unbounded IC3/PDR Constrained Horn Clause (`CHC`) safety synthesis, Bitwuzla-style 64-bit `QF_BV` Propagation-Based Local Search (`SLS`), Algebraic Datatypes (`QF_DT`), first-class Arrays (`QF_AX`/`QF_AUFLIA`/`QF_ABV`), Optimization Modulo Theories (OMT / MaxSMT), Sturm-CAD & interval-Newton nonlinear arithmetic (`QF_NIA`/`QF_NRA`), and unified end-to-end proof-producing SMT solving (serving `axiom`, `axial`, `forge`, `elen`, and `hetu`).

## Standalone CLI (`zig-out/bin/lemma`)

```bash
# Build standalone CLI binary -> zig-out/bin/lemma
zig build

# Solve SMT-LIB2 file or interactive stdin REPL
./zig-out/bin/lemma problem.smt2
./zig-out/bin/lemma --timeout-ms=5000 --portfolio=4 --stats problem.smt2

# Emit unified binary SMT proof certificate (LMPRF001) & verify with <700-line ProofChecker!
./zig-out/bin/lemma --emit-proof=out.lmprf unsat_query.smt2
./zig-out/bin/lemma --check-proof=out.lmprf   # prints "valid" (exit 0)
```

Supported incremental SMT-LIB2 commands include `(set-logic ...)`, `(set-option :produce-models / :produce-proofs / :produce-unsat-cores / :print-success)`, `(get-info ...)`, `(declare-sort ...)`, `(declare-datatype ...)` / `(declare-datatypes ...)`, `(declare-const ...)`, `(declare-fun ...)`, `(define-fun ...)`, `(define-fun-rec ...)` / `(define-funs-rec ...)`, `(assert ...)` (including `(! phi :named sym)`), `(push)` / `(pop)`, `(check-sat)`, `(check-sat-assuming (...))`, `(get-unsat-core)`, `(get-value (...))`, `(get-model)`, `(get-proof)`, `(minimize ...)` / `(maximize ...)` / `(assert-soft ...)` / `(get-objectives)`, `(echo ...)`, `(reset)` / `(reset-assertions)`, and `(exit)`.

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
| **Bit-Vector (`QF_BV`) Engine** | `src/bv.zig` | Fixed-width bit-vectors (`1..64` bits) with algebraic simplification, structurally hashconsed **AIG** with 1-level Boolean absorption/contradiction, 64-lane SIMD-in-a-register witness finder (`Aig.trySimSat64`), and lazy Tseitin bit-blasting into `SatSolver`. |
| **CDCL(T) + Nelson–Oppen Engine** | `src/smt.zig` | Unified SMT solver combining `SatSolver`, `EufSolver`, `StringSolver`, `DatatypeSolver`, `ArraySolver`, incremental `LiaSolver`, `BvBuilder`, `QuantEngine`, `MbqiEngine`, Nelson–Oppen equality/length sharing, and `buildProof()` unified SMT proof export. |
| **SMT-LIB2 Parser & Runner** | `src/smtlib.zig` | Full incremental SMT-LIB2 parser and command runner covering `UF`, `UFLIA`, `QF_UF`, `QF_LIA`, `QF_NRA` (`Real`), `QF_BV`, `QF_S`, `QF_SLIA`, `QF_DT`, `QF_UFDTLIA`, `QF_AX`, `QF_AUFLIA`, `QF_ABV`, `:named` minimal UNSAT cores, `define-fun`/`define-fun-rec`, `check-sat-assuming`, `get-value`, `get-model`, and `get-proof`. |

### Phase 3 — `QF_FP` IEEE-754 Theory, Alive2 0-ULP Prover, Quantifier E-Matching & Multi-Threaded Portfolio
| Module | File | Responsibility |
| --- | --- | --- |
| **IEEE-754 Floating-Point (`QF_FP`)** | `src/fp.zig` | Exact 0-ULP `SoftFloat` (`u128` RNE across `FP8 E4M3FN`, `BF16`, `F16`, `F32`, `F64`), `FpAbsVal` interval + NaN/Inf/signed-zero abstract domain (`53.7 ns/op`), word-level algebraic pruning & commutative canonicalization, and bit-exact AIG + `SatSolver` lowering. |
| **Alive2-Style 0-ULP Rewrite Prover** | `src/alive.zig` | Formal compiler rewrite verifier (`verifyUnary`, `verifyBinary`, `verifyTernary`) with word-level `SoftFloat` + 64-lane SIMD-in-a-register boundary counterexample synthesis (`20.5×`–`171,920×` faster than pure bit-blasting) and AIG tautology zero-SAT proofs. |
| **Quantifier E-Matching Engine** | `src/quant.zig` | Trigger-based E-matching instantiation over `EufSolver` congruence classes with `:pattern` triggers, automatic covering-trigger extraction, and bounded instantiation rounds. |
| **Multi-Threaded Portfolio & Cube-and-Conquer** | `src/portfolio.zig` | Zero-dep `std.Thread` parallel `PortfolioSolver` (diverse CDCL profiles + `SharedClauseBus` for unit & `LBD <= 2` glue clauses) and `CubeAndConquerSolver` (`2^k` disjoint cubes). |

### Phase 4 — First-Class Arrays, Word-Level BV Opt / AIG SAT-Sweeping, OMT/MaxSMT & Nonlinear Arithmetic
| Module | File | Responsibility |
| --- | --- | --- |
| **First-Class Theory of Arrays** | `src/arrays.zig` | Lazy CDCL(T) McCarthy Read-Over-Write (`select(store(a,i,v),j)`) + Extensionality over `EufSolver` (`QF_AX`, `QF_AUFLIA`, `QF_ABV`). |
| **Word-Level BV Opt & AIG SAT-Sweeping** | `src/bv_opt.zig` | Hashconsed word-level BV DAG (`WordBvOpt`) with exact `known_zero`/`known_one` + unsigned interval propagation, algebraic normalization, bit-width slicing, and 64-pattern simulation-guided **AIG SAT-sweeping (`proveAigUnsatSwept`)**. |
| **Optimization Modulo Theories (OMT / MaxSMT)** | `src/omt.zig` | Stratified Core-Guided Weighted MaxSMT (`MaxSmtOptimizer` — Fu-Malik / OLL with Totalizer networks) and exact single / lexicographic multi-objective `OmtOptimizer`. |
| **Nonlinear Arithmetic (`QF_NIA` / `QF_NRA`)** | `src/nia.zig` | Exact univariate **Sturm-CAD** root isolation & sample cell builder (`SturmCad`), quadratic parabola/discriminant & two-sided `sqrt`/negative-divisor HC4 contractors, damped coordinate-Newton root polishing, and McCormick + B&B (`NiaSolver` & `NraSolver`). |

### Phase 5 — CaDiCaL-Grade SAT Inprocessing, Algebraic Datatypes (`QF_DT`) & Unified SMT Proof Pipeline
| Module | File | Responsibility |
| --- | --- | --- |
| **CaDiCaL-Grade SAT Inprocessing** | `src/inprocess.zig` | Bounded Variable Elimination (BVE) with `bve_stack` witness reconstruction, single-pass $O(V + M)$ Equivalent Literal Substitution (ELS), subsumption & SSR, clause vivification, and failed-literal probing + HBR. |
| **Algebraic Datatypes (`QF_DT`)** | `src/datatypes.zig` | Dedicated CDCL(T) inductive datatype theory over `EufSolver` for single & mutually recursive datatypes, constructors, selectors, testers, exhaustiveness, and occurs-check acyclicity. |
| **Proof Certificate Binary & Text I/O** | `src/proof_io.zig` | Binary (`LMPRF001`) and text (`LEMMA-PROOF-V1`) serializer, deserializer, and roundtrip bundle (`OwnedProofBundle`) for all proof certificates including unified `.smt` proofs. |

### Phase 6 — `QF_S`/`QF_SLIA` Strings & Regex, Craig Interpolation, IC3/PDR CHC & 64-Bit BV Local Search
| Module | File | Responsibility |
| --- | --- | --- |
| **Strings & Regular Expressions (`QF_S` / `QF_SLIA`)** | `src/strings.zig` | Word-equation solver (Levi unification + Parikh character-multiset invariants + Nelson–Oppen `str.len` <-> `LiaSolver` bridge), `str.*` operations, hashconsed Brzozowski derivative regex engine, and **Symbolic Brzozowski Concat-DFA State-Set Pruning**. |
| **Craig Interpolation** | `src/interpolant.zig` | Propositional **McMillan** & **Pudlák** RUP proof-trace interpolant builder (`computePropInterpolant`) and **LIA Farkas + Chvátal–Gomory** Craig interpolant synthesizer (`computeLiaInterpolant` + `verifyLiaInterpolant`). |
| **IC3/PDR Constrained Horn Clause (`CHC`) Engine** | `src/chc.zig` | Unbounded (`forall k >= 0`) loop & hardware safety invariant synthesizers (`LiaPdr` & `PropPdr`) — every synthesized invariant verified by `<700L` `ProofChecker`! |
| **64-Bit `QF_BV` Propagation-Based Local Search** | `src/bv_sls.zig` | Bitwuzla-style word-level DAG `BvSlsSolver` (`PropEngine`) with 5-step Newton–Raphson odd inverse + `@ctz` 2-adic stride inverse (`130×–8,855×` faster than bit-blasted CDCL on 64-bit SAT `QF_BV`). |

### Phase 7 — Standalone `lemma` CLI, Z3-Grade MBQI, Word-Level `QF_FP` Acceleration & Sturm-CAD `QF_NRA`
| Module | File | Responsibility |
| --- | --- | --- |
| **Model-Based Quantifier Instantiation (`MBQI`)** | `src/mbqi.zig` | Ge & de Moura Z3-grade MBQI: congruence-sound finite EUF universe compression, piecewise & 1D affine `FuncInterp` model completion, O(1) ground-point fast screening + nested `SmtSolver` counterexample search, bi-directional lazy negative Skolemization, and genuine `SAT` model proofs (`59.9 µs` `UFLIA` `SAT` + `(get-model)`, `2.78 ms` `define-fun-rec fact(4)==24`). |
| **Standalone CLI Executable & Runner** | `src/cli.zig`, `src/cli_runner.zig` | Production `zig-out/bin/lemma` binary supporting batch `.smt2` files, streaming incremental stdin REPL, `--timeout-ms=N` cancellable watchdog, `--threads=N` / `--portfolio=N`, `--proof`, `--emit-proof=FILE`, `--check-proof=FILE`, `--stats`, and `--logic=LOGIC`. |

## Comparison vs Z3, Bitwuzla, and cvc5

| Feature / Metric | `lemma` | Z3 | Bitwuzla | cvc5 |
| --- | --- | --- | --- | --- |
| **Language & Dependencies** | Pure Zig `0.16.0`, **0 external deps** + standalone `lemma` CLI | ~600K LoC C++ | ~110K LoC C++ + GMP/CaDiCaL/SymFPU | ~450K LoC C++ + GMP/CaDiCaL/Poly/SymFPU |
| **Auditable Proof Kernel** | **624 lines** (`src/proof.zig < 700L`) + `--check-proof` CLI | External checkers / large surface | External DRAT/Alethe checkers | External LFSC/Alethe checkers |
| **Quantifiers (`E-Matching` + `MBQI`)** | **Trigger E-matching (`13 µs`) + Full MBQI (`SAT` piecewise/affine models `59.9 µs` + `define-fun-rec`)** | E-matching + MBQI | Quantified BV only | E-matching + CEGQI + FMF |
| **`QF_FP` Word-Level + 0-ULP (`FP8`..`F64`)** | **`53.7 ns` `FpAbsVal`, `0.04–0.30 µs` CEX (`9,722×`–`171,920×`), `137.9 µs` 64-bit `F64` $2^{64}$ proof** | Generic `(FloatingPoint eb sb)` bit-blasting | `F16`–`F128` via SymFPU | `F16`–`F128` via SymFPU |
| **64-bit SAT `QF_BV` (MulAdd / TMA Stride)** | **`0.65 µs` (`8,855×`) / `3.36 µs` (`130×`)** via `BvSlsSolver` | Eager bit-blasting stalls on wide mul | `PropEngine` SLS + bit-blasting | Bit-blasting + intblasting |
| **`QF_SLIA` Parameterized Concat + Regex** | **`816 µs`** (1-pass Symbolic Concat-DFA pruning) | `seq` splits across integer bounds | Unsupported | Normal-form + derivative solver |
| **`QF_NRA` Polynomials & Real Roots** | **`1.75 µs` `SturmCad` cubic isolation / `5.60 µs` circle-line `UNSAT`** | `nlsat` CAD | Unsupported | `libpoly` CAD + ICP |
| **Unbounded `mbarrier`/Ring CHC (`forall k >= 0`)** | **`7.67 ms`** (`LiaPdr` Dual Farkas + `ProofChecker`) | Spacer CHC (no `<700L` checker) | Unsupported | Unsupported natively |
| **Exhaustive OOM Safety** | **`65/65` `checkAllAllocationFailures` verified** | Unchecked C++ OOM | Unchecked C++ OOM | Unchecked C++ OOM |

## Building, Testing & Benchmarking

Requires Zig `0.16.0` (zero external dependencies):

```bash
# Format check
zig fmt --check src/ bench/ build.zig build.zig.zon

# Build standalone CLI -> zig-out/bin/lemma
zig build

# Full unit, integration, CLI subprocess, F16/F64 0-ULP, and exhaustive OOM tests (65/65)
zig build test --summary all
zig build test -Doptimize=ReleaseSafe --summary all

# Phase 1 – Phase 7 ReleaseFast microbenchmarks
zig build bench -Doptimize=ReleaseFast
```

See [`docs/benchmark-phase2.md`](docs/benchmark-phase2.md), [`docs/benchmark-phase3.md`](docs/benchmark-phase3.md), [`docs/benchmark-phase4.md`](docs/benchmark-phase4.md), [`docs/benchmark-phase5.md`](docs/benchmark-phase5.md), [`docs/benchmark-phase6.md`](docs/benchmark-phase6.md), and [`docs/benchmark-phase7.md`](docs/benchmark-phase7.md) for measured `ReleaseFast` latencies and speedups.

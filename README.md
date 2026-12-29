# `lemma`

A standalone, zero-dependency Zig 0.16.0 symbolic constraint, invariant-synthesis, and proof-producing CDCL(T) SMT solver library, standalone CLI (`zig-out/bin/lemma`), and zero-overhead C99 ABI library (`zig-out/lib/liblemma.a`, `zig-out/lib/liblemma.so`, `zig-out/include/lemma.h`, `v0.9.0`).

`lemma` is built for deterministic, sub-microsecond to millisecond compiler & GPU schedule verification, word-level 64/128-bit `QF_BV` propagation & local search, bit-exact 0-ULP IEEE-754/`FP8`/`BF16`/`F16`/`F32`/`F64` rewrite rule proving, Z3-grade Model-Based Quantifier Instantiation (`MBQI`), multivariate `NLSAT` Cylindrical Algebraic Decomposition (`QF_NRA`/`QF_NIA`), CaDiCaL-grade SAT inprocessing, Theory of Strings & Regular Expressions (`QF_S`/`QF_SLIA`), Craig interpolation & unbounded IC3/PDR Constrained Horn Clause (`CHC`) safety synthesis, Algebraic Datatypes (`QF_DT`), first-class Arrays & 64-bit Pointer-Offset Memory (`QF_AX`/`QF_AUFLIA`/`QF_ABV` + `as const`), Core-Guided `RC2` Weighted MaxSAT & Optimization Modulo Theories (OMT), Proof-Producing Gomory/Hermite Cutting-Plane `QF_LIA`, and parallel proof-producing SMT solving with binary (`LMPRF005`), text (`LEMMA-PROOF-V5`), and standard Carcara/SMT-LIB `Alethe` proof export (serving `axiom`, `axial`, `forge`, `elen`, and `hetu`, plus C/C++/Python/Rust/MLIR/LLVM via `liblemma`).

## Standalone CLI (`zig-out/bin/lemma`) & C99 ABI (`liblemma`)

```bash
# Build CLI + C99 static/shared libraries -> zig-out/bin/lemma, zig-out/lib/liblemma.{a,so}, zig-out/include/lemma.h
zig build

# Solve SMT-LIB2 file or interactive stdin REPL
./zig-out/bin/lemma problem.smt2
./zig-out/bin/lemma --timeout-ms=5000 --portfolio=4 --stats problem.smt2

# Emit binary (LMPRF005) or standard Carcara-compatible Alethe S-expression proofs & verify with <700L ProofChecker!
./zig-out/bin/lemma --emit-proof=out.lmprf unsat_query.smt2
./zig-out/bin/lemma --check-proof=out.lmprf                              # prints "valid" (exit 0)
./zig-out/bin/lemma --portfolio=4 --proof-format=alethe --emit-proof=out.alethe unsat_query.smt2
./zig-out/bin/lemma --check-proof=out.alethe                             # prints "valid" (exit 0)
```

```c
/* Embed from C99 / C++ / Python ctypes / MLIR / LLVM with zero runtime dependencies */
#include "lemma.h"

LemmaContext *ctx = lemma_new();
const char *out = lemma_eval_smtlib(ctx, "(declare-const x Int)(assert (= (* 2 x) 1))(check-sat)");
/* out -> "unsat\n", lemma_last_status(ctx) == LEMMA_UNSAT */
const uint8_t *proof = NULL;
size_t proof_len = 0;
lemma_emit_proof(ctx, LEMMA_PROOF_LMPRF, &proof, &proof_len);
int valid = lemma_check_proof(proof, proof_len); /* 1 == verified by 624-line ProofChecker! */
lemma_free(ctx);
```

Supported incremental SMT-LIB2 commands include `(set-logic ...)`, `(set-option :produce-models / :produce-proofs / :produce-unsat-cores / :proof-format / :print-success)`, `(get-info ...)`, `(declare-sort ...)`, `(declare-datatype ...)` / `(declare-datatypes ...)`, `(declare-const ...)`, `(declare-fun ...)`, `(define-fun ...)`, `(define-fun-rec ...)` / `(define-funs-rec ...)`, `(assert ...)` (including `(! phi :named sym)`), `(push)` / `(pop)`, `(check-sat)`, `(check-sat-assuming (...))`, `(get-unsat-core)`, `(get-value (...))`, `(get-model)`, `(get-proof)`, `(minimize ...)` / `(maximize ...)` / `(assert-soft ... :weight W)` / `(get-objectives)`, `(echo ...)`, `(reset)` / `(reset-assertions)`, and `(exit)`.

## Architecture & Modules

### Phase 1 — Symbolic Analysis, Presburger LIA, 0-1 ILP & Compiler Verification
| Module | File | Responsibility |
| --- | --- | --- |
| **Symbolic Expression Arena** | `src/expr.zig` | Flat hashconsed arena (`ExprId: u32`, `VarId: u32`, `ExprArena`) with canonical sorted affine sums, `add`/`sub`/`mul`/`floordiv`/`mod`/`min`/`max`/`select`, comparisons, boolean connectives, and deterministic `simplify()`. |
| **Interval + Modular Analyzer** | `src/analyzer.zig` | Halide/TVM-grade signed 128-bit `Interval { lo, hi }` + `Modular { rem, mod }` (`mod == 0` = exact constant), CRT `meet`, scoped `pushScope`/`popScope`, symbolic bound cancellation (`d * floordiv(E, d) <= E`), and infallible **zero-allocation hot queries** (`canProve`, `canProveZero`, `canProveBounds`, `canProveAligned`). |
| **Presburger / LIA & LRA Solver** | `src/lia.zig` | Exact rational (`i128`/`i256`) Dutertre–de Moura Simplex (`solve` & polynomial-time `solveRational`) + **Phase 9 two-sided Gomory fractional cuts, `snapToExtremeVertex`, Hermite multi-equation Diophantine GCD elimination, proof-producing bound tightening & subtree Branch-and-Cut** (`143.2×` speedup vs pure B&B) returning exact witnesses on `sat` and `ProofChecker`-verified `ProofCertificate`s on `unsat`. |
| **Exact 0-1 ILP Solver** | `src/ilp.zig` | Branch-and-Bound with fixpoint 0-1 propagation and exact `i128` dual-certified LP relaxation bounds + reduced-cost fixing, including `solveEgraphDagExtraction` and `solveSpmdSharding`. |
| **Trusted Proof Checker** | `src/proof.zig` | Self-contained **624-line** (`< 700`-line hard limit) stdlib-only trusted kernel (`ProofChecker.verify` / `verifyChecked`) independently verifying Farkas, Chvátal–Gomory, Branch-and-Bound Presburger, interval/modular, EUF congruence, DRAT/RUP SAT, and **combined Nelson–Oppen CDCL(T) `.smt` proof certificates**. |
| **Compiler Verification Helpers** | `src/compiler.zig` | `verifyTmaAndVectorAlignment`, `verifyMbarrierProtocol` (catching Blackwell G73 `.noinc` deadlocks), and proof-carrying `verifyViewInjectivity`. |

### Phase 2 — Modern High-Performance CDCL(T) SMT Core
| Module | File | Responsibility |
| --- | --- | --- |
| **CDCL SAT Core** | `src/sat.zig` | Flat SoA 2-Watched-Literal SAT engine with blocking literals, inline binary-clause fast path, EVSIDS binary max-heap + phase saving + CaDiCaL target/best rephasing, 1-UIP conflict analysis + recursive clause minimization, tiered LBD clause DB, Glucose EMA + Luby restarts, incremental `push`/`pop` & assumptions, `unsat_core` extraction, BVE model reconstruction, RUP-guarded parallel clause import, and DRAT/RUP + unified SMT proof logging. |
| **EUF Theory Solver** | `src/euf.zig` | Incremental backtrackable union-by-size Congruence Closure with **Nieuwenhuis–Oliveras O(log N) LCA proof forest** for minimal conflict explanations, eager theory propagation, and `ProofChecker` congruence certificate export. |
| **Bit-Vector (`QF_BV`) Engine** | `src/bv.zig` | Fixed-width bit-vectors (`1..64` bits) with algebraic simplification, zero-allocation `base + offset (mod 2^w)` pointer-offset canonicalization, structurally hashconsed **AIG** with 1-level Boolean absorption/contradiction, 64-lane SIMD-in-a-register witness finder (`Aig.trySimSat64`), and lazy Tseitin bit-blasting into `SatSolver`. |
| **CDCL(T) + Nelson–Oppen Engine** | `src/smt.zig` | Unified SMT solver combining `SatSolver`, `EufSolver`, `StringSolver`, `DatatypeSolver`, `ArraySolver`, incremental `LiaSolver` (with backward cone-of-influence proof conflict minimization), `BvBuilder`, `QuantEngine`, `MbqiEngine`, Nelson–Oppen equality/length sharing, and `buildProof()` unified SMT proof export. |
| **SMT-LIB2 Parser & Runner** | `src/smtlib.zig` | Full incremental SMT-LIB2 parser and command runner covering `UF`, `UFLIA`, `QF_UF`, `QF_LIA`, `QF_NRA` (`Real`), `QF_BV` (up to **128-bit** `(_ BitVec 128)`), `QF_S`, `QF_SLIA`, `QF_DT`, `QF_UFDTLIA`, `QF_AX`, `QF_AUFLIA`, `QF_ABV` (`((as const (Array ...)) val)`), `:named` minimal UNSAT cores, `define-fun`/`define-fun-rec`, `check-sat-assuming`, `get-value`, `get-model`, `get-objectives`, and `get-proof` (`lmprf` / `text` / `alethe`). |

### Phase 3 — `QF_FP` IEEE-754 Theory, Alive2 0-ULP Prover, Quantifier E-Matching & Multi-Threaded Portfolio
| Module | File | Responsibility |
| --- | --- | --- |
| **IEEE-754 Floating-Point (`QF_FP`)** | `src/fp.zig` | Exact 0-ULP `SoftFloat` (`u128` RNE across `FP8 E4M3FN`, `BF16`, `F16`, `F32`, `F64`), `FpAbsVal` interval + NaN/Inf/signed-zero abstract domain (`54 ns/op`), word-level algebraic pruning & commutative canonicalization, and bit-exact AIG + `SatSolver` lowering. |
| **Alive2-Style 0-ULP Rewrite Prover** | `src/alive.zig` | Formal compiler rewrite verifier (`verifyUnary`, `verifyBinary`, `verifyTernary`) with word-level `SoftFloat` + 64-lane SIMD-in-a-register boundary counterexample synthesis (`20.5×`–`196,286×` faster than pure bit-blasting) and AIG tautology zero-SAT proofs. |
| **Quantifier E-Matching Engine** | `src/quant.zig` | Trigger-based E-matching instantiation over `EufSolver` congruence classes with `:pattern` triggers, automatic covering-trigger extraction, and bounded instantiation rounds. |
| **Multi-Threaded Portfolio & Cube-and-Conquer** | `src/portfolio.zig` | Zero-dep `std.Thread` parallel `PortfolioSolver` (`solve` & proof-producing `solveWithProof` with RUP-guarded `SharedClauseBus`) and `CubeAndConquerSolver` (`2^k` disjoint cubes). |

### Phase 4 — First-Class Arrays, Word-Level BV Opt / AIG SAT-Sweeping, OMT/MaxSMT & Nonlinear Arithmetic
| Module | File | Responsibility |
| --- | --- | --- |
| **First-Class Theory of Arrays** | `src/arrays.zig` | Lazy + Store-Forwarding CDCL(T) McCarthy Read-Over-Write (`select(store(a,i,v),j)`), `((as const (Array ...)) val)` constant-initialized arrays, 64-bit pointer-offset RoW2 bypassing, and Extensionality over `EufSolver` (`QF_AX`, `QF_AUFLIA`, `QF_ABV`). |
| **Word-Level BV Opt & AIG SAT-Sweeping** | `src/bv_opt.zig` | Hashconsed word-level BV DAG (`WordBvOpt`) with exact `known_zero`/`known_one` + unsigned interval propagation, algebraic normalization, bit-width slicing, and 64-pattern simulation-guided **AIG SAT-sweeping (`proveAigUnsatSwept`)**. |
| **Core-Guided `RC2` MaxSAT & OMT** | `src/omt.zig` | Stratified UNSAT-Core-Guided **`RC2` Weighted MaxSMT** (`MaxSmtOptimizer` with lazy `TotNode` Totalizer trees, core trimming, exhaustion & hardening — **`56.4×` faster** than linear search) and exact single / lexicographic multi-objective `OmtOptimizer` with automatic pseudo-Boolean `ite` & bounded-domain `RC2` compilation. |
| **Nonlinear Arithmetic (`QF_NIA` / `QF_NRA`)** | `src/nia.zig` | Exact univariate **Sturm-CAD** root isolation & sample cell builder (`SturmCad`), quadratic parabola/discriminant & two-sided `sqrt`/negative-divisor HC4 contractors, `NlsatSolver` delegation, and McCormick + B&B (`NiaSolver` & `NraSolver`). |

### Phase 5 — CaDiCaL-Grade SAT Inprocessing, Algebraic Datatypes (`QF_DT`) & Unified SMT Proof Pipeline
| Module | File | Responsibility |
| --- | --- | --- |
| **CaDiCaL-Grade SAT Inprocessing** | `src/inprocess.zig` | Bounded Variable Elimination (BVE) with `bve_stack` witness reconstruction, single-pass $O(V + M)$ Equivalent Literal Substitution (ELS), subsumption & SSR, clause vivification, and failed-literal probing + HBR. |
| **Algebraic Datatypes (`QF_DT`)** | `src/datatypes.zig` | Dedicated CDCL(T) inductive datatype theory over `EufSolver` for single & mutually recursive datatypes, constructors, selectors, testers, exhaustiveness, and occurs-check acyclicity. |
| **Proof Certificate Binary, Text & Alethe I/O** | `src/proof_io.zig` | Binary (`LMPRF005`), text (`LEMMA-PROOF-V5`), and Carcara/SMT-LIB **Alethe** (`(assume ...)` / `(step ... :rule rup | la_generic | eq_congruent ...)`) serializer, deserializer, and roundtrip bundle (`OwnedProofBundle`). |

### Phase 6 — `QF_S`/`QF_SLIA` Strings & Regex, Craig Interpolation, IC3/PDR CHC & 64-Bit BV Local Search
| Module | File | Responsibility |
| --- | --- | --- |
| **Strings & Regular Expressions (`QF_S` / `QF_SLIA`)** | `src/strings.zig` | Word-equation solver (Levi unification + Parikh character-multiset invariants + Nelson–Oppen `str.len` <-> `LiaSolver` bridge), `str.*` operations, hashconsed Brzozowski derivative regex engine, and **Symbolic Brzozowski Concat-DFA State-Set Pruning**. |
| **Craig Interpolation** | `src/interpolant.zig` | Propositional **McMillan** & **Pudlák** RUP proof-trace interpolant builder (`computePropInterpolant`) and **LIA Farkas + Chvátal–Gomory** Craig interpolant synthesizer (`computeLiaInterpolant` + `verifyLiaInterpolant`). |
| **IC3/PDR Constrained Horn Clause (`CHC`) Engine** | `src/chc.zig` | Unbounded (`forall k >= 0`) loop & hardware safety invariant synthesizers (`LiaPdr` & `PropPdr`) — every synthesized invariant verified by `<700L` `ProofChecker`! |
| **64-Bit `QF_BV` Propagation-Based Local Search** | `src/bv_sls.zig` | Bitwuzla-style word-level DAG `BvSlsSolver` (`PropEngine`) with 5-step Newton–Raphson odd inverse + `@ctz` 2-adic stride inverse (`107×–9,044×` faster than bit-blasted CDCL on 64-bit SAT `QF_BV`). |

### Phase 7 — Standalone `lemma` CLI, Z3-Grade MBQI, Word-Level `QF_FP` Acceleration & Sturm-CAD `QF_NRA`
| Module | File | Responsibility |
| --- | --- | --- |
| **Model-Based Quantifier Instantiation (`MBQI`)** | `src/mbqi.zig` | Ge & de Moura Z3-grade MBQI: congruence-sound finite EUF universe compression, piecewise & 1D affine `FuncInterp` model completion, O(1) ground-point fast screening + nested `SmtSolver` counterexample search, bi-directional lazy negative Skolemization, and genuine `SAT` model proofs (`45.3 µs` `UFLIA` `SAT` + `(get-model)`). |
| **Standalone CLI Executable & Runner** | `src/cli.zig`, `src/cli_runner.zig` | Production `zig-out/bin/lemma` (`0.9.0`) binary supporting batch `.smt2` files, streaming incremental stdin REPL, `--timeout-ms=N` cancellable watchdog, `--threads=N` / `--portfolio=N`, `--proof`, `--proof-format=alethe|lmprf|text`, `--emit-proof=FILE`, `--check-proof=FILE`, `--stats`, and `--logic=LOGIC`. |

### Phase 8 — 64/128-Bit Word-Level `QF_BV` Propagation, Multivariate `NLSAT` CAD & Parallel Proofs + `Alethe`
| Module | File | Responsibility |
| --- | --- | --- |
| **64/128-Bit Word-Level `QF_BV` Solver** | `src/bv_prop.zig` | Bitwuzla/Z3-class word-level `BvPropSolver` (`1..128` bits): `BvAbsVal` (`known_zero`/`known_one` + `[umin, umax]` + `[smin, smax]` mutual fixpoint), exact Niemetz–Preiner–Biere `Invertibility` (`modInverseOdd128` mod $2^{128}$ + 2-adic `@ctz` inverses), and conflict-driven word-level lemma learning (**`4,943×` faster** on 64-bit `UNSAT`, **`0.85 µs`** 128-bit `UNSAT`, **`2.62 µs`** 128-bit `SAT`). |
| **Multivariate `NLSAT` CAD Engine** | `src/nlsat.zig` | Sparse multivariate polynomial ring (`MultiPoly`), McCallum/Brown Bezout resultant & discriminant projection (`resultantInVar`, `discriminantInVar`, `projectMcCallum`), `SturmCad` real algebraic cell isolation, conflict-driven polynomial lemma learning over $x, y, z$, and Gauss–Newton irrational equality polishing (**`11.2×` faster** on near-tangent 2D `UNSAT`, **`7.2×` faster** on 3D sphere `UNSAT`, **`9.96 µs`** 3D `SAT`). |
| **Parallel Proof Portfolio & `Alethe` Export** | `src/portfolio.zig`, `src/proof_io.zig` | Zero-contention per-worker RUP proof logging with RUP-guarded `SharedClauseBus` import (`PortfolioSolver.solveWithProof`) and Carcara-compatible S-expression `Alethe` export/import (`--proof-format=alethe`, **`51.8 µs`** end-to-end `QF_UFLIA` solve + Alethe roundtrip + `ProofChecker`). |

### Phase 9 — Core-Guided `RC2` MaxSAT/OMT, Gomory/Hermite `QF_LIA`, `QF_ABV` Memory Model & C99 ABI `liblemma`
| Module | File | Responsibility |
| --- | --- | --- |
| **Core-Guided `RC2` MaxSAT & OMT** | `src/omt.zig`, `src/smtlib.zig` | Stratified UNSAT-core-guided `RC2` with lazy `TotNode` Totalizer bounds, exhaustion, hardening & `(ite ...)` pseudo-Boolean OMT compilation (**`23.1 µs`, `56.4×` faster** than linear search on compiler register spill). |
| **Gomory + Hermite Cutting-Plane `QF_LIA`** | `src/lia.zig`, `src/smt.zig` | Exact rational two-sided Gomory cuts + `snapToExtremeVertex` + Hermite multi-equation Diophantine GCD elimination + proof-producing bound propagation + subtree Branch-and-Cut + backward cone-of-influence conflict slicing (**`3.99 µs`, `143.2×` faster** than pure B&B including `<700L` `ProofChecker`). |
| **Zero-Overhead C99 ABI `liblemma`** | `src/c_abi.zig`, `include/lemma.h` | Zero-libc `liblemma.a` + statically-linked `liblemma.so` (`ldd -> statically linked`) C99 API (`lemma_new`, `lemma_free`, `lemma_reset`, `lemma_eval_smtlib`, `lemma_emit_proof`, `lemma_check_proof`, `lemma_version` — **`12.8 µs`** full FFI solve + `LMPRF005` emit + `ProofChecker`). |

## Comparison vs Z3, Bitwuzla, and cvc5

| Feature / Metric | `lemma` (`0.9.0`) | Z3 | Bitwuzla | cvc5 |
| --- | --- | --- | --- | --- |
| **Language, Deps & C99 Embedding** | Pure Zig `0.16.0`, **0 external deps**, CLI + zero-libc **`liblemma.{a,so}`** (`include/lemma.h`) | ~600K LoC C++ (`libz3.so` + `libstdc++`) | ~110K LoC C++ + GMP/CaDiCaL/SymFPU | ~450K LoC C++ + GMP/CaDiCaL/Poly/SymFPU |
| **Auditable Proof Kernel & Formats** | **624 lines** (`src/proof.zig < 700L`) + `LMPRF` + **Carcara `Alethe`** + C99 `lemma_check_proof` | Internal / Alethe (large surface) | DRAT / Alethe (external checkers) | LFSC / Alethe (`carcara` external) |
| **Core-Guided `RC2` MaxSAT / OMT** | **`23.1 µs` (`56.4×` vs linear) Stratified `RC2` + lazy Totalizers + `ite` PB OMT** | `z3::optimize` (`MaxRes` / `RC2`) | Unsupported | Unsupported natively |
| **Gomory + Hermite `QF_LIA` (+ ProofCheck)** | **`3.99 µs` (`143.2×` vs B&B) + `9.40 µs` 3D Chvátal polytope (proof-checked!)** | Gomory + Hermite + Cubes (heavy proof surface) | Unsupported | Simplex + cuts (`la_generic`) |
| **64/128-bit Word-Level `QF_BV` & `QF_ABV`** | **`0.85 µs` 128b `UNSAT`, `1.31 µs` (`4,943×`) 64b `UNSAT`, `173.9 µs` 64b `as const` + 8 stores** | Bit-blasting stalls on wide mul | `PropEngine` SLS + lazy arrays | Bit-blasting + arrays |
| **Multivariate `QF_NRA` (`NLSAT` CAD)** | **`27.0 µs` (`11.2×`) 2D CAD `UNSAT`, `1.34 ms` (`7.2×`) 3D sphere `UNSAT`, `9.96 µs` 3D `SAT`** | `nlsat` CAD | Unsupported | `libpoly` CAD + ICP |
| **`QF_FP` Word-Level + 0-ULP (`FP8`..`F64`)** | **`54 ns` `FpAbsVal`, `0.04–0.30 µs` CEX (`9,560×`–`180,483×`), `126.1 µs` 64-bit `F64` $2^{64}$ proof** | Generic `(FloatingPoint eb sb)` bit-blasting | `F16`–`F128` via SymFPU | `F16`–`F128` via SymFPU |
| **Exhaustive OOM Safety** | **`79/79` Zig tests + C99 static/shared tests (`checkAllAllocationFailures` verified)** | Unchecked C++ OOM | Unchecked C++ OOM | Unchecked C++ OOM |

## Building, Testing & Benchmarking

Requires Zig `0.16.0` (zero external dependencies):

```bash
# Format check
zig fmt --check src/ bench/ build.zig build.zig.zon

# Build standalone CLI + C99 static/shared libraries -> zig-out/{bin/lemma,lib/liblemma.a,lib/liblemma.so,include/lemma.h}
zig build

# Full unit, integration, CLI subprocess, C99 static/shared ABI, F16/F64 0-ULP, and exhaustive OOM tests (79/79 + C99)
zig build test --summary all
zig build test -Doptimize=ReleaseSafe --summary all

# Phase 1 – Phase 9 ReleaseFast microbenchmarks
zig build bench -Doptimize=ReleaseFast
```

See [`docs/benchmark-phase2.md`](docs/benchmark-phase2.md), [`docs/benchmark-phase3.md`](docs/benchmark-phase3.md), [`docs/benchmark-phase4.md`](docs/benchmark-phase4.md), [`docs/benchmark-phase5.md`](docs/benchmark-phase5.md), [`docs/benchmark-phase6.md`](docs/benchmark-phase6.md), [`docs/benchmark-phase7.md`](docs/benchmark-phase7.md), [`docs/benchmark-phase8.md`](docs/benchmark-phase8.md), and [`docs/benchmark-phase9.md`](docs/benchmark-phase9.md) for measured `ReleaseFast` latencies and speedups.

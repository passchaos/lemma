# `lemma` Phase 6 Benchmarks (`ReleaseFast`)

Measured with Zig `0.16.0` (`zig build bench -Doptimize=ReleaseFast`) on `aarch64-linux` (zero external dependencies, pure Zig stdlib).
(`z3` is not installed on this host, so benchmarks document reproducible `lemma` `ReleaseFast` latencies, direct Bit-Blasted CDCL vs Phase 6 `BvSlsSolver` speedups, and architectural comparisons against Z3, Bitwuzla, and cvc5.)

## 1. 64-Bit `QF_BV` Propagation-Based Local Search (`src/bv_sls.zig`) vs Bit-Blasted CDCL

Phase 6 introduces `BvSlsSolver` (`PropEngine`), a word-level DAG Propagation-Based Local Search solver modeled on Niemetz–Preiner–Biere / Bitwuzla invertibility conditions with exact 5-step Newton–Raphson modular odd inverse $\bmod\, 2^{64}$, 2-adic valuation `@ctz` inverse for power-of-two/even GPU tensor strides, consistent vs essential target-value back-propagation, and lazy AIG/CDCL bit-blasting fallback (`solveHybrid`).

| Benchmark | Iterations | Bit-Blasted CDCL (µs/op) | Phase 6 `BvSlsSolver` (µs/op) | Speedup |
| --- | ---: | ---: | ---: | ---: |
| `QF_BV` 64-bit SplitMix MulAdd Hash Inversion (`(x * 0xbf58476d1ce4e5b9) + 0x9e3779b97f4a7c15 == 0xdeadbeefcafebabe`) | 10,000 | 5,478.38 µs | **0.643 µs** (643 ns) | **`8,524.8×`** |
| `QF_BV` 64-bit TMA Tensor Strided Address Aliasing (`x != 0 /\ (x & 15) == 0 /\ x < 65536 /\ x * 192 + 128 == y * 64`) | 2,000 | 384.55 µs | **3.291 µs** | **`116.9×`** |

## 2. Theory of Strings & Regular Expressions (`QF_S` / `QF_SLIA`, `src/strings.zig` + `src/smtlib.zig`)

`StringSolver` combines exact Nelson–Oppen `str.len` synchronization with `LiaSolver`, Parikh character-multiset linear invariants (`x ++ "a" == "b" ++ x -> unsat` independent of length), hashconsed Brzozowski derivative regex evaluation (`RegLan` closed under `re.++`, `re.union`, `re.inter`, `re.comp`, `re.*`, `re.+`, `re.opt`, `re.range` with full $\Sigma^*$ DFA emptiness checking), **Symbolic Brzozowski Concat-DFA State-Set Pruning** across `str.++` chains containing symbolic `str.from_int(layer)` segments, and Levi position-level word-equation unification (`str.substr`, `str.indexof`, `str.contains`, `str.prefixof`, `str.suffixof`, `str.replace`, `str.to_int`, `str.from_int`).

| Benchmark | Iterations | Latency (µs/op) | Notes |
| --- | ---: | ---: | --- |
| `QF_S` Brzozowski DFA Language Emptiness (`s in a* /\ s in b+` UNSAT) | 2,000 | **9.85 µs** | Exact $\Sigma^*$ derivative-DFA reachability refutation (unbounded length) |
| `QF_S` Parikh Word Equation (`x ++ "a" == "b" ++ x` UNSAT) | 2,000 | **25.84 µs** | Immediate length-independent character-multiset refutation |
| `QF_SLIA` Safetensors Tensor-Name Regex Routing (`UNSAT` `gate_proj` + `SAT` `layer=12, q_proj`) | 500 | **809.05 µs** | Incremental `push`/`pop` + Symbolic Concat-DFA pruning eliminates 32-layer enumeration in 1 pass |

## 3. Craig Interpolation & Unbounded (`forall k >= 0`) IC3/PDR CHC Synthesis (`src/interpolant.zig` + `src/chc.zig`)

- **`interpolant.zig`**: Extracts propositional **McMillan** & **Pudlák** Craig interpolants from RUP refutation traces via backward unit-propagation resolution DAG reconstruction, and **LIA Farkas + Chvátal–Gomory** halfspace Craig interpolants (`A => I`, `I /\ B == UNSAT`, `vars(I) subseteq Shared`) verified by `<700L` `ProofChecker.verifyChecked`.
- **`chc.zig`**: Implements **`LiaPdr`** (unbounded linear-integer IC3/PDR with exact rational-Simplex Dual Farkas multi-branch relational invariant synthesis, discovering invariants like `pending_tx_bytes == 32768 * (prod - cons)` without `K`-unrolling!) and **`PropPdr`** (Bradley-style incremental SAT/BV IC3/PDR with `unsat_core` pre-shrinking + MIC literal dropping + RUP `ProofChecker` verification).

| Benchmark | Iterations | Latency (µs/op) | Verification |
| --- | ---: | ---: | --- |
| Propositional RUP McMillan Craig Interpolant (`computePropInterpolant`) | 2,000 | **3.84 µs** | RUP proof DAG extraction + hashconsed `ExprArena` interpolant |
| LIA Farkas + CG Craig Interpolant + `ProofChecker` (`computeLiaInterpolant` + `verifyLiaInterpolant`) | 1,000 | **15.25 µs** | All 3 Craig axioms + 2 independent `ProofChecker.verifyChecked` proofs |
| `LiaPdr` Unbounded (`forall k >= 0`) 4-Stage `32 KB` Blackwell `mbarrier` Ring Synthesis + `ProofChecker` | 200 | **7,620.98 µs** (7.62 ms) | Synthesizes relational invariant + machine-checks Initiation, Consecution & Safety in `ProofChecker` |
| `PropPdr` Unbounded Bit-Vector `mbarrier` XOR Phase-Bit Wraparound + RUP `ProofChecker` | 10 | **431.56 ms** | Bit-exact 4-stage slot + phase-bit inductive CNF invariant + RUP `ProofChecker` |

## 4. Architectural Comparison: `lemma` vs Z3, Bitwuzla, and cvc5

| Dimension | `lemma` (Zig 0.16, Zero-Dep) | Z3 (~600K LoC C++) | Bitwuzla (~110K LoC C++) | cvc5 (~450K LoC C++) |
| --- | --- | --- | --- | --- |
| **Dependencies & Footprint** | **0 external deps** (pure Zig stdlib, single embeddable module) | C++ runtime + optional GMP/MPFR | GMP / CaDiCaL / Kissat / SymFPU | GMP / CaDiCaL / Poly / SymFPU |
| **Trusted Proof Checker** | **624-line** self-contained `src/proof.zig` (`< 700L` budget) checking RUP, EUF, Farkas/CG/Presburger & Nelson–Oppen `.smt` | Large proof-hint surface (external Alethe/DRAT checkers required) | DRAT/Alethe external checkers |LFSC / Alethe (~10K+ LoC external checkers) |
| **64-Bit `QF_BV` Architecture** | **4-tier**: `WordBvOpt` (`1.0 µs`) + `BvSlsSolver` 2-adic Newton–Raphson `PropEngine` (`0.64 µs`, **`8,525×`**) + 64-lane `proveAigUnsatSwept` + CaDiCaL-grade BVE/SSR CDCL | Primarily word-level simplify + eager bit-blasting (stalls on wide nonlinear SAT multipliers) | Industry-leading `PropEngine` SLS + abstraction/bit-blasting | Bit-blasting + algebraic/intblasting |
| **`QF_S` / `QF_SLIA` Strings & Regex** | Brzozowski derivative DFA (`re.inter`/`re.comp`) + **Symbolic Concat-DFA pruning** + Parikh invariants + Levi unification + `LiaSolver` bridge | `seq` theory (derivative/automata + length splits; prone to integer-range enumeration loops) | Not supported (`BV`/`FP`/`Arrays`/`UF` focus) | Strong normal-form + Reynolds/Liang derivatives |
| **IEEE-754 `QF_FP` & AI Formats** | Native **`FP8 E4M3FN`**, **`BF16`**, `F16`, `F32`, `F64` + built-in **Alive2 0-ULP Prover** (`168–957 µs`) | Arbitrary `(FloatingPoint eb sb)` via slow generic bit-blasting | SymFPU + `PropEngine` (`F16`–`F128`) | SymFPU (`F16`–`F128`) |
| **CHC / Unbounded Loop Safety** | **`LiaPdr`** (Dual Farkas multi-branch relational invariants) + **`PropPdr`** (`unsat_core` + MIC) with every invariant verified by `ProofChecker` | **Spacer** (industrial CHC engine, no self-contained `<700L` proof checker) | Not supported | Not supported natively |
| **Memory & OOM Guarantees** | **Exhaustive `checkAllAllocationFailures`** across all **59/59** test suites (zero leaks, zero UB under arbitrary OOM) | Exceptions / `exit` on OOM | `abort` / exceptions on OOM | Exceptions on OOM |

## 5. Regression & Gate Summary (Phases 1–6)

- **Tests**: **`59/59`** pass in both `Debug` and `ReleaseSafe` (0 fail, 0 skip, 0 memory leaks), including dedicated exhaustive `std.testing.checkAllAllocationFailures` OOM suites across every Phase 1–6 module.
- **Trusted Kernel Audit**: `src/proof.zig` = **624 lines** (strictly under the `< 700`-line Phase 6 ceiling).

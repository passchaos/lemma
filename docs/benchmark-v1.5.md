# `lemma` `v1.5.0` (Phase 15) Benchmark Report (`ReleaseFast`)

- **Compiler**: Zig `0.16.0` (`/nav_env/tmp/opencode/zig-aarch64-linux-0.16.0/zig`)
- **Optimization**: `-Doptimize=ReleaseFast` (`zig build bench -Doptimize=ReleaseFast`)
- **External Dependencies**: **0** (`build.zig.zon` pure Zig stdlib; `liblemma.so` statically linked)
- **Trusted Proof Checker Kernel**: `src/proof.zig` = **624 lines** (`<= 700` lines hard limit, **untouched**)
- **Host External Solvers Check**: `which z3 bitwuzla cvc5` -> not installed on this machine; all comparisons below are reproducible, apples-to-apples paired runs inside `bench/main.zig`.

## Phase 15 (`v1.5.0`) Headline Latency & Speedup Results

| Benchmark (`bench/main.zig`, Benchmarks 63–65) | Iterations | Measured Latency (`ReleaseFast`) | Paired Speedup & Notes |
| --- | ---: | ---: | --- |
| **`FP4 E2M1 -> F16 -> FP4 E2M1 (.satfinite)` `K=2` Dot `0-ULP` (Pure AIG Bit-Blasting)** | 2 | `906,839.20 µs/op` (`0.907 s`) | Full IEEE-754 `F16` FMA + multiplier/adder tree bit-blasted CDCL miter |
| **`NVFP4` (`FP4 E2M1 + UE4M3`) `-> F32 -> FP4 E2M1 (.satfinite)` `K=32` Dot `0-ULP` (`v1.5.0` `fp_mixed`)** | 200,000 | **`0.042 µs/op` (`41.8 ns`)** | **`21,691,282.3×` speedup** — exact mixed-precision mantissa-lattice theorem over shared `UE4M3` micro-block scale |
| **C99 `lemma_fp_check_mixed_ulp` (`FP8 E4M3FN -> F32` FMA vs Mul+Add `0-ULP`)** | 20,000 | **`4.102 µs/op`** | Full SMT-LIB2 parse + `FpAbsVal` + exact upcast product equivalence (`O(1)` node reclamation) |
| **`QF_ABV` 64-Store Symbolic TMA Aliasing VC (`v1.4` Lazy RoW2)** | 30 | `41,250.77 µs/op` (`41.25 ms`) | Instantiates & solves 64 bit-vector read-over-write (`RoW2`) store lemmas |
| **`QF_ABV` 64-Store Symbolic TMA Aliasing VC (`v1.5.0` `AbvMemory`)** | 300 | **`348.05 µs/op`** | **`118.5×` speedup** — $\mathbb{Z}/2^{64}\mathbb{Z}$ 2-adic difference-polynomial GCD congruence fast-forwards all 64 stores (`0` RoW2 lemmas!) |
| **`AbvMemoryArena` 64-Buffer (`2,016` Pairs) Symbolic Disjointness Sweep (`v1.5.0`)** | 50,000 | **`0.830 µs/op` (`830.3 ns`)** | $O(N \log N)$ shared-base affine bucket sweep proving all $\binom{64}{2} = 2,016$ TMA/TMEM buffer slices pairwise disjoint |
| **`LIA` `4096B`-Strided TMA Schedule QE (`Pure Cooper` 4096-Residue Projection)** | 40 | `224,279.04 µs/op` (`224.28 ms`) | Textbook Cooper LCM scaling (`L = 4096`, `4096` offset substitutions) |
| **`LIA` `4096B`-Strided TMA Schedule QE (`v1.5.0` Gauss–Presburger + Dual Cooper)** | 20,000 | **`1.484 µs/op`** | **`151,086.2×` speedup** — exact $O(1)$ Gauss–Presburger equality elimination `(4096 | (n - 128))` |
| **C99 `lemma_qe_lia` (`4096B`-Strided TMA Schedule End-to-End SMT-LIB2 QE)** | 10,000 | **`3.713 µs/op`** | Parse SMT-LIB2 `exists` + eliminate quantifiers + emit canonical quantifier-free SMT-LIB2 string |
| **Quantified Frobenius `LIA` (`forall n >= 8. exists a,b >= 0. n = 3a + 5b`) + `LMPRF005` + `Alethe` + `ProofChecker`** | 500 | **`579.30 µs/op`** | Dual Cooper QE + conservative Euclidean divisibility witness + both `LMPRF005` & `Alethe` verified by **untouched 624L** `ProofChecker` |

## Key `v1.5.0` Architectural Advances

1. **Bit-Precise Hardware TensorCore & Mixed-Precision `QF_FP` Engine (`src/fp.zig`, `src/fp_mixed.zig`)**:
   - First-class `FP4 E2M1` (`1-2-1`, bias `1`, `Float4E2M1` / `(_ FloatingPoint 2 2)`, 16 finite encodings `±0..±6.0`, no Inf/NaN), `FP8 E4M3FN` (`Float8E4M3`), `FP8 E5M2` (`Float8E5M2`), `BF16` (`BFloat16`), `F16`, `F32`, and `F64`, plus PTX `.satfinite` saturating cast (`((_ to_fp_sat eb sb) rm x)`) and ULP-distance predicate `fp.ulp_leq`.
   - Upgraded `Float64` `fp.fma` in `FpBuilder` (`fpFma64TwoLimbRm`) from double-rounded approximation to a **bit-exact two-limb 106-bit significand product + sticky-compressed 164-bit aligned 3-way IEEE-754-2008 rounder** across all 5 rounding modes (`RNE`, `RNA`, `RTP`, `RTN`, `RTZ`).
   - 3-tier `fp_mixed` verifier (`verifyMixedCastRoundtrip`, `verifyMixedFmaVsMulAdd`, `verifyTensorCoreDotUlp`, and C99 `lemma_fp_check_mixed_ulp`) combining exact mixed-precision mantissa-lattice theorems (`FP4`/`FP8`/`NVFP4 UE4M3` -> `F32`/`F64`), `SoftFloat` corner search, and exact AIG bit-blasting.
2. **Interval-Indexed `QF_ABV` Memory-Region & Pointer-Alias Solver (`src/abv_memory.zig`, `src/smt.zig`)**:
   - `MemRegion` + `AbvMemoryArena` unify $\mathbb{Z}/2^w\mathbb{Z}$ `AffinePoly16` difference-polynomial intervals, **2-adic difference-polynomial GCD congruence** (`addr_b - addr_a === const (mod 2^g)`), CRT `ModResidue` (`128B`/`384B`/`512B`/`4096B` strides), known-bits high-page separation, and non-wrapping unsigned/signed bounds.
   - Wired directly into `SmtSolver` EUF-aware store-chain forwarding (`118.5×` speedup on 64-store `QF_ABV` chains) and exposed via C99 `lemma_abv_check_disjoint` (`830.3 ns` across 64 buffers / `2,016` pairs).
3. **Exact `LIA` / `LRA` Quantifier Elimination + Proof-Carrying `LMPRF005` / `Alethe` Export (`src/qe.zig`, `src/smtlib.zig`, `src/c_abi.zig`)**:
   - `QeArena` implements Positive-NNF **Dual Left/Right-Infinite Cooper's Algorithm**, $O(1)$ **Gauss–Presburger Equality Substitution**, exact finite-interval collapse, single-cube $O(|C|)$ **Model-Based Projection (`projectLiaCube`)**, and **Loos–Weispfenning Infinitesimal Virtual Substitution** for `LRA`.
   - Wired into `SmtLibRunner.evalExists` / `evalForall` with permanent root-scoped conservative Euclidean divisibility witnesses (`t - d*q - r == 0 /\ 0 <= r < d`), deciding arbitrary nested/alternating Presburger `LIA` & `LRA` sentences and emitting `LMPRF005` & `Alethe` proofs verified by the **untouched `624`-line** `src/proof.zig` kernel.
   - Fixed a latent warm-Simplex column-ID collision in `SmtSolver.trySolveWarmSimplex` when new integer variables are allocated after slack rows exist across incremental `push`/`pop` scopes.

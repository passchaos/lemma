# `lemma` Phase 9 Benchmark Report (`ReleaseFast`)

Command:
```bash
zig build bench -Doptimize=ReleaseFast
```

Target: `aarch64-linux` (Zig `0.16.0`, zero external dependencies, `src/proof.zig` = **624 lines** `< 700`).
Note: `z3` is not installed on this host (`which z3` -> not found), so benchmarks measure direct head-to-head speedups against linear-search OMT/MaxSMT and pure Branch-and-Bound `QF_LIA`, plus end-to-end 64-bit `QF_ABV` memory-model and zero-overhead C99 ABI `liblemma` proof-checked roundtrip latencies.

## Phase 9 Headline Latency & Speedup Results

| Benchmark | Iterations | Latency (`ReleaseFast`) | Speedup / Notes |
| --- | ---: | ---: | --- |
| **MaxSMT Compiler RegAlloc 10-Range Spill (Linear Search)** | 50 | `1,305.21 µs/op` | Iterative linear cost-decrement (`sum(w_i * p_i) <= best - 1`) |
| **MaxSMT Compiler RegAlloc 10-Range Spill (Stratified `RC2`)** | 50 | **`23.12 µs/op`** | **`56.4×` speedup** via weight stratification + lazy `IncrementalTotalizer` + hardening |
| **OMT Compiler Tile Penalty `(minimize (+ (ite ...) ...))` (Linear Search)** | 40 | `1,131.41 µs/op` | Model-improving LIA linear search |
| **OMT Compiler Tile Penalty `(minimize (+ (ite ...) ...))` (Core-Guided `RC2`)** | 40 | **`322.99 µs/op`** | **`3.5×` speedup** via automatic pseudo-Boolean `ite` decomposition into `RC2` |
| **`QF_LIA` Polyhedral Bank-Stride Parity (Pure Branch-and-Bound)** | 25 | `571.57 µs/op` | Individual rows have `gcd == 1` (`x + y - 2k = 1 /\ x + y - 4q = 0`), forcing diagonal B&B |
| **`QF_LIA` Polyhedral Bank-Stride Parity (Gomory + Hermite + `ProofChecker`)** | 2,000 | **`3.99 µs/op`** | **`143.2×` speedup** (includes `< 700`-line `ProofChecker.verifyChecked` on every op!) |
| **`QF_LIA` 3D Chvátal–Gomory Fractional Polytope (+ `ProofChecker`)** | 2,000 | **`9.40 µs/op`** | LP optimum `(0.5, 0.5, 0.5)`, integer hull empty — proved + checked in microseconds |
| **`QF_ABV` 64-bit `((as const ...))` + 8 Pointer-Offset Stores** | 1,000 | **`173.91 µs/op`** | Zero-blasted 64-bit `bvadd(rsp, k)` offset distinctness + word-level RoW2 forwarding |
| **C99 ABI `liblemma` (`lemma_eval_smtlib` + `LMPRF005` Emit + `ProofChecker`)** | 2,000 | **`12.76 µs/op`** | Full C99 FFI reset + SMT-LIB2 solve + binary proof emit + stateless `lemma_check_proof` |

## Key Phase 9 Algorithmic & Systems Advances

1. **Core-Guided Weighted MaxSAT & OMT (`RC2` in `src/omt.zig` + `src/smtlib.zig`)**:
   - Upgraded `MaxSmtOptimizer` to full **Ignatiev–Morgado–Marques-Silva Stratified `RC2`** with **Lazy Incremental Totalizer Trees (`TotNode` + `ensureTotBound`)** materializing unary sum clauses only up to the active cardinality bound `k + 1` (eliminating upfront $O(m^2)$ CNF blowup), reverse-order core trimming, `exhaustCore` level-0 bound tightening, and upper-bound hardening (`lower_bound + w_i > best_ub`).
   - Added automatic pseudo-Boolean `(ite cond K_true K_false)` and bounded-domain unary order-encoding compilation in `OmtOptimizer.tryOptimizeViaRc2`, accelerating `(assert-soft ... :weight W)`, `(minimize ...)`, `(maximize ...)`, and `(get-objectives)` in `SmtLibRunner`.
2. **Proof-Producing Gomory Cutting Planes, Hermite Equality GCD & Branch-and-Cut `QF_LIA` (`src/lia.zig` + `src/smt.zig`)**:
   - Added `SimplexTableau.snapToExtremeVertex` (pivoting free non-basic variables into the basis and pushing interior bounded non-basic variables to integer vertices), two-sided `+row`/`-row` Chvátal–Gomory cut selection (`tryGomoryCut`), proof-producing integer bound propagation (`tightenVarBoundsWithProof`), multi-equation Hermite Diophantine GCD elimination (`deriveEqualityGcdCuts`), and depth-bounded subtree Branch-and-Cut — every step emitting exact `farkas_combine` + `cg_round` certificates verified by the untouched **624-line** `src/proof.zig` kernel.
   - Added backward cone-of-influence proof slicing (`collectPresburgerIndices` in `src/smt.zig`) so speculative cutting planes and bound tightenings never pollute minimal CDCL(T) theory conflict clauses.
3. **`QF_ABV` Array-BV Memory Model (`src/arrays.zig`, `src/bv.zig`, `src/smt.zig`, `src/smtlib.zig`)**:
   - Added SMT-LIB2 constant-initialized arrays `((as const (Array Index Elem)) val)`, word-level store-chain RoW1/RoW2 forwarding (`store_by_term` / `const_by_term`), and zero-allocation affine `base + offset (mod 2^w)` tracking on `BvVal` so 64-bit pointer-offset stores (`store(m, rsp + 4*k, v_k)`) resolve `bvEq` in $O(1)$ with zero bit-blasted adders.
4. **Zero-Overhead C99 ABI Static & Shared Library (`src/c_abi.zig`, `include/lemma.h`, `build.zig`)**:
   - Produces zero-libc `zig-out/lib/liblemma.a`, statically-linked zero-`.so`-dependency `zig-out/lib/liblemma.so` (`ldd -> statically linked`), and `zig-out/include/lemma.h` exporting `lemma_version`, `lemma_new`, `lemma_new_with_proofs`, `lemma_free`, `lemma_reset`, `lemma_set_threads`, `lemma_eval_smtlib`, `lemma_eval_smtlib_len`, `lemma_last_status`, `lemma_last_output`, `lemma_last_error`, `lemma_emit_proof` (`LMPRF005` / `TEXT` / `Alethe`), and stateless `< 700L` `lemma_check_proof`.

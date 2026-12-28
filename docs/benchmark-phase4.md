# `lemma` Phase 4 Benchmarks (`ReleaseFast`)

Measured with Zig `0.16.0` (`zig build bench -Doptimize=ReleaseFast`) on `aarch64-linux` (zero external dependencies, pure Zig stdlib).
(`z3` is not installed on this host, so benchmarks document reproducible `lemma` `ReleaseFast` latencies and direct before/after Phase 2 -> Phase 4 speedups.)

## 1. Bit-Vector Word-Level Optimization & Structural AIG SAT-Sweeping (Before vs After!)

| Benchmark | Iterations | Latency (µs/op) | Speedup vs Raw 32-bit |
| --- | ---: | ---: | ---: |
| 32-bit Hacker's Delight `(x^y) + 2*(x&y) == x+y` (**Raw Baseline**) | 50 | **3,696.3 µs** | `1.0×` |
| 32-bit Hacker's Delight (**Phase 4 Structural AIG SAT-Sweeping**, no algebraic shortcut!) | 200 | **602.4 µs** | **`6.1×`** |
| 64-bit Hacker's Delight across $2^{128}$ inputs (**Phase 4 Structural AIG SAT-Sweeping**) | 100 | **1,405.8 µs** | **`2.6×` faster than raw 32-bit!** |
| 64-bit Hacker's Delight across $2^{128}$ inputs (**Phase 4 `WordBvOpt` Word-Level Opt**) | 10,000 | **1.022 µs** | **`3,618×`** |

## 2. First-Class Theory of Arrays (`QF_AX`, `QF_AUFLIA`, `QF_ABV`)

| Benchmark | Iterations | Latency (µs/op) | Notes |
| --- | ---: | ---: | --- |
| `QF_AX` Read-Over-Write (`select(store(store(a,i,v),j,w),i) == v`) | 2,000 | **6.05 µs** | **`2.2×` faster** than Phase 3 generic E-matching (`13.3 µs`) |
| `QF_AX` Extensionality disjoint write commutativity | 1,000 | **12.95 µs** | Lazy Skolem witness `k` proving `store(store(a,i,v),j,w) == store(store(a,j,w),i,v)` |
| `QF_ABV` BV-indexed `(Array (_ BitVec 8) (_ BitVec 16))` memory proof | 1,000 | **38.10 µs** | Lazy EUF <-> `QF_BV` equality sharing across bit-vector addresses & payloads |
| `QF_AUFLIA` GPU even/odd stride non-aliasing (`2*tid` vs `2*tid + 1`) | 1,000 | **353.21 µs** | Combined Arrays + EUF + Nelson-Oppen LIA |

## 3. Optimization Modulo Theories (`OMT` & Core-Guided Weighted `MaxSMT`)

| Benchmark | Iterations | Latency (µs/op) | Notes |
| --- | ---: | ---: | --- |
| Weighted `MaxSMT` (Stratified Core-Guided OLL + Totalizer) | 2,000 | **6.44 µs** | 4-var / 2-reg clique register-allocation spill minimization (exact cost = `6`) |
| Lexicographic 2-Objective `OMT` (`QF_LIA`, SMT-LIB2 `minimize` + `maximize`) | 500 | **46.37 µs** | Full SMT-LIB2 parse + exponential probing + binary-search tightening + `(get-objectives)` |

## 4. Nonlinear Arithmetic (`QF_NIA` & `QF_NRA` — HC4 Intervals + McCormick Envelopes + Spatial B&B)

| Benchmark | Iterations | Latency (µs/op) | Notes |
| --- | ---: | ---: | --- |
| `QF_NRA` Cauchy-Schwarz continuous UNSAT (`x^2 + y^2 <= 1, x + y >= 2`) | 5,000 | **0.332 µs** | Sub-microsecond continuous interval tightening refutation |
| `QF_NIA` AM-GM nonlinear integer UNSAT (`x + y <= 19, x * y >= 100`) | 500 | **145.62 µs** | Exact McCormick linearization + spatial B&B over `LiaSolver` |
| `QF_NIA` Blackwell 227 KB SMEM tile optimization (`4*tm*tn <= 232448`, `32\|tm`, `32\|tn`) | 200 | **18,230.3 µs** | Exact global optimum `(256, 224)` = `57,344` (`229,376 B <= 232,448 B`) |

## Regression Check (Phases 1–3 in Same `ReleaseFast` Run)

- **Phase 1**: `verifyMbarrierProtocol` `0.50 µs`, `Analyzer` `1.70 µs`, `LiaSolver + ProofChecker` `4.96 µs`, `verifyTmaAndVectorAlignment` `17.5 µs`, `IlpSolver` DAG `29.3 µs` / SPMD `912 µs`.
- **Phase 2**: `QF_BV` BF16 `0.60 µs`, `EufSolver` `3.70 µs`, `SatSolver` PHP(5,4) `13.8 µs` (`31.9 µs` with RUP `ProofChecker`), SMT-LIB2 `QF_LIA` `27.6 µs`, `QF_UFLIA` `340 µs`.
- **Phase 3**: Alive2 `BF16` `x+(-0.0)===x` `286 µs`, `F16` `297 µs`, `F32` Axiom G32 `944 µs`, `F64` Axiom G32 `4.65 ms`, `F16` Axiom G42 `184 µs`, Quantifier E-Matching `10.1–13.3 µs`, `PHP(8,7)` 4T Portfolio `1.44×` / 4T Cube-and-Conquer **`2.93×`** speedup.
- **Test & OOM Coverage**: **`45/45`** tests pass in both `Debug` and `ReleaseSafe` (0 fail, 0 skip, 0 leaks), including dedicated exhaustive `std.testing.checkAllAllocationFailures` tests for every Phase 1, 2, 3, and 4 module.

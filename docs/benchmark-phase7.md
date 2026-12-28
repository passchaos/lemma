# `lemma` Phase 7 Benchmark Report (`ReleaseFast`)

Command:
```bash
zig build bench -Doptimize=ReleaseFast
```

Target: `aarch64-linux` (Zig `0.16.0`, zero external dependencies, `src/proof.zig` = **624 lines** `< 700`).
Note: `z3` is not installed on this host (`which z3` -> not found), so benchmarks measure direct head-to-head Phase 3 / Phase 6 baselines vs Phase 7 word-level / MBQI / Sturm-CAD / CLI engines.

## Phase 7 Headline Latency & Speedup Results

| Benchmark | Iterations | Latency (`ReleaseFast`) | Speedup / Notes |
| --- | ---: | ---: | --- |
| **`QF_FP` `FpAbsVal` `Elen` `f64` FMA bounds + NaN-freedom** | 200,000 | **`0.054 µs/op` (`53.7 ns`)** | Zero-allocation IEEE-754 interval + 9-class special-value abstract domain |
| **`QF_FP` `F64` Axiom G32 `min(a,b)` bug (Phase 3 Bit-Blast CDCL)** | 20 | `2,916.45 µs/op` | Full 64-bit bit-blasted CDCL |
| **`QF_FP` `F64` Axiom G32 `min(a,b)` bug (Phase 7 Custom AIG 64-Lane Sim)** | 2,000 | **`137.65 µs/op`** | **`20.5×` speedup** on unannotated custom AIG closures |
| **`QF_FP` `F64` Axiom G32 `min(a,b)` bug (Phase 7 `SoftFloat` + Sim)** | 2,000 | **`0.300 µs/op` (`300 ns`)** | **`9,721.7×` speedup** via 0-ULP `SoftFloat` boundary screening |
| **`QF_FP` `F32` `fma(a,b,+0.0) === a*b` (Phase 6 Bit-Blast CDCL)** | 5 | `41,168.43 µs/op` | 32-bit FMA + Mul miter (`7,147.4 µs` after Phase 7 1-level AIG absorption = **`5.8×`**) |
| **`QF_FP` `F32` `fma(a,b,+0.0) === a*b` (Phase 7 Custom AIG 64-Lane Sim)** | 500 | **`1,546.16 µs/op`** | **`26.6×` speedup** on unannotated custom AIG closures |
| **`QF_FP` `F32` `fma(a,b,+0.0) === a*b` (Phase 7 `SoftFloat` + Sim)** | 500 | **`0.042 µs/op` (`41.6 ns`)** | **`171,920×` speedup** vs bit-blasted CDCL |
| **`QF_FP` `F64` `x + (-0.0) === x` across all $2^{64}$ inputs** | 5,000 | **`137.86 µs/op`** | Full 64-bit `F64` 0-ULP proof (`7.3×` faster via 1-level AIG Boolean absorption + word-level identity pruning) |
| **`Alive2` `BF16` `x + (-0.0) === x` / `x * 1.0 === x` 0-ULP Proof** | 200 / 50 | **`79.62 µs` / `79.15 µs`** | **`3.9×`–`12×` faster** than Phase 3 (`311.8 µs` / `957 µs`) |
| **`MBQI` Triggerless `UFLIA` Piecewise `SAT` + `(get-model)`** | 500 | **`59.87 µs/op`** | Synthesizes `(define-fun f ((x!0 Int)) Int (ite (= x!0 0) 1 10))` & proves `SAT` |
| **`MBQI` Recursive `(define-fun-rec fact ...)` `fact(4) == 24` (`UNSAT`)** | 200 | **`2,779.68 µs/op` (`2.78 ms`)** | Exact piecewise-linear `FuncInterp` multiplication + small-witness counterexample instantiation |
| **`QF_NRA` `SturmCad` Cubic Exact Root Isolation (3 real roots)** | 20,000 | **`1.754 µs/op`** | Sturm sign-variation bisection + Newton–Raphson to `< 1e-13` |
| **`QF_NRA` SMT-LIB2 `x^2 + y^2 == 1 /\ x + y >= 2` (`UNSAT`)** | 2,000 | **`5.596 µs/op`** | Parabola/discriminant + two-sided `sqrt` HC4 root pruning in `0` splits |
| **CLI `:named` Minimal Theory UNSAT Core (`(get-unsat-core)`)** | 2,000 | **`8.598 µs/op`** | Assumption-guided CDCL(T) `analyzeFinal` minimal theory core |

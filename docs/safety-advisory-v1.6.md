# Safety Correction Advisory: Retraction of Blanket Outward-Soundness Claims in `lemma v1.6.0` (`QF_NRA_TRANS`)

**Date**: 2026-12-30  
**Affected Published Release**: `lemma v1.6.0` (commit `2dd1b6c`, `src/transcendental.zig` SHA-256 `56ba7fded15e2331c093a52ce502369bb1e3fb01ef35c548a05ad075ec2a152f`) and pre-release `v1.7.0` draft (`af18915c3779964e550298c1f875e4245a7bb8ad`)  
**Fixed In**: `lemma v1.7.0` (reworked release candidate)

---

## 1. Summary & Retraction

Independent mathematical and parent verification against published `lemma v1.6.0` (`2dd1b6c`) identified five concrete outward-enclosure and domain-definedness defects in `src/transcendental.zig`. Because an enclosure solver is sound only if $\forall x \in X,\; f(x) \in F(X)$ wherever $f$ is defined, **all blanket claims in `v1.6.0` documentation that `RealInterval` / `TransSolver` are `"100% sound outward"` are formally retracted.**

Callers verifying transcendental bounds (`QF_NRA_TRANS`), `SiLU` deep-negative tails, subnormal `exp` values, negative odd integer powers, or expressions containing partial-domain functions (`log`, `sqrt`, `rsqrt`) MUST upgrade to `lemma v1.7.0`.

---

## 2. Affected Paths, Root Causes & Verified Counterexamples (`v1.6.0` -> `v1.7.0`)

1. **`SiLU` Derivative Deep-Negative Tail (`evalUnaryDeriv(.silu)` / `encloseUnaryDeriv(.silu)` for `x < -40`)**
   - **Affected APIs**: `TransSolver.solve`, `TransSolver.encloseBound`, `SmtLibRunner` (`QF_NRA_TRANS` / `OMT_TRANS` MVT difference factoring `silu(x) - silu(y)`).
   - **Root Cause (`v1.6.0`)**: A shortcut returned `[-floatTrueMin(f64), 0.0]` (`[-4.94e-324, 0]`) for `x < -40.0`. In reality, $\mathrm{SiLU}'(-41) \approx -6.2515 \times 10^{-17}$, which is `~10^{307}` subnormal ULPs more negative than `-floatTrueMin(f64)`.
   - **Counterexample**: `SiLU(-41) - SiLU(-42) + 1e-20 < 0` is mathematically **SAT** ($\mathrm{SiLU}(-41) - \mathrm{SiLU}(-42) \approx -3.993017625270159 \times 10^{-17} < -10^{-20}$), yet `v1.6.0` returned **false `UNSAT`**.
   - **`v1.7.0` Fix**: Replaced the shortcut with the log-shifted negative tail $\mathrm{SiLU}'(x) = \frac{e^{2x} - e^{x + \ln(-1 - x)}}{(1 + e^x)^2}$ for $-760 \le x < -40$ (and `[-floatTrueMin(f64), 0.0]` only for $x < -760$), enclosing $\mathrm{SiLU}(-41) - \mathrm{SiLU}(-42)$ in $[-3.993017625270166\times 10^{-17},\, -3.993017625270151\times 10^{-17}]$ and returning `SAT`.

2. **`SiLU` Point Evaluation Deep-Negative Subnormal Tail (`RealInterval.siluPoint` for `x in [-760, -745]`)**
   - **Affected APIs**: `RealInterval.silu`, `TaylorModel1D`, `TaylorModelND`, `TransSolver`.
   - **Root Cause (`v1.6.0`)**: `siluPoint` cut off to `[-floatTrueMin(f64), 0.0]` for `x < -745.0`, forgetting the $|x| \approx 746$ factor in $x \cdot \sigma(x)$.
   - **Counterexample**: $\mathrm{SiLU}(-746) \approx -7.745604678988079 \times 10^{-322}$, outside `[-4.94e-324, 0.0]`.
   - **`v1.7.0` Fix**: Lowered cutoff to `x < -760.0` and evaluates the log-shifted tail $-\frac{e^{x + \ln(-x)}}{1 + e^x}$ for $-760 \le x \le -40$ (`mul(exact(x), sigmoidPoint(x))` for $x > -40$), enclosing $\mathrm{SiLU}(-746)$ in $[-7.7568\times 10^{-322},\, -7.6580\times 10^{-322}]$.

3. **Subnormal Underflow Rounding in `RealInterval.expPoint` (`x in [-745, -708]`)**
   - **Affected APIs**: `RealInterval.exp`, `RealInterval.sigmoid`, `RealInterval.silu`, `TransSolver`.
   - **Root Cause (`v1.6.0`)**: `std.math.ldexp(val, k_int)` rounds to nearest-even when entering the IEEE-754 binary64 subnormal range (`|scaled| < floatMin(f64)`), losing the 1-ULP subnormal quantization error.
   - **Counterexample**: $\exp(-740) \approx 4.188739880048049 \times 10^{-322}$ returned a false singleton `[4.199557989927084e-322, 4.199557989927084e-322]` strictly above the true value.
   - **`v1.7.0` Fix**: Uses bit-exact directed-rounding `ldexpPosDown` / `ldexpPosUp` across both normal and subnormal exponent ranges, enclosing $\exp(-740)$ in `[4.150151e-322, 4.199558e-322]`.

4. **Negative Base Odd Integer Powers (`RealInterval.powNat(n)` for odd `n >= 3`, `a.lo < 0`)**
   - **Affected APIs**: `RealInterval.powNat`, `TaylorModel1D`, `TaylorModelND`.
   - **Root Cause (`v1.6.0`)**: `powPos(val, n, round_up)` applied `mulUp(|val|, ...)` on negative endpoints with `round_up = false`, rounding magnitude *away* from zero on *both* `lo` and `hi` (or inward on `lo` when `mulDown` was selected).
   - **Counterexample**: `RealInterval.exact(-0.1).powNat(3)` returned singleton `[-0.001, -0.001]` (`-0.1` in binary64 is `-0.10000000000000000555...`, whose exact cube is `-0.0010000000000000001665... < -0.001`).
   - **`v1.7.0` Fix**: Evaluates odd powers at `a.lo` and `a.hi` via full outward interval multiplication `powPointInterval(a.lo, k)` / `powPointInterval(a.hi, k)`, enclosing `(-0.1)^3` in `[-0.0010000000000000005, -0.0010000000000000000]`.

5. **Partial-Domain Algebraic Cancellation, Non-Positive `log` Intervals & Concrete-Point Definedness (`mkBinary`, `RealInterval.log`, `TransSolver.solve`, `encloseBound`)**
   - **Affected APIs**: `RealInterval.log`, `TransSolver.mkBinary`, `TransSolver.solve`, `TransSolver.encloseBound`, `SmtLibRunner` (`QF_NRA_TRANS` / `OMT_TRANS`).
   - **Root Cause (`v1.6.0` / draft `v1.7.0`)**: (a) Rewrites `A - A -> 0`, `(A + B) - B -> A`, and `A / A -> 1` fired without checking `isTotalEverywhere`; (b) `RealInterval.log` returned `[-inf, -inf]` instead of `empty_set` when `a.lo < 0 and a.hi == 0.0`; (c) `TransSolver.solve` returned `.sat` when `all_clauses_true` held without running `checkConcretePoint` with subtree definedness (`isSubtreeDefinedAtPoint`), allowing `0.0 * log(x) == 0` on `[-1, 0]` or `0.0 * (1/x) == 0` at midpoint `x = 0.0`; and (d) `verifyAndEncloseBound` treated `enc.empty` on a feasible box (`log(x)` on `[-2, -1]`) as vacuously proved.
   - **`v1.7.0` Fix**: `RealInterval.log` returns `empty_set` for all `a.hi <= 0.0`; all algebraic cancellations require `isTotalEverywhere`; `TransSolver.solve` and `TransSolver.optimize` require `checkConcretePoint` with full `isSubtreeTotallyDefinedOnBox` verification across all clause subexpressions and `required_defined_nodes` (including `let`-bound partial terms); and `verifyAndEncloseBound` requires `isSubtreeTotallyDefinedOnBox` on every feasible sub-box, distinguishing infeasible constraints (`proved = true`) from partially or totally undefined target expressions on feasible domains (`proved = false`).

---

## 3. Additional Pre-Release `v1.7.0` Draft Fixes Included Before Release

- **Tri-State `OMT_TRANS` (`OptStatus = enum { sat, unsat, unknown }`)**: `TransSolver.optimize` and `(set-logic OMT_TRANS)` return `sat` **only** when a concrete feasible witness point is point-interval verified (`evalNodePoint` finite & non-empty objective), `unsat` **only** when every branch is refuted with zero unresolved boxes, and `unknown` whenever constant/subdivision boxes remain unresolved or objective evaluation is empty/non-finite.
- **Unconditional Assertion Replay in `SmtLibRunner`**: Assertions are recorded regardless of `:produce-proofs` or whether `nra_solver.vars.len == 0`, supporting `true`/`false`, `not`, `and`, `or`, `=>`, `:named`, `let`, `define-fun`, `push`/`pop`, and `check-sat-assuming`.
- **`TaylorModelND.variable(&domains, var_idx)` for `var_idx >= 6`**: Falls back soundly to `TaylorModelND.constant(domains, domains[var_idx])` (`[-inf, +inf]` if out-of-bounds) instead of silently returning `0`.

---

## 4. Verified Scope & Remaining Limitations (`v1.7.0`)

- **Floating-Point Domain Scope**: `RealInterval` operates over IEEE-754 `binary64` intervals with directed outward rounding (`addDown`/`addUp`, `mulDown`/`mulUp`, `divDown`/`divUp`, `sqrtDown`/`sqrtUp`) across finite reals and `[-inf, +inf]` overflow saturation. Near-boundary queries narrower than the binary64 Taylor/Cody–Waite enclosure width (e.g., constant `exp(0.1) > 1.1051709180756475` at `+1.405e-16` margin) conservatively return `unknown` rather than arbitrary-precision `sat`/`unsat`.
- **Dimension Cap**: Quadratic `TaylorModelND` tracks up to `max_dim = 6` active variables per expression; subgraphs with `>= 7` active variables fall back soundly to outward-rounded interval / HC4 evaluation.
- **Proof Certificates**: `624`-line `src/proof.zig` verifies propositional DRAT/RUP, EUF congruence, and integer Farkas/Presburger certificates; it does **not** certify `QF_NRA_TRANS` / `OMT_TRANS` floating-point enclosures (`--proof` / `get-proof` returns `error.ProofUnavailable`).

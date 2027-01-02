# Lemma v1.10.0: exact reasoning and paired CPU benchmarks

## Measurement provenance

The timing tables below are the retained v1.10.0 **v1** measurements. The v2,
v3, v4, v5 and v6 reseals repair optimization scope ownership, solve isolation, assumption
handling, model retention, pure model inspection and proof decoding. These tables
are **not** new v2/v3/v4/v5/v6 measurements. Both original raw runs are preserved; no
optimization-repair or model-inspection speedup is claimed.

## Method

- Pure Zig 0.16.0, native AArch64 Linux, `ReleaseSafe`; **zero GPU runs**.
- These are **same-build feature ablations**, not timings of a separately built
  v1.9.0 binary. In particular, the array baseline disables the entire
  `BvSimplifier`, including older functionality; it does not isolate only the
  v1.10 changes.
- One untimed warmup per variant, followed by five alternating paired rounds.
  Arithmetic means are reported. Setup, parsing, solving, validation and cleanup
  are included; proof production is tested separately, not timed here.
- An operation is one complete transaction: one query for A and the 2D case,
  two queries for the 4D case, or sixteen push/pop probes for C.
- SMT statuses must match the known answer. Direct integer SAT models are checked
  against every exact rational constraint and for integrality. UNKNOWN is
  coverage-only and never grounds a speedup claim.
- This was a heavily loaded shared host, without exclusive CPU reservation.
  The pinned run used CPU 2, chosen once before timing as the least busy allowed
  CPU in a 0.5-second sample; even that sample was **81.6% busy**. Affinity does not
  remove contention. The unpinned run below records the substantial variance.
  These small measurements are illustrative, not confidence intervals.

## Affinity-pinned results

All durations are microseconds per complete operation. Ratio is baseline/new;
ratios below one are slowdowns.

| Workload | Baseline µs/op | v1.10 µs/op | Baseline/new |
| --- | ---: | ---: | ---: |
| A: 64-bit two-bank SMEM, affine cancellation, nested byte slices and EUF | 3,684,715.124 | 5,472.605 | **673.302×** |
| B: 2D positive irrational circle/product intersection | 695.843 | 3,241.825 | **0.215×** |
| B: 4D hypersphere/barrier, UNSAT then SAT across pop | 5,250.093 | 39,760.509 | **0.132×** |
| C: QF_LIRA register budget, sixteen occupancy probes | 44,103.650 | 44,035.774 | **1.002×** |
| C: direct bounded integer knapsack, sixteen probes | 8,382.566 | 6,981.939 | **1.201×** |
| C: three-variable parity plus irrelevant bounds, sixteen probes | 24,258,989.968 | 2,420.101 | **coverage-only** |

Interpretation:

- A demonstrates the intended advantage over the bit-blasting ablation on this
  affine/byte-slice/array VC. It is **not** a 673× v1.9-to-v1.10 release claim.
- Exact certification costs time: the two B workloads are about **4.66×** and
  **7.57× slower** respectively. The disabled baseline retains the older
  binary64/Krawczyk fallback and therefore has a weaker certification contract.
- The SMT-level C occupancy result is essentially a tie; no meaningful speedup
  should be inferred from 1.002×.
- The bounded-knapsack run reports **zero GMI cuts**. Its improvement is not
  evidence of GMI-cut acceleration; integer FBBT and incremental solving handle
  that workload.
- For parity, the baseline returns UNKNOWN on **8/16** queries under the same
  sixteen-root-round / 1,024-node limits. The new engine solves **16/16**, with
  **eight reported GMI cuts** across the UNSAT probes. This is a coverage
  improvement; no speedup ratio is claimed against incomplete work.

## Unpinned shared-host run

The same executable, scripts and pairing produced the following independent
run immediately before the pinned measurement. Keep these results visible
rather than selecting only favorable timings.

| Workload | Baseline µs/op | v1.10 µs/op | Baseline/new |
| --- | ---: | ---: | ---: |
| A: two-bank SMEM / affine / bytes / EUF | 3,916,058.090 | 7,875.721 | 497.232× |
| B: 2D circle/product | 791.712 | 9,597.096 | 0.082× |
| B: 4D hypersphere/barrier | 17,843.818 | 154,881.486 | 0.115× |
| C: SMT occupancy probes | 55,699.489 | 47,060.771 | 1.184× |
| C: bounded integer knapsack | 10,792.555 | 6,128.957 | 1.761× |
| C: parity plus irrelevant bounds | 40,796,634.278 | 3,962.419 | coverage-only |

Parity again has eight baseline UNKNOWNs, none for the new engine, and eight
new GMI cuts. The variability precludes strong claims about small C differences.

## What is compared

- A toggles `SmtLibRunner.enable_bv_simplify` on the identical formula.
- B toggles `enable_exact_cad`. Production defaults to the exact path; the
  disabled setting exists for this ablation and retains weaker legacy checks.
- SMT C toggles `enable_inc_gmi_bnb` and `SmtSolver.enable_exact_gmi_bnb`.
- Direct C compares `solveMixedInteger(mask, 16, 1024)` with
  `solveMixedIntegerIncremental(mask, .{})`. Both retain the same public base
  and push/pop queries. The new engine additionally performs integer FBBT,
  strengthened GMI, warm-basis search and conflict-support extraction.

The scripts, budgets, validation and lifecycle are in `bench/v110.zig`;
`bench/main.zig --v110` dispatches this suite.

## Correctness and limits

- The v6 inspection repair prevents known constructor tags with missing fields
  from collapsing distinct datatype EUF representatives. Regressions include
  nested Wrap/Pair and List/Either values, Int/Bool UF results, MaxSMT winners,
  equal representatives, fully expanded/nullary constructors, identity-preserving
  formatting, and exhaustive immutable query OOM handling. Structural equality
  requires complete constructor fields; tag-only values keep their identities.
- The v5 inspection repair adds the 2ef7 datatype tester/tag counterexamples,
  theory-prefixed UF/macro/constructor/selector names, and chainable IEEE FP
  predicates. It preserves const model access and verifies inspection OOM
  immutability. The audit's separate legacy string aliases, array cycle/map
  behavior, and old array/Boolean-EUF limitations remain outside this repair.
- The v4 model-inspection suite reproduces the b92b Int/UF/Bool/BV counterexamples,
  checks mixed retained witnesses before and after compound queries, and verifies
  solver/model fingerprints even through every injected inspection allocation
  failure. A const `SmtSolver.ModelReader` owns only caller scratch; recursive
  evaluation does not lower terms or call mutating solver APIs. Arithmetic is
  exact for Int/Real/BV; unsupported interpretations fail closed. Existing
  transcendental and irrational display values remain approximate, not new
  exact certifications. Positive push/pop invalidates results in every engine.
- MaxSMT's public `u64` penalty saturates at `u64::max`: penalties above that cap
  are not ordered. Saturation cannot justify RC2 hardening or an exact-sum upper
  bound. Exact integer OMT avoids the capped RC2 fast path when its total weight
  could overflow. Regressions cover duplicates, independent forced violations,
  the direct linear-search API and mixed lexicographic objectives.
- Pre-existing mixed transcendental/soft optimization can return UNKNOWN;
  QF_FP with `assert-soft` does not run the runner's FP-refinement loop. These
  combinations are not newly certified by the model-inspection repair.
- The v3 regression suite includes all six exact v2 audit counterexamples,
  sequential solves with and without user scopes, mixed MaxSMT/lexicographic OMT,
  named/temporary assumptions, clean UNSAT cores, Bool/Int/8-bit/128-bit winning
  models, model invalidation and direct Zig API repeated solves. Exhaustive OOM
  tests cover scope rollback, model transfer, optimizer results and core ownership.
  Final fresh-cache/CLI counts and independent oracle results are recorded in
  the sealed validation artifacts. Explicit empty Alethe premises are rejected;
  omission remains valid for propositional RUP.
- Historically, the v2 reseal's fresh-cache Debug and ReleaseSafe `zig build test --summary all`
  each passed **165/165**, with zero failures or leaks, including exhaustive
  allocation-failure suites. The final CLI also passed six optimization-scope
  regressions, five valid proof replays and **60/60** malformed-proof rejections.
- `tools/oracle_v110.zig` and the independent stdlib Python `Fraction` checker
  perform **564** checks: 96 Sylvester-determinant/resultant comparisons, four
  algebraic-witness checks, 192 BV/array cases, 112 polynomial feasibility cases,
  and 160 integer/mixed-integer cases. The final run has **zero false SAT,
  zero false UNSAT, zero UNKNOWN** in this finite suite.
- The additional 937-case primitive-boundary gate produces its own report and
  raw data, included with a successfully sealed snapshot. It is a finite
  primitive check, not a general SMT/Taylor/OMT soundness proof.
- Checked 64-bit array LMPRF/Alethe replay and bundled-Alethe corruption tests
  cover `:rule Xup`, assumption label/body changes, valid-digit hex corruption,
  duplicate bundle comments and trailing commands. Canonical bundled text is
  intentionally strict, including whitespace. The v2 unbundled parser also
  consumes every command end-to-end, validates unique labels and earlier premise
  references, requires `:rule rup`, and rejects commands after the empty clause.
- The v2 scope repair saves integer-objective and MaxSMT soft-clause lengths,
  frees popped objective terms, and invalidates cached outcomes even when only
  assertions were popped. Regressions reproduce the audited wrong-optimum and
  wrong-Boolean-model scripts, with nested multi-pop and exhaustive OOM checks.
- Inverse declaration shadowing (inner `declare-const` over an outer `define-fun`
  of another sort) remains an explicitly unsupported clean `TypeMismatch`.
- `src/proof.zig` remains byte-identical: **624 lines**, SHA-256
  `7e8252fc9507fd3d56d180fbff40951835e204aafcae1322c44952120e0ead6c`.
  No new trusted-kernel axiom is introduced.
- Exact CAD is a budgeted 2D–4D path. Unsupported lifting/nullification and
  exhausted budgets can return UNKNOWN. Every accepted production polynomial
  SAT witness is checked with `BigRat` / `AlgebraicReal`, not a binary64
  candidate alone. Irrational CLI displays remain approximate.
- `NlsatSolver.solveExactCad` certifies the represented dyadic coefficients.
  Legacy binary64 `MultiPoly` projection helpers remain heuristic; exact PRS
  coefficients stay in `ExactMultiPoly`, never a lossy floating-point re-export.
- Integer branch support-core unions need not be inclusion-minimal and are not
  new 624-line-kernel certificates. Infeasible LP leaves have exact minimal
  Farkas explanations; the direct detailed API returns arbitrary-precision
  witnesses/supports rather than the legacy i128 proof format.

## Reproduce

```sh
export CUDA_VISIBLE_DEVICES=''
ZIG=/nav_env/tmp/opencode/zig-aarch64-linux-0.16.0/zig

# Use new local AND global cache directories for each full test gate.
"$ZIG" build test -Doptimize=Debug \
  --cache-dir /tmp/lemma-debug-fresh --global-cache-dir /tmp/lemma-debug-global
"$ZIG" build test -Doptimize=ReleaseSafe \
  --cache-dir /tmp/lemma-rs-fresh --global-cache-dir /tmp/lemma-rs-global

"$ZIG" build bench -Doptimize=ReleaseSafe -- --v110

"$ZIG" build-exe -OReleaseSafe --dep lemma \
  -Mroot=tools/oracle_v110.zig -Mlemma=src/root.zig -femit-bin=/tmp/oracle-v110
/tmp/oracle-v110 > /tmp/exact-v110.jsonl
python3 tools/verify_v110.py --binary zig-out/bin/lemma \
  --exact-raw /tmp/exact-v110.jsonl --out /tmp/lemma-oracle-v110
```

The pinned measurement uses the same ReleaseSafe benchmark executable under
`taskset -c 2 ... --v110`; use an available CPU on another machine. Copy the
read-only snapshot to a writable directory before rebuilding. Full logs,
oracle cases, proof/tamper fixtures and primitive-boundary results accompany
the frozen snapshot.

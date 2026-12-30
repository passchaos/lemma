/*
 * lemma.h — Zero-Dependency C99 ABI (`v1.6.0`) for the `lemma` Proof-Producing CDCL(T) SMT Solver
 *
 * Supports stateful zero-reparse incremental solving (`lemma_push`, `lemma_pop`,
 * `lemma_assert_smtlib`, `lemma_check_sat`, `lemma_check_sat_assuming`, `lemma_get_model_value`)
 * and full SMT-LIB2 evaluation across `QF_UF`, `QF_LIA`, `QF_LRA`, `QF_NIA`, `QF_NRA` (`NLSAT`),
 * `QF_BV` up to 128-bit, `QF_FP` (`Float16`/`Float32`/`Float64` + `RNE`/`RNA`/`RTP`/`RTN`/`RTZ`),
 * `QF_AX`/`QF_AUFLIA`/`QF_ABV`, `QF_DT`, `QF_S`/`QF_SLIA`, `UF`/`UFLIA` (E-Matching + MBQI),
 * Core-Guided `RC2` Weighted MaxSAT & OMT, plus `< 700`-line `ProofChecker` verification of
 * `LMPRF005`, `LEMMA-PROOF-V5`, and `Alethe` proofs.
 */
#ifndef LEMMA_H
#define LEMMA_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Opaque incremental solver & proof-generation context */
typedef struct LemmaContext LemmaContext;
typedef LemmaContext LemmaSolver;

/* Status & error codes */
#define LEMMA_OK                 0
#define LEMMA_SAT               10
#define LEMMA_UNSAT             20
#define LEMMA_UNKNOWN           30

#define LEMMA_ERR_NULL_ARG     (-1)
#define LEMMA_ERR_OOM          (-2)
#define LEMMA_ERR_PARSE        (-3)
#define LEMMA_ERR_PROOF_INVALID (-4)
#define LEMMA_ERR_NO_MODEL     (-5)
#define LEMMA_ERR_SCOPE        (-6)

/* Proof serialization formats for `lemma_emit_proof` */
#define LEMMA_PROOF_LMPRF       0u
#define LEMMA_PROOF_TEXT        1u
#define LEMMA_PROOF_ALETHE      2u

/* Returns static NUL-terminated library version string ("1.6.0"). */
const char *lemma_version(void);

/* Allocates a new incremental SMT-LIB2 solver context (with proof logging enabled). */
LemmaContext *lemma_new(void);

/* Allocates a new solver context with proof logging explicitly enabled (`!= 0`) or disabled (`0`). */
LemmaContext *lemma_new_with_proofs(int enable_proofs);

/* Releases all memory owned by `ctx` (`NULL` is a safe no-op). */
void lemma_free(LemmaContext *ctx);

/* Resets `ctx` to a clean initial state. */
int lemma_reset(LemmaContext *ctx);

/* Sets parallel portfolio worker thread count (`threads >= 1`). */
int lemma_set_threads(LemmaContext *ctx, uint32_t threads);

/*
 * Enables (`enable != 0`) or disables (`enable == 0`) word-level `BvPropSolver` routing for
 * `1..64`-bit `QF_BV` / `QF_ABV` variables & arrays (`> 64`-bit up to `128`-bit always uses `BvPropSolver`).
 */
int lemma_set_bv_word_prop(LemmaContext *ctx, int enable);

/*
 * Runs incremental `BvPropSolver` known-bits + interval reduced-product propagation in the active
 * `lemma_push` / `lemma_pop` scope and queries tight 64-bit bounds & tristate masks for `expr`.
 * Returns `LEMMA_SAT` (`10`) when `expr` has a non-empty abstract domain (writing non-NULL outputs),
 * `LEMMA_UNSAT` (`20`) if the active scope is already contradictory (`bottom`), or negative `LEMMA_ERR_*`.
 */
int lemma_bv_query_bounds64(
    LemmaContext *ctx,
    const char *expr,
    uint64_t *out_umin,
    uint64_t *out_umax,
    uint64_t *out_known_zero,
    uint64_t *out_known_one
);

/*
 * Incremental scope management (`O(1)` activation-literal push/pop, zero re-parsing).
 * `lemma_pop` returns `LEMMA_ERR_SCOPE` if `levels` exceeds current scope depth.
 */
int lemma_push(LemmaContext *ctx, uint32_t levels);
int lemma_pop(LemmaContext *ctx, uint32_t levels);
uint32_t lemma_scope_depth(const LemmaContext *ctx);

/*
 * Incrementally parses and asserts either bare SMT-LIB2 Boolean formulas
 * (e.g. `"(>= (+ x y) 10)"`, `"(fp.leq (fp.sqrt RNE a) b)"`) OR top-level declarations/commands
 * (e.g. `"(declare-const x Int)"`, `"(assert (>= x 0))"`).
 * Returns `LEMMA_OK` on success or negative `LEMMA_ERR_*` on error.
 */
int lemma_assert_smtlib(LemmaContext *ctx, const char *formula_or_decl);
int lemma_assert_smtlib_len(LemmaContext *ctx, const char *formula_or_decl, size_t len);

/*
 * Runs incremental `check-sat` directly on the stateful solver context without script serialization.
 * Returns `LEMMA_SAT` (10), `LEMMA_UNSAT` (20), `LEMMA_UNKNOWN` (30), or negative `LEMMA_ERR_*`.
 */
int lemma_check_sat(LemmaContext *ctx);

/*
 * Runs incremental `check-sat-assuming` under `num_assumptions` temporary NUL-terminated
 * SMT-LIB2 Boolean assumption strings (`assumptions` may be `NULL` when `num_assumptions == 0`).
 * Returns `LEMMA_SAT`, `LEMMA_UNSAT`, `LEMMA_UNKNOWN`, or negative `LEMMA_ERR_*`.
 */
int lemma_check_sat_assuming(
    LemmaContext *ctx,
    const char *const *assumptions,
    size_t num_assumptions
);

/*
 * Evaluates a single NUL-terminated SMT-LIB2 expression `expr` in the latest `LEMMA_SAT` model
 * and returns a borrowed NUL-terminated SMT-LIB2 value string owned by `ctx`
 * (valid until the next call on `ctx` or `lemma_free`), or `NULL` on error (`LEMMA_ERR_NO_MODEL`, etc.).
 */
const char *lemma_get_model_value(LemmaContext *ctx, const char *expr);

/*
 * Evaluates a NUL-terminated SMT-LIB2 script incrementally on `ctx`.
 * Returns a borrowed NUL-terminated output string owned by `ctx` (valid until the next
 * mutating call on `ctx` or `lemma_free`), or `NULL` on error (see `lemma_last_error`).
 */
const char *lemma_eval_smtlib(LemmaContext *ctx, const char *script);

/*
 * Length-delimited zero-copy SMT-LIB2 evaluation entrypoint.
 * Writes byte length (excluding trailing NUL) to `*out_len` when `out_len != NULL`.
 */
const char *lemma_eval_smtlib_len(
    LemmaContext *ctx,
    const char *script,
    size_t script_len,
    size_t *out_len
);

/* Returns last status (`LEMMA_SAT`, `LEMMA_UNSAT`, `LEMMA_UNKNOWN`, `LEMMA_OK`, or `LEMMA_ERR_*`). */
int lemma_last_status(const LemmaContext *ctx);

/* Returns NUL-terminated output from the last `lemma_eval_smtlib*` or `lemma_get_model_value` call (`""` if none). */
const char *lemma_last_output(const LemmaContext *ctx);

/* Returns NUL-terminated error identifier from the last failed call (`""` when no error). */
const char *lemma_last_error(const LemmaContext *ctx);

/*
 * Emits the proof certificate for the latest `UNSAT` result in `format`
 * (`LEMMA_PROOF_LMPRF`, `LEMMA_PROOF_TEXT`, or `LEMMA_PROOF_ALETHE`).
 * On `LEMMA_OK`, `*out_bytes` points to `ctx`-owned buffer of `*out_len` bytes (NUL-padded).
 */
int lemma_emit_proof(
    LemmaContext *ctx,
    uint32_t format,
    const uint8_t **out_bytes,
    size_t *out_len
);

/*
 * Returns the QuickXplain-minimized `:named` / `check-sat-assuming` UNSAT core from the latest
 * `LEMMA_UNSAT` check as a borrowed NUL-terminated S-expression string `"(a1 a2 ...)"` owned by `ctx`,
 * or `NULL` on error (`LEMMA_ERR_PROOF_INVALID` if last status != `LEMMA_UNSAT`).
 */
const char *lemma_get_unsat_core(LemmaContext *ctx);

/*
 * Emits the backward-cone-trimmed Carcara-compatible `Alethe` S-expression proof string for the
 * latest `LEMMA_UNSAT` check. Writes byte length (excluding trailing NUL) to `*out_len` when
 * `out_len != NULL`. Returns a borrowed NUL-terminated string owned by `ctx`, or `NULL` on error.
 */
const char *lemma_get_proof_alethe(LemmaContext *ctx, size_t *out_len);

/*
 * Stateless `< 700`-line `ProofChecker` verification over raw `LMPRF005` binary,
 * `LEMMA-PROOF-V5` text, or `Alethe` proof bytes.
 * Returns `1` if valid, `0` if invalid/tampered, or negative `LEMMA_ERR_*`.
 */
int lemma_check_proof(const uint8_t *proof_bytes, size_t proof_len);
int lemma_verify_proof_buffer(const uint8_t *proof_bytes, size_t proof_len);

/*
 * Unified `v1.4.0` Incremental `Solver` C99 FFI (`O(delta)` `push`/`pop` across `CDCL(T)`,
 * warm `SparseTableau` `QF_LIA`, `BvPropSolver` `QF_BV`, and `QF_FP`, plus assumption-driven
 * minimal UNSAT core extraction):
 * - `lemma_solver_push` / `lemma_solver_pop`: push/pop `levels` scopes in `O(delta)` without re-parsing.
 * - `lemma_solver_check_assuming`: zero-reparse incremental solve under `num_assumptions` temporary formulas.
 * - `lemma_solver_unsat_core`: returns borrowed `"(a1 a2 ...)"` core string and writes core cardinality
 *   to `*out_count` when `out_count != NULL` (or returns `NULL` on error).
 */
int lemma_solver_push(LemmaSolver *solver, uint32_t levels);
int lemma_solver_pop(LemmaSolver *solver, uint32_t levels);
int lemma_solver_check_assuming(
    LemmaSolver *solver,
    const char *const *assumptions,
    size_t num_assumptions
);
const char *lemma_solver_unsat_core(LemmaSolver *solver, size_t *out_count);

/*
 * `v1.5.0` Phase 15 Hardware Mixed-Precision `QF_FP`, `QF_ABV` Memory-Region Disjointness,
 * and Exact `LIA`/`LRA` Quantifier Elimination (`QE`) C99 FFI:
 *
 * - `lemma_qe_lia`:
 *     Eliminates all `exists` / `forall` quantifiers from an SMT-LIB2 `LIA` / `LRA` formula
 *     (using exact Cooper + Gauss–Presburger + Loos–Weispfenning QE) and returns a borrowed
 *     NUL-terminated quantifier-free SMT-LIB2 string owned by `ctx` (or `NULL` on error).
 *
 * - `lemma_fp_check_mixed_ulp`:
 *     Verifies whether two floating-point / mixed-precision SMT-LIB2 expressions `lhs_expr` and
 *     `rhs_expr` (across `FP4 E2M1`, `FP8 E4M3`/`E5M2`, `BF16`, `F16`, `F32`, `F64`, `.satfinite`,
 *     FMA, and rounding modes, under all assertions active in `ctx`) stay within `max_ulps` ULPs.
 *     Writes `0` (when proved) or the counterexample ULP distance (`> max_ulps`) to `*out_worst_ulp`
 *     when `out_worst_ulp != NULL`.
 *     Returns `1` if proved `<= max_ulps` for all valid inputs, `0` if a counterexample exists,
 *     or negative `LEMMA_ERR_*` on error.
 *
 * - `lemma_abv_check_disjoint`:
 *     Verifies whether two symbolic bit-vector memory slices `[base_a, base_a + len_a)` and
 *     `[base_b, base_b + len_b)` are guaranteed byte-disjoint under all assertions active in `ctx`.
 *     Returns `1` if proved disjoint, `0` if an overlapping byte witness exists,
 *     or negative `LEMMA_ERR_*` on error.
 */
const char *lemma_qe_lia(LemmaContext *ctx, const char *formula);

int lemma_fp_check_mixed_ulp(
    LemmaContext *ctx,
    const char *lhs_expr,
    const char *rhs_expr,
    uint64_t max_ulps,
    uint64_t *out_worst_ulp
);

int lemma_abv_check_disjoint(
    LemmaContext *ctx,
    const char *base_a_expr,
    uint64_t len_a,
    const char *base_b_expr,
    uint64_t len_b
);

/*
 * `v1.6.0` Phase 16 `SPACER`-Style `CHC` Invariant Synthesis, Directed-Rounding
 * `QF_NRA_TRANS` Transcendental Enclosures, & Batch Incremental Compiler Guard C99 FFI:
 *
 * - `lemma_chc_solve`:
 *     Solves an SMT-LIB2 `HORN` / Constrained Horn Clause system (`declare-rel` / `declare-var` /
 *     `rule` / `query`, or standard `(set-logic HORN)` + `(assert (forall ...))` + `(check-sat)`)
 *     using `ChcSolver` (`QeArena` MBP + `LiaPdr` IC3/PDR + Farkas Craig interpolation), verifying
 *     every synthesized inductive invariant against the `624`-line `ProofChecker` (`max_frames == 0`
 *     defaults to `32`).
 *     Returns `LEMMA_SAT` (`10`, safe; inductive invariant model written to `lemma_last_output(ctx)`),
 *     `LEMMA_UNSAT` (`20`, unsafe; counterexample trace written to `lemma_last_output(ctx)`),
 *     `LEMMA_UNKNOWN` (`30`), or negative `LEMMA_ERR_*`.
 *
 * - `lemma_check_transcendental_bound`:
 *     Rigorously encloses `expr_smtlib` (`exp`, `log`/`ln`, `tanh`, `sigmoid`, `silu`, `rsqrt`,
 *     `sqrt`, `sin`, `cos`, `abs`, `+`, `-`, `*`, `/`, `min`, `max`) under all assertions active
 *     in `ctx` using directed-rounding IEEE-754 `SoftFloat` intervals + Taylor/Chebyshev models,
 *     writing outward-rounded `[lo, hi]` bounds to `*out_enclosure_lo` / `*out_enclosure_hi` when
 *     non-`NULL`.
 *     Returns `1` if `expr_smtlib in [lo_bound, hi_bound]` is formally proved for all valid inputs,
 *     `0` if not proved / violated, or negative `LEMMA_ERR_*`.
 *
 * - `lemma_solver_check_batch`:
 *     Zero-copy batch incremental guard checker: evaluates `guard_exprs[0 .. num_guards - 1]`
 *     against the active `push`/`pop` state of `solver` in one C99 call, pinning warm
 *     `SparseTableau` (`inc_lia_tab`) + 4-model integer cache + `BvPropSolver` ONCE across all
 *     `num_guards` queries! Writes `LEMMA_SAT`, `LEMMA_UNSAT`, or `LEMMA_UNKNOWN` into
 *     `out_results[0 .. num_guards - 1]` and returns `LEMMA_OK` (`0`) or negative `LEMMA_ERR_*`.
 */
int lemma_chc_solve(
    LemmaContext *ctx,
    const char *chc_smtlib,
    uint32_t max_frames
);

int lemma_check_transcendental_bound(
    LemmaContext *ctx,
    const char *expr_smtlib,
    double lo_bound,
    double hi_bound,
    double *out_enclosure_lo,
    double *out_enclosure_hi
);

int lemma_solver_check_batch(
    LemmaSolver *solver,
    const char *const *guard_exprs,
    size_t num_guards,
    int *out_results
);

#ifdef __cplusplus
}
#endif

#endif /* LEMMA_H */

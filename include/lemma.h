/*
 * lemma.h — Zero-Dependency C99 ABI for the `lemma` Proof-Producing CDCL(T) SMT Solver
 *
 * Supports incremental SMT-LIB2 evaluation (`QF_UF`, `QF_LIA`, `QF_LRA`, `QF_NIA`, `QF_NRA`,
 * `QF_BV` up to 128-bit, `QF_FP`, `QF_AX`/`QF_AUFLIA`/`QF_ABV`, `QF_DT`, `QF_S`/`QF_SLIA`,
 * `UF`/`UFLIA` with E-Matching + MBQI, Core-Guided `RC2` Weighted MaxSAT & OMT), plus
 * `< 700`-line `ProofChecker` verification of `LMPRF005`, `LEMMA-PROOF-V5`, and `Alethe` proofs.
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

/* Status & error codes */
#define LEMMA_OK                0
#define LEMMA_SAT               10
#define LEMMA_UNSAT             20
#define LEMMA_UNKNOWN           30

#define LEMMA_ERR_NULL_ARG     (-1)
#define LEMMA_ERR_OOM          (-2)
#define LEMMA_ERR_PARSE        (-3)
#define LEMMA_ERR_PROOF_INVALID (-4)

/* Proof serialization formats for `lemma_emit_proof` */
#define LEMMA_PROOF_LMPRF       0u
#define LEMMA_PROOF_TEXT        1u
#define LEMMA_PROOF_ALETHE      2u

/* Returns static NUL-terminated library version string (e.g. "0.9.0"). */
const char *lemma_version(void);

/* Allocates a new incremental SMT-LIB2 solver context (with proof logging enabled). */
LemmaContext *lemma_new(void);

/* Allocates a new solver context with proof logging explicitly enabled (`!= 0`) or disabled (`0`). */
LemmaContext *lemma_new_with_proofs(int enable_proofs);

/* Releases all memory owned by `ctx` (`NULL` is a safe no-op). */
void lemma_free(LemmaContext *ctx);

/* Resets `ctx` to a clean initial state while retaining reusable scratch buffers. */
int lemma_reset(LemmaContext *ctx);

/* Sets parallel portfolio worker thread count (`threads >= 1`). */
int lemma_set_threads(LemmaContext *ctx, uint32_t threads);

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

/* Returns NUL-terminated output from the last `lemma_eval_smtlib*` call (`""` if none). */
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
 * Stateless `< 700`-line `ProofChecker` verification over raw `LMPRF005` binary,
 * `LEMMA-PROOF-V5` text, or `Alethe` proof bytes.
 * Returns `1` if valid, `0` if invalid/tampered, or negative `LEMMA_ERR_*`.
 */
int lemma_check_proof(const uint8_t *proof_bytes, size_t proof_len);

#ifdef __cplusplus
}
#endif

#endif /* LEMMA_H */

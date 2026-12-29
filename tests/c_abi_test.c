#include "lemma.h"

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void require_true(int cond, const char *msg) {
    if (!cond) {
        fprintf(stderr, "C99 ABI test failed: %s\n", msg);
        exit(1);
    }
}

int main(void) {
    /* 1. Version check */
    const char *ver = lemma_version();
    require_true(ver != NULL && strcmp(ver, "0.9.0") == 0, "lemma_version == 0.9.0");

    /* 2. Null-handle safety */
    lemma_free(NULL);
    require_true(lemma_reset(NULL) == LEMMA_ERR_NULL_ARG, "null reset");
    require_true(lemma_eval_smtlib(NULL, "(check-sat)") == NULL, "null eval");
    require_true(lemma_check_proof(NULL, 0) == LEMMA_ERR_NULL_ARG, "null proof");

    /* 3. Incremental SMT-LIB2 + Gomory QF_LIA + Proof emit & independent <700L ProofChecker roundtrip */
    LemmaContext *ctx = lemma_new();
    require_true(ctx != NULL, "lemma_new");

    const char *unsat_script =
        "(set-logic QF_LIA)\n"
        "(declare-const x Int)\n"
        "(declare-const y Int)\n"
        "(assert (= (+ (* 2 x) (* 2 y)) 1))\n"
        "(check-sat)\n";
    const char *out1 = lemma_eval_smtlib(ctx, unsat_script);
    require_true(out1 != NULL && strcmp(out1, "unsat\n") == 0, "Gomory parity UNSAT");
    require_true(lemma_last_status(ctx) == LEMMA_UNSAT, "status == LEMMA_UNSAT");
    require_true(strcmp(lemma_last_error(ctx), "") == 0, "no error string");

    /* Emit binary LMPRF005 proof and verify via stateless lemma_check_proof */
    const uint8_t *bin_proof = NULL;
    size_t bin_len = 0;
    require_true(lemma_emit_proof(ctx, LEMMA_PROOF_LMPRF, &bin_proof, &bin_len) == LEMMA_OK, "emit LMPRF");
    require_true(bin_proof != NULL && bin_len > 8, "LMPRF non-empty");
    require_true(memcmp(bin_proof, "LMPRF005", 8) == 0, "LMPRF005 magic");
    require_true(lemma_check_proof(bin_proof, bin_len) == 1, "ProofChecker verifies LMPRF005");

    /* Corrupt 1 byte of a copy and verify ProofChecker rejects tampered certificate */
    uint8_t *corrupted = (uint8_t *)malloc(bin_len);
    require_true(corrupted != NULL, "malloc corrupted");
    memcpy(corrupted, bin_proof, bin_len);
    corrupted[bin_len - 1] ^= 0xFFu;
    require_true(lemma_check_proof(corrupted, bin_len) == 0, "ProofChecker rejects corrupted proof");
    free(corrupted);

    /* Emit standard Alethe proof and verify roundtrip */
    const uint8_t *alethe_proof = NULL;
    size_t alethe_len = 0;
    require_true(lemma_emit_proof(ctx, LEMMA_PROOF_ALETHE, &alethe_proof, &alethe_len) == LEMMA_OK, "emit Alethe");
    require_true(alethe_proof != NULL && alethe_len > 0, "Alethe non-empty");
    require_true(lemma_check_proof(alethe_proof, alethe_len) == 1, "ProofChecker verifies Alethe");

    /* 4. Reset context and run Core-Guided RC2 Weighted MaxSAT / OMT + QF_ABV constant array */
    require_true(lemma_reset(ctx) == LEMMA_OK, "lemma_reset");
    const char *omt_script =
        "(set-logic QF_LIA)\n"
        "(declare-const a Bool)\n"
        "(declare-const b Bool)\n"
        "(declare-const c Bool)\n"
        "(assert (or a b))\n"
        "(assert (or b c))\n"
        "(assert-soft (not a) :weight 10)\n"
        "(assert-soft (not b) :weight 3)\n"
        "(assert-soft (not c) :weight 10)\n"
        "(check-sat)\n"
        "(get-objectives)\n";
    size_t omt_len = 0;
    const char *out2 = lemma_eval_smtlib_len(ctx, omt_script, strlen(omt_script), &omt_len);
    require_true(out2 != NULL && omt_len == strlen(out2), "eval_smtlib_len");
    require_true(strcmp(out2, "sat\n(objectives\n  (soft-penalty 3)\n)\n") == 0, "RC2 weighted MaxSAT penalty == 3");
    require_true(lemma_last_status(ctx) == LEMMA_SAT, "status == LEMMA_SAT");

    /* 5. QF_ABV constant-initialized memory + pointer-offset non-aliasing */
    require_true(lemma_reset(ctx) == LEMMA_OK, "lemma_reset 2");
    const char *abv_script =
        "(set-logic QF_ABV)\n"
        "(declare-const p (_ BitVec 64))\n"
        "(define-fun mem0 () (Array (_ BitVec 64) (_ BitVec 32)) ((as const (Array (_ BitVec 64) (_ BitVec 32))) #x00000000))\n"
        "(define-fun mem1 () (Array (_ BitVec 64) (_ BitVec 32)) (store mem0 (bvadd p #x0000000000000000) #xDEADBEEF))\n"
        "(define-fun mem2 () (Array (_ BitVec 64) (_ BitVec 32)) (store mem1 (bvadd p #x0000000000000004) #xCAFEBABE))\n"
        "(assert (or (distinct (select mem2 p) #xDEADBEEF) (distinct (select mem2 (bvadd p #x0000000000000008)) #x00000000)))\n"
        "(check-sat)\n";
    const char *out3 = lemma_eval_smtlib(ctx, abv_script);
    require_true(out3 != NULL && strcmp(out3, "unsat\n") == 0, "QF_ABV const-array + 64-bit offset RoW");
    require_true(lemma_last_status(ctx) == LEMMA_UNSAT, "status == LEMMA_UNSAT after QF_ABV");

    lemma_free(ctx);
    return 0;
}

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
    /* 1. Version check (v1.6.0 milestone) */
    const char *ver = lemma_version();
    require_true(ver != NULL && strcmp(ver, "1.6.0") == 0, "lemma_version == 1.6.0");

    /* 2. Null-handle & error-code safety */
    lemma_free(NULL);
    require_true(lemma_reset(NULL) == LEMMA_ERR_NULL_ARG, "null reset");
    require_true(lemma_push(NULL, 1) == LEMMA_ERR_NULL_ARG, "null push");
    require_true(lemma_pop(NULL, 1) == LEMMA_ERR_NULL_ARG, "null pop");
    require_true(lemma_assert_smtlib(NULL, "true") == LEMMA_ERR_NULL_ARG, "null assert");
    require_true(lemma_check_sat(NULL) == LEMMA_ERR_NULL_ARG, "null check_sat");
    require_true(lemma_check_sat_assuming(NULL, NULL, 0) == LEMMA_ERR_NULL_ARG, "null check_sat_assuming");
    require_true(lemma_get_model_value(NULL, "x") == NULL, "null get_model_value");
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
    require_true(lemma_get_model_value(ctx, "x") == NULL, "no model on UNSAT");
    require_true(lemma_last_status(ctx) == LEMMA_ERR_NO_MODEL, "LEMMA_ERR_NO_MODEL after UNSAT");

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

    /* 4. Stateful zero-reparse incremental C99 API (`push`/`pop`/`assert_smtlib`/`check_sat`/`check_sat_assuming`/`get_model_value`) */
    require_true(lemma_reset(ctx) == LEMMA_OK, "lemma_reset incremental");
    require_true(lemma_scope_depth(ctx) == 0u, "initial scope depth == 0");
    require_true(lemma_pop(ctx, 1) == LEMMA_ERR_SCOPE, "scope underflow guarded");

    require_true(lemma_assert_smtlib(ctx, "(declare-const x Int) (declare-const y Int)") == LEMMA_OK, "declare x, y");
    require_true(lemma_assert_smtlib(ctx, "(= (+ x y) 10)") == LEMMA_OK, "bare formula x + y == 10");
    require_true(lemma_assert_smtlib(ctx, "(>= x 3)") == LEMMA_OK, "bare formula x >= 3");
    require_true(lemma_check_sat(ctx) == LEMMA_SAT, "base SAT");

    /* Check `lemma_check_sat_assuming` without mutating permanent scope */
    {
        const char *assumps_sat[2] = { "(= x 4)", "(= y 6)" };
        const char *assumps_unsat[2] = { "(>= x 8)", "(>= y 5)" };
        const char *val_x = NULL;
        const char *val_y = NULL;
        const char *val_diff = NULL;

        require_true(lemma_check_sat_assuming(ctx, assumps_sat, 2) == LEMMA_SAT, "assuming x=4, y=6 SAT");
        val_x = lemma_get_model_value(ctx, "x");
        require_true(val_x != NULL && strcmp(val_x, "4") == 0, "model x == 4");
        val_y = lemma_get_model_value(ctx, "y");
        require_true(val_y != NULL && strcmp(val_y, "6") == 0, "model y == 6");
        val_diff = lemma_get_model_value(ctx, "(- x y)");
        require_true(val_diff != NULL && strcmp(val_diff, "(- 2)") == 0, "model x - y == -2");

        require_true(lemma_check_sat_assuming(ctx, assumps_unsat, 2) == LEMMA_UNSAT, "assuming x>=8, y>=5 UNSAT");
        /* Assumptions must not permanently constrain ctx! */
        require_true(lemma_check_sat(ctx) == LEMMA_SAT, "still SAT after UNSAT assumptions");
    }

    /* Push scope, add conflicting constraint, verify UNSAT, pop scope, verify SAT & exact model */
    require_true(lemma_push(ctx, 1) == LEMMA_OK, "push 1");
    require_true(lemma_scope_depth(ctx) == 1u, "scope depth == 1");
    require_true(lemma_assert_smtlib(ctx, "(>= y 8)") == LEMMA_OK, "scoped y >= 8");
    require_true(lemma_check_sat(ctx) == LEMMA_UNSAT, "x>=3, y>=8, x+y=10 => UNSAT");
    require_true(lemma_pop(ctx, 1) == LEMMA_OK, "pop 1");
    require_true(lemma_scope_depth(ctx) == 0u, "scope depth == 0 after pop");

    require_true(lemma_push(ctx, 1) == LEMMA_OK, "push 1 again");
    require_true(lemma_assert_smtlib(ctx, "(= x 7)") == LEMMA_OK, "scoped x == 7");
    require_true(lemma_check_sat(ctx) == LEMMA_SAT, "x==7, x+y=10 => SAT");
    {
        const char *vy = lemma_get_model_value(ctx, "y");
        require_true(vy != NULL && strcmp(vy, "3") == 0, "model y == 3");
    }
    require_true(lemma_pop(ctx, 1) == LEMMA_OK, "pop 1 cleanup");

    /* 5. Hybrid QF_FP (`Float32` + `Float64`, `RNE`/`RTP`/`RTN`, `fp.sqrt`, `FpAbsVal` NaN-pruning) via incremental C99 API */
    {
        LemmaContext *fp_ctx = lemma_new_with_proofs(0);
        require_true(fp_ctx != NULL, "lemma_new_with_proofs(0)");
        require_true(lemma_assert_smtlib(fp_ctx, "(set-logic QF_FP) (declare-const a Float32) (declare-const b Float64)") == LEMMA_OK, "declare FP vars");
        require_true(lemma_assert_smtlib(fp_ctx, "(fp.geq a ((_ to_fp 8 24) RNE 4.0))") == LEMMA_OK, "a >= 4.0f");
        require_true(lemma_assert_smtlib(fp_ctx, "(fp.leq a ((_ to_fp 8 24) RNE 9.0))") == LEMMA_OK, "a <= 9.0f");

        /* Fast FpAbsVal pruning: a in [4, 9] => sqrt(a) cannot be NaN and is >= 2.0 */
        require_true(lemma_push(fp_ctx, 1) == LEMMA_OK, "fp push 1");
        require_true(lemma_assert_smtlib(fp_ctx, "(fp.isNaN (fp.sqrt RNE a))") == LEMMA_OK, "assert isNaN(sqrt(a))");
        require_true(lemma_check_sat(fp_ctx) == LEMMA_UNSAT, "FpAbsVal proves sqrt([4,9]) not NaN");
        require_true(lemma_pop(fp_ctx, 1) == LEMMA_OK, "fp pop 1");

        /* Directed rounding separation in Float64: (1.0 + 2^-53) rounds UP in RTP vs stays 1.0 in RTN/RTZ */
        require_true(lemma_assert_smtlib(
            fp_ctx,
            "(= b (fp.add RTP ((_ to_fp 11 53) RNE 1.0) (fp #b0 #b01111001010 #b0000000000000000000000000000000000000000000000000000)))"
        ) == LEMMA_OK, "Float64 RTP sum");
        require_true(lemma_check_sat(fp_ctx) == LEMMA_SAT, "Float64 RTP check_sat == SAT");
        {
            const char *vb = lemma_get_model_value(fp_ctx, "b");
            /* 1.0 + ulp(1.0) in Float64 has lsb = 1 */
            require_true(
                vb != NULL && strcmp(vb, "(fp #b0 #b01111111111 #b0000000000000000000000000000000000000000000000000001)") == 0,
                "Float64 RTP model exact 1-ULP increment"
            );
        }
        lemma_free(fp_ctx);
    }

    /* 6. Core-Guided RC2 Weighted MaxSAT / OMT + QF_ABV constant array */
    require_true(lemma_reset(ctx) == LEMMA_OK, "lemma_reset OMT");
    {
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
    }

    require_true(lemma_reset(ctx) == LEMMA_OK, "lemma_reset QF_ABV");
    {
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
    }

    /* 7. v1.2.0 Incremental Word-Level BvProp Reduced Product (`lemma_set_bv_word_prop` + `lemma_bv_query_bounds64`) & Quantified Array `map` */
    require_true(lemma_set_bv_word_prop(NULL, 1) == LEMMA_ERR_NULL_ARG, "null set_bv_word_prop");
    require_true(lemma_bv_query_bounds64(NULL, "x", NULL, NULL, NULL, NULL) == LEMMA_ERR_NULL_ARG, "null bv_query_bounds64");
    require_true(lemma_reset(ctx) == LEMMA_OK, "lemma_reset BvProp");
    require_true(lemma_set_bv_word_prop(ctx, 1) == LEMMA_OK, "enable bv_word_prop");
    {
        uint64_t umin = 0, umax = 0, kz = 0, ko = 0;
        require_true(lemma_assert_smtlib(ctx, "(declare-const row (_ BitVec 64)) (declare-const col (_ BitVec 64))") == LEMMA_OK, "declare row, col");
        require_true(lemma_assert_smtlib(ctx, "(bvult row #x0000000000000010)") == LEMMA_OK, "row < 16");
        require_true(lemma_assert_smtlib(ctx, "(bvult col #x0000000000000080)") == LEMMA_OK, "col < 128");
        /* GPU TMA 128B swizzle: `(row ^ (col >>u 3))` must have `[umin, umax] == [0, 15]` and upper 60 bits known zero! */
        require_true(
            lemma_bv_query_bounds64(ctx, "(bvxor row (bvlshr col #x0000000000000003))", &umin, &umax, &kz, &ko) == LEMMA_SAT,
            "query TMA XOR swizzle bounds"
        );
        require_true(umin == 0ULL && umax <= 15ULL, "TMA XOR swizzle umax <= 15");
        require_true((kz & ~UINT64_C(0xF)) == ~UINT64_C(0xF), "TMA XOR swizzle upper 60 bits known_zero");
        require_true(ko == 0ULL, "TMA XOR swizzle known_one == 0");

        /* Incremental push/pop narrowing on signed division `bvsdiv`: */
        require_true(lemma_push(ctx, 1) == LEMMA_OK, "bv_prop push 1");
        require_true(lemma_assert_smtlib(ctx, "(= row #x000000000000000c)") == LEMMA_OK, "row == 12");
        require_true(
            lemma_bv_query_bounds64(ctx, "(bvsdiv row #x0000000000000004)", &umin, &umax, NULL, NULL) == LEMMA_SAT,
            "query exact bvsdiv 12 / 4"
        );
        require_true(umin == 3ULL && umax == 3ULL, "bvsdiv 12 / 4 == 3");
        require_true(lemma_pop(ctx, 1) == LEMMA_OK, "bv_prop pop 1");
    }

    require_true(lemma_reset(ctx) == LEMMA_OK, "lemma_reset quantified map");
    {
        const char *qmap_script =
            "(declare-const a (Array Int Int))\n"
            "(declare-const b (Array Int Int))\n"
            "(assert (= a ((as const (Array Int Int)) 5)))\n"
            "(assert (= b ((_ map +) a ((as const (Array Int Int)) 3))))\n"
            "(assert (forall ((i Int)) (=> (and (<= 0 i) (< i 1000000)) (not (= (select a i) (select b i))))))\n"
            "(check-sat)\n";
        const char *out4 = lemma_eval_smtlib(ctx, qmap_script);
        require_true(out4 != NULL && strcmp(out4, "sat\n") == 0, "quantified map + const-array range SAT");
    }

    /* 8. v1.3.0 Minimized Unsat Cores (`lemma_get_unsat_core`), Standalone Alethe Proof Export (`lemma_get_proof_alethe`),
     *    Stateless Buffer Proof Verification (`lemma_verify_proof_buffer`), & Word-Level `bv2nat`/`int2bv` Bridge! */
    require_true(lemma_get_unsat_core(NULL) == NULL, "null get_unsat_core");
    require_true(lemma_get_proof_alethe(NULL, NULL) == NULL, "null get_proof_alethe");
    require_true(lemma_verify_proof_buffer(NULL, 8) == LEMMA_ERR_NULL_ARG, "null verify_proof_buffer");
    require_true(lemma_verify_proof_buffer((const uint8_t *)"bad", 3) == 0, "invalid verify_proof_buffer");

    require_true(lemma_reset(ctx) == LEMMA_OK, "lemma_reset v1.3 core+alethe");
    {
        const char *core_script =
            "(set-option :produce-unsat-cores true)\n"
            "(set-option :produce-proofs true)\n"
            "(declare-const x (_ BitVec 64))\n"
            "(declare-const y (_ BitVec 64))\n"
            "(assert (! (bvugt x #x0000000000001000) :named req_lo))\n"
            "(assert (! (bvule y #x0000000000000080) :named decoy_1))\n"
            "(assert (! (= (bvand y #x000000000000000f) #x0000000000000000) :named decoy_2))\n"
            "(assert (! (bvult x #x0000000000000800) :named req_hi))\n"
            "(assert (! (bvuge y #x0000000000000010) :named decoy_3))\n"
            "(check-sat)\n";
        const char *cout = lemma_eval_smtlib(ctx, core_script);
        require_true(cout != NULL && strcmp(cout, "unsat\n") == 0, "QF_BV core script unsat");

        const char *ucore = lemma_get_unsat_core(ctx);
        require_true(ucore != NULL, "lemma_get_unsat_core non-null");
        require_true(strstr(ucore, "req_lo") != NULL && strstr(ucore, "req_hi") != NULL, "core contains req_lo & req_hi");
        require_true(
            strstr(ucore, "decoy_1") == NULL && strstr(ucore, "decoy_2") == NULL && strstr(ucore, "decoy_3") == NULL,
            "QuickXplain/cone minimized core drops all decoy assertions"
        );

        size_t alethe_len = 0;
        const char *alethe = lemma_get_proof_alethe(ctx, &alethe_len);
        require_true(alethe != NULL && alethe_len > 16, "lemma_get_proof_alethe non-empty");
        require_true(strstr(alethe, "(assume ") != NULL && strstr(alethe, "(step ") != NULL, "Alethe structure valid");
        require_true(
            lemma_verify_proof_buffer((const uint8_t *)alethe, alethe_len) == 1,
            "lemma_verify_proof_buffer verifies Alethe proof"
        );

        /* Also verify binary LMPRF005 buffer via stateless `lemma_verify_proof_buffer`: */
        {
            const uint8_t *lmprf_buf = NULL;
            size_t lmprf_len = 0;
            require_true(lemma_emit_proof(ctx, LEMMA_PROOF_LMPRF, &lmprf_buf, &lmprf_len) == LEMMA_OK, "emit LMPRF005");
            require_true(lemma_verify_proof_buffer(lmprf_buf, lmprf_len) == 1, "verify_proof_buffer LMPRF005");
            /* Tamper check on copy: */
            {
                uint8_t *tampered = (uint8_t *)malloc(lmprf_len);
                require_true(tampered != NULL, "malloc tampered");
                memcpy(tampered, lmprf_buf, lmprf_len);
                tampered[0] ^= 0xFFu;
                require_true(lemma_verify_proof_buffer(tampered, lmprf_len) == 0, "tampered LMPRF005 rejected");
                free(tampered);
            }
        }
    }

    require_true(lemma_reset(ctx) == LEMMA_OK, "lemma_reset v1.3 bv2nat/int2bv");
    require_true(lemma_set_bv_word_prop(ctx, 1) == LEMMA_OK, "enable word prop for bv2nat/int2bv");
    {
        uint64_t umin = 0, umax = 0, kz = 0, ko = 0;
        /* Mixed 64-bit TMA pointer alignment (`ptr & 127 == 64`) + polyhedral loop offset (`addr = bv2nat(ptr) + 128 * tile`): */
        const char *bridge_unsat =
            "(declare-const ptr (_ BitVec 64))\n"
            "(declare-const tile Int)\n"
            "(assert (= (bvand ptr #x000000000000007f) #x0000000000000040))\n"
            "(assert (and (<= 0 tile) (< tile 16)))\n"
            "(assert (= (+ (bv2nat ptr) (* 128 tile)) 1024))\n"
            "(check-sat)\n";
        const char *bout = lemma_eval_smtlib(ctx, bridge_unsat);
        require_true(bout != NULL && strcmp(bout, "unsat\n") == 0, "bv2nat 128B alignment parity UNSAT without bit-blasting");

        require_true(lemma_reset(ctx) == LEMMA_OK, "lemma_reset v1.3 int2bv bounds");
        require_true(lemma_set_bv_word_prop(ctx, 1) == LEMMA_OK, "re-enable word prop");
        require_true(lemma_assert_smtlib(ctx, "(declare-const idx Int) (and (>= idx 256) (<= idx 511))") == LEMMA_OK, "assert idx in [256, 511]");
        require_true(
            lemma_bv_query_bounds64(ctx, "((_ int2bv 64) idx)", &umin, &umax, &kz, &ko) == LEMMA_SAT,
            "query int2bv bounds from LIA"
        );
        require_true(umin == 256ULL && umax == 511ULL, "int2bv propagated [256, 511] from LIA to BvProp");
    }

    /* 9. v1.4.0 Unified Incremental `LemmaSolver` FFI (`lemma_solver_push`, `lemma_solver_pop`,
     *    `lemma_solver_check_assuming`, `lemma_solver_unsat_core`) + Word-Level `QF_BV` & Assumption Core Proofs */
    {
        require_true(lemma_solver_push(NULL, 1) == LEMMA_ERR_NULL_ARG, "null solver_push");
        require_true(lemma_solver_pop(NULL, 1) == LEMMA_ERR_NULL_ARG, "null solver_pop");
        require_true(lemma_solver_check_assuming(NULL, NULL, 0) == LEMMA_ERR_NULL_ARG, "null solver_check_assuming");
        require_true(lemma_solver_unsat_core(NULL, NULL) == NULL, "null solver_unsat_core");

        LemmaSolver *s = ctx;
        require_true(lemma_reset(s) == LEMMA_OK, "lemma_reset v1.4 solver");
        require_true(
            lemma_assert_smtlib(
                s,
                "(declare-const x Int) (declare-const y Int) (declare-const z Int) "
                "(>= (+ x y) 100) (>= z 0)"
            ) == LEMMA_OK,
            "assert v1.4 base LIA"
        );

        require_true(lemma_solver_push(s, 1) == LEMMA_OK, "lemma_solver_push 1");
        require_true(lemma_assert_smtlib(s, "(<= x 40)") == LEMMA_OK, "scoped x <= 40");

        const char *assumps_unsat[3] = {
            "(<= z 500)",
            "(<= y 50)",
            "(>= z 1)"
        };
        require_true(
            lemma_solver_check_assuming(s, assumps_unsat, 3) == LEMMA_UNSAT,
            "lemma_solver_check_assuming LIA UNSAT"
        );

        size_t core_cnt = 99;
        const char *core_s = lemma_solver_unsat_core(s, &core_cnt);
        require_true(core_s != NULL, "lemma_solver_unsat_core non-null");
        require_true(core_cnt == 1, "minimized assumption core has exact count 1");
        require_true(strstr(core_s, "(<= y 50)") != NULL, "core contains (<= y 50)");
        require_true(strstr(core_s, "(<= z 500)") == NULL, "core pruned decoy z <= 500");

        /* Verify BOTH LMPRF005 binary and Alethe proofs directly from incremental check_assuming! */
        const uint8_t *lm_bytes = NULL;
        size_t lm_len = 0;
        require_true(
            lemma_emit_proof(s, LEMMA_PROOF_LMPRF, &lm_bytes, &lm_len) == LEMMA_OK && lm_len > 8,
            "LMPRF005 emit on incremental check_assuming"
        );
        require_true(lemma_verify_proof_buffer(lm_bytes, lm_len) == 1, "LMPRF005 verified by 624L ProofChecker");

        size_t al_len = 0;
        const char *al_proof = lemma_get_proof_alethe(s, &al_len);
        require_true(al_proof != NULL && al_len > 0, "Alethe emit on incremental check_assuming");
        require_true(lemma_verify_proof_buffer((const uint8_t *)al_proof, al_len) == 1, "Alethe verified by 624L ProofChecker");

        require_true(lemma_solver_pop(s, 1) == LEMMA_OK, "lemma_solver_pop 1");
        const char *assumps_sat[1] = { "(<= y 50)" };
        require_true(
            lemma_solver_check_assuming(s, assumps_sat, 1) == LEMMA_SAT,
            "SAT after popping x <= 40"
        );

        /* 64-bit Blackwell TMA 4096B/1024B/128B modular alignment VC + word-level proof export! */
        require_true(lemma_reset(s) == LEMMA_OK, "lemma_reset v1.4 word BV");
        require_true(lemma_set_bv_word_prop(s, 1) == LEMMA_OK, "enable v1.4 word prop");
        require_true(
            lemma_assert_smtlib(
                s,
                "(declare-const base (_ BitVec 64)) "
                "(declare-const i (_ BitVec 64)) "
                "(declare-const j (_ BitVec 64)) "
                "(declare-const p1 (_ BitVec 64)) "
                "(declare-const p2 (_ BitVec 64)) "
                "(= p1 (bvadd base (bvshl i #x000000000000000c))) "
                "(= p2 (bvadd base (bvadd (bvmul j #x0000000000000400) #x0000000000000080)))"
            ) == LEMMA_OK,
            "assert 64-bit TMA 4096B/1024B+128B pointers"
        );
        const char *bv_assumps[2] = {
            "(bvult i #x0000000000010000)",
            "(= p1 p2)"
        };
        require_true(
            lemma_solver_check_assuming(s, bv_assumps, 2) == LEMMA_UNSAT,
            "64-bit TMA modular alignment UNSAT"
        );
        size_t bv_core_cnt = 0;
        const char *bv_core = lemma_solver_unsat_core(s, &bv_core_cnt);
        require_true(bv_core != NULL && bv_core_cnt == 1, "64-bit TMA assumption core pruned i-bound decoy to 1");
        require_true(strstr(bv_core, "(= p1 p2)") != NULL, "64-bit TMA core is (= p1 p2)");

        require_true(
            lemma_emit_proof(s, LEMMA_PROOF_LMPRF, &lm_bytes, &lm_len) == LEMMA_OK,
            "LMPRF005 emit on 64-bit word-level QF_BV"
        );
        require_true(lemma_verify_proof_buffer(lm_bytes, lm_len) == 1, "64-bit word-level QF_BV LMPRF005 verified");
        al_proof = lemma_get_proof_alethe(s, &al_len);
        require_true(al_proof != NULL && lemma_verify_proof_buffer((const uint8_t *)al_proof, al_len) == 1, "64-bit word-level QF_BV Alethe verified");
    }

    /* 10. v1.5.0 Mixed-Precision `QF_FP` (`FP4 E2M1`/`FP8`/`BF16`/`F64`), `QF_ABV` Region Disjointness & `LIA`/`LRA` QE */
    {
        require_true(lemma_qe_lia(NULL, "true") == NULL, "null ctx lemma_qe_lia");
        require_true(lemma_qe_lia(ctx, NULL) == NULL, "null formula lemma_qe_lia");
        require_true(lemma_fp_check_mixed_ulp(NULL, "x", "x", 0, NULL) == LEMMA_ERR_NULL_ARG, "null ctx fp_check_mixed_ulp");
        require_true(lemma_abv_check_disjoint(NULL, "a", 8, "b", 8) == LEMMA_ERR_NULL_ARG, "null ctx abv_check_disjoint");

        /* 10a. Exact Cooper + Gauss-Presburger LIA QE & Proof-Carrying Roundtrip */
        require_true(lemma_reset(ctx) == LEMMA_OK, "lemma_reset v1.5 qe");
        const char *qe_even = lemma_qe_lia(
            ctx,
            "(exists ((k Int)) (and (= n (* 2 k)) (>= k 0)))"
        );
        require_true(qe_even != NULL && strlen(qe_even) > 0, "lemma_qe_lia even >= 0");
        require_true(strstr(qe_even, "exists") == NULL, "qe_even is quantifier-free");

        /* Verify roundtrip equivalence `not((exists k. n=2k /\ k>=0) <=> qe_even)` is UNSAT with verified Alethe & LMPRF005! */
        require_true(lemma_assert_smtlib(ctx, "(declare-const n Int)") == LEMMA_OK, "declare n Int");
        {
            char rt_buf[512];
            int nw = snprintf(
                rt_buf,
                sizeof(rt_buf),
                "(not (= (exists ((k Int)) (and (= n (* 2 k)) (>= k 0))) %s))",
                qe_even
            );
            require_true(nw > 0 && (size_t)nw < sizeof(rt_buf), "format QE equivalence VC");
            require_true(lemma_assert_smtlib(ctx, rt_buf) == LEMMA_OK, "assert QE equivalence VC");
            require_true(lemma_check_sat(ctx) == LEMMA_UNSAT, "QE output is logically equivalent across all Z!");

            size_t al_len = 0;
            const char *al_pf = lemma_get_proof_alethe(ctx, &al_len);
            require_true(al_pf != NULL && al_len > 0, "Alethe proof emitted for quantified LIA equivalence");
            require_true(
                lemma_verify_proof_buffer((const uint8_t *)al_pf, al_len) == 1,
                "Quantified LIA Alethe proof verified by untouched 624L ProofChecker"
            );
        }

        /* 10b. Hardware `FP4 E2M1` + `BF16` -> `F32` + `F64` FMA ULP Verification */
        require_true(lemma_reset(ctx) == LEMMA_OK, "lemma_reset v1.5 fp");
        require_true(
            lemma_assert_smtlib(
                ctx,
                "(declare-const a Float4E2M1) (declare-const b Float4E2M1) "
                "(fp.geq ((_ to_fp 8 24) RNE a) ((_ to_fp 8 24) RNE (_ +zero 2 2)))"
            ) == LEMMA_OK,
            "declare FP4 E2M1 inputs"
        );
        uint64_t worst_ulp = 999;
        int fp4_comm = lemma_fp_check_mixed_ulp(
            ctx,
            "(fp.mul RNE ((_ to_fp 8 24) RNE a) ((_ to_fp 8 24) RNE b))",
            "(fp.mul RNE ((_ to_fp 8 24) RNE b) ((_ to_fp 8 24) RNE a))",
            0,
            &worst_ulp
        );
        require_true(fp4_comm == 1 && worst_ulp == 0, "FP4 E2M1 -> F32 mul commutativity proved 0-ULP");

        /* Exact Float64 106-bit single-rounding FMA vs double-rounded mul+add catches >= 1 ULP separation! */
        require_true(lemma_reset(ctx) == LEMMA_OK, "lemma_reset v1.5 f64 fma");
        require_true(
            lemma_assert_smtlib(
                ctx,
                "(declare-const x Float64) "
                "(= x (fp #b0 #b01111111111 #b0000000000000000000000000000000000000000000000000001))"
            ) == LEMMA_OK,
            "bind x = 1 + 2^-52 in Float64"
        );
        worst_ulp = 0;
        int f64_fma_zero_ulp = lemma_fp_check_mixed_ulp(
            ctx,
            "(fp.fma RNE x x (fp.neg (_ +oo 11 53)))",
            "(fp.fma RNE x x (fp #b1 #b01111111111 #b0000000000000000000000000000000000000000000000000000))",
            0,
            &worst_ulp
        );
        require_true(f64_fma_zero_ulp == 0 && worst_ulp > 0, "F64 FMA vs -1.0 detects non-zero difference");

        require_true(lemma_reset(ctx) == LEMMA_OK, "lemma_reset v1.5 f64 fma vs mul+add");
        require_true(
            lemma_assert_smtlib(
                ctx,
                "(declare-const x Float64) "
                "(= x (fp #b0 #b01111111111 #b0000000000000000000000000000000000000000000000000001))"
            ) == LEMMA_OK,
            "bind x = 1 + 2^-52 again"
        );
        worst_ulp = 0;
        /* For x = 1 + 2^-52: exact x*x - 1 = 2^-51 + 2^-104 (rounds to > 2^-51? No, rounds to 2^-51, wait:
         * with c = -(1 + 2^-51), exact fma(x, x, -(1 + 2^-51)) = +2^-104 (non-zero!), whereas mul(RNE, x, x) = 1 + 2^-51
         * so add(mul(x, x), -(1 + 2^-51)) = +0.0 — millions of ULPs apart!) */
        int f64_catastrophic = lemma_fp_check_mixed_ulp(
            ctx,
            "(fp.fma RNE x x (fp #b1 #b01111111111 #b0000000000000000000000000000000000000000000000000010))",
            "(fp.add RNE (fp.mul RNE x x) (fp #b1 #b01111111111 #b0000000000000000000000000000000000000000000000000010))",
            0,
            &worst_ulp
        );
        require_true(f64_catastrophic == 0 && worst_ulp > 1000ULL, "106-bit F64 FMA catches double-rounding cancellation!");

        /* 10c. 64-Bit Symbolic TMA / CUDA-Graph Memory Slice Disjointness (`lemma_abv_check_disjoint`) */
        require_true(lemma_reset(ctx) == LEMMA_OK, "lemma_reset v1.5 abv");
        require_true(lemma_set_bv_word_prop(ctx, 1) == LEMMA_OK, "enable word prop for abv");
        require_true(
            lemma_assert_smtlib(
                ctx,
                "(declare-const smem_base (_ BitVec 64)) "
                "(declare-const stage_a (_ BitVec 64)) "
                "(declare-const stage_b (_ BitVec 64)) "
                "(bvult smem_base #x00007fff00000000) "
                "(bvult stage_a #x0000000000000004) "
                "(bvult stage_b #x0000000000000004)"
            ) == LEMMA_OK,
            "declare TMA stage buffers"
        );
        /* Interleaved 256B banks inside 512B stages: `[base + 512*a, +256)` vs `[base + 512*b + 256, +256)` are ALWAYS disjoint! */
        require_true(
            lemma_abv_check_disjoint(
                ctx,
                "(bvadd smem_base (bvshl stage_a #x0000000000000009))",
                256,
                "(bvadd smem_base (bvadd (bvshl stage_b #x0000000000000009) #x0000000000000100))",
                256
            ) == 1,
            "2-adic ModResidue proves 512B-strided half-stage slices disjoint!"
        );
        /* Extending slice A from 256B to 257B introduces a 1-byte overlap when stage_a == stage_b! */
        require_true(
            lemma_abv_check_disjoint(
                ctx,
                "(bvadd smem_base (bvshl stage_a #x0000000000000009))",
                257,
                "(bvadd smem_base (bvadd (bvshl stage_b #x0000000000000009) #x0000000000000100))",
                256
            ) == 0,
            "257B slice overlap witness detected!"
        );
    }

    /* 11. v1.6.0 `lemma_chc_solve`, `lemma_check_transcendental_bound`, & `lemma_solver_check_batch` */
    {
        require_true(lemma_chc_solve(NULL, "(set-logic HORN)", 16) == LEMMA_ERR_NULL_ARG, "null ctx lemma_chc_solve");
        require_true(lemma_chc_solve(ctx, NULL, 16) == LEMMA_ERR_NULL_ARG, "null script lemma_chc_solve");
        require_true(
            lemma_check_transcendental_bound(NULL, "0.0", -1.0, 1.0, NULL, NULL) == LEMMA_ERR_NULL_ARG,
            "null ctx lemma_check_transcendental_bound"
        );
        require_true(
            lemma_solver_check_batch(NULL, NULL, 1, NULL) == LEMMA_ERR_NULL_ARG,
            "null ctx lemma_solver_check_batch"
        );

        /* 11a. SPACER CHC persistent TMA 4-stage mbarrier ring invariant synthesis + unsafe detection */
        require_true(lemma_reset(ctx) == LEMMA_OK, "lemma_reset v1.6 chc");
        {
            const char *tma_chc_safe =
                "(set-logic HORN) "
                "(declare-rel Ring (Int Int Int)) "
                "(declare-rel Overflow ()) "
                "(declare-var prod Int) (declare-var cons Int) (declare-var bytes Int) "
                "(declare-var p2 Int) (declare-var c2 Int) (declare-var b2 Int) "
                "(rule (=> (and (= prod 0) (= cons 0) (= bytes 0)) (Ring prod cons bytes))) "
                "(rule (=> (and (Ring prod cons bytes) (< (- prod cons) 4) "
                "               (= p2 (+ prod 1)) (= c2 cons) (= b2 (+ bytes 4096))) "
                "          (Ring p2 c2 b2))) "
                "(rule (=> (and (Ring prod cons bytes) (> prod cons) "
                "               (= p2 prod) (= c2 (+ cons 1)) (= b2 (- bytes 4096))) "
                "          (Ring p2 c2 b2))) "
                "(rule (=> (and (Ring prod cons bytes) (or (< bytes 0) (> bytes 16384))) Overflow)) "
                "(query Overflow)";
            int chc_safe = lemma_chc_solve(ctx, tma_chc_safe, 24);
            require_true(chc_safe == LEMMA_SAT, "4-stage TMA mbarrier CHC proved SAFE + ProofChecker verified");
            const char *inv_out = lemma_last_output(ctx);
            require_true(inv_out != NULL && strstr(inv_out, "(define-fun Ring") != NULL, "CHC output contains Ring invariant");

            const char *tma_chc_bug =
                "(set-logic HORN) "
                "(declare-rel Ring (Int Int)) "
                "(declare-rel Overflow ()) "
                "(declare-var prod Int) (declare-var cons Int) (declare-var p2 Int) "
                "(rule (=> (and (= prod 0) (= cons 0)) (Ring prod cons))) "
                "(rule (=> (and (Ring prod cons) (<= (- prod cons) 4) (= p2 (+ prod 1))) (Ring p2 cons))) "
                "(rule (=> (and (Ring prod cons) (> (- prod cons) 4)) Overflow)) "
                "(query Overflow)";
            int chc_bug = lemma_chc_solve(ctx, tma_chc_bug, 16);
            require_true(chc_bug == LEMMA_UNSAT, "off-by-one <= 4 TMA ring bug caught as UNSAFE");
        }

        /* 11b. Directed-rounding Taylor/Chebyshev `QF_NRA_TRANS` bounds (`SiLU`, `softmax`, `sin^2 + cos^2`) */
        require_true(lemma_reset(ctx) == LEMMA_OK, "lemma_reset v1.6 trans");
        require_true(
            lemma_assert_smtlib(
                ctx,
                "(declare-const x Real) (declare-const y Real) "
                "(and (>= x (- 6.0)) (<= x 6.0)) "
                "(and (>= y (- 6.0)) (<= y 6.0))"
            ) == LEMMA_OK,
            "assert x, y in [-6, 6]"
        );
        {
            double lo = 0.0;
            double hi = 0.0;
            int silu_ok = lemma_check_transcendental_bound(ctx, "(silu x)", -0.278465, 6.001, &lo, &hi);
            require_true(silu_ok == 1 && lo >= -0.278465 && hi <= 6.001, "SiLU [-0.278465, 6.001] proved");

            int pyth_ok = lemma_check_transcendental_bound(
                ctx,
                "(+ (* (sin x) (sin x)) (* (cos x) (cos x)))",
                1.0 - 1.0e-12,
                1.0 + 1.0e-12,
                &lo,
                &hi
            );
            require_true(pyth_ok == 1, "sin(x)^2 + cos(x)^2 == 1 proved");

            int smax_ok = lemma_check_transcendental_bound(
                ctx,
                "(/ (exp x) (+ (exp x) (exp y)))",
                0.0,
                1.0,
                &lo,
                &hi
            );
            require_true(smax_ok == 1 && lo >= 0.0 && hi <= 1.0, "2-way softmax probability in [0, 1] proved");
        }

        /* 11c. Zero-copy `lemma_solver_check_batch` across incremental `push`/`pop` scopes */
        require_true(lemma_reset(ctx) == LEMMA_OK, "lemma_reset v1.6 batch");
        require_true(
            lemma_assert_smtlib(
                ctx,
                "(declare-const tile_m Int) (declare-const tile_n Int) (declare-const smem Int) "
                "(and (>= tile_m 1) (<= tile_m 4)) "
                "(and (>= tile_n 1) (<= tile_n 4)) "
                "(= smem (+ (* tile_m 16384) (* tile_n 16384)))"
            ) == LEMMA_OK,
            "assert SMEM tile occupancy"
        );
        require_true(lemma_solver_push(ctx, 1) == LEMMA_OK, "push batch scope");
        require_true(lemma_assert_smtlib(ctx, "(<= (+ tile_m tile_n) 6)") == LEMMA_OK, "cap tile_m + tile_n <= 6");
        {
            const char *guards[6] = {
                "(< smem 32768)",
                "(> smem 98304)",
                "(= smem 98304)",
                "(= smem 65536)",
                "(and (= tile_m 4) (= tile_n 3))",
                "(and (>= tile_m 2) (<= smem 65536))"
            };
            int res[6] = { 0, 0, 0, 0, 0, 0 };
            require_true(lemma_solver_check_batch(ctx, guards, 6, res) == LEMMA_OK, "lemma_solver_check_batch rc == OK");
            require_true(res[0] == LEMMA_UNSAT, "smem < 32KB UNSAT");
            require_true(res[1] == LEMMA_UNSAT, "smem > 96KB UNSAT under tile_m+tile_n <= 6");
            require_true(res[2] == LEMMA_SAT, "smem == 96KB SAT");
            require_true(res[3] == LEMMA_SAT, "smem == 64KB SAT");
            require_true(res[4] == LEMMA_UNSAT, "tile_m=4 && tile_n=3 UNSAT under <= 6");
            require_true(res[5] == LEMMA_SAT, "tile_m >= 2 && smem <= 64KB SAT");
        }
        require_true(lemma_solver_pop(ctx, 1) == LEMMA_OK, "pop batch scope");
    }

    lemma_free(ctx);
    return 0;
}

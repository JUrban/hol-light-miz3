(* ========================================================================= *)
(* Proof that the complex exponential map is topologically transitive,       *)
(* following Misiurewicz's original paper "On iterates of e^z".              *)
(* Suggestion of problem and additional advice from Lasse Rempe-Gillen.      *)
(* ========================================================================= *)

needs "Multivariate/cauchy.ml";;

(* ------------------------------------------------------------------------- *)
(* Some preliminaries.                                                       *)
(* ------------------------------------------------------------------------- *)

let HAS_COMPLEX_DERIVATIVE_CEXP_COMPOSE = Miz3_inline.prove
 (`!f z. (f has_complex_derivative f') (at z)
         ==> ((\w. cexp(f w)) has_complex_derivative (f' * cexp(f z))) (at z)`,
  ("@binding:Examples/misiurewicz.ml:13:4:HAS_COMPLEX_DERIVATIVE_CEXP_COMPOSE:0", {miz|parameter f' be real^2;
forall f z.
    (f has_complex_derivative f') (at z)
    ==> ((\w. cexp (f w)) has_complex_derivative f' * cexp (f z))
        (at z)
proof
  let f be real^2->real^2;
  let z be real^2;
  assume (f has_complex_derivative f') (at z) [hyp];
  ((\x. cexp x) has_complex_derivative cexp (f z)) (at (f z)) [sufficient5] by (COMPLEX_DIFF_TAC THEN REWRITE_TAC [COMPLEX_MUL_LID]), hyp;
  (cexp has_complex_derivative cexp (f z)) (at (f z)) [sufficient4] by GEN_REWRITE_TAC ((o) RATOR_CONV LAND_CONV) [GSYM ETA_AX], hyp, sufficient5;
  (f has_complex_derivative f') (at z) /\
  (cexp has_complex_derivative cexp (f z)) (at (f z)) [sufficient3] by ASM_REWRITE_TAC [], hyp, sufficient4;
  (cexp o f has_complex_derivative cexp (f z) * f') (at z) [sufficient2] by MATCH_MP_TAC COMPLEX_DIFF_CHAIN_AT, sufficient3;
  (cexp o f has_complex_derivative f' * cexp (f z)) (at z) [sufficient] by ONCE_REWRITE_TAC [COMPLEX_MUL_SYM], sufficient2;
qed by ONCE_REWRITE_TAC [GSYM o_DEF], sufficient;
|miz}));;

let COMPLEX_DIFFERENTIABLE_CEXP_COMPOSE = Miz3_inline.prove
 (`!f z. f complex_differentiable at z
         ==> (\w. cexp(f w)) complex_differentiable at z`,
  ("@binding:Examples/misiurewicz.ml:22:4:COMPLEX_DIFFERENTIABLE_CEXP_COMPOSE:0", {miz|forall f z.
    f complex_differentiable at z
    ==> (\w. cexp (f w)) complex_differentiable at z by MESON_TAC [complex_differentiable; HAS_COMPLEX_DERIVATIVE_CEXP_COMPOSE];
|miz}));;

let COMPLEX_DERIVATIVE_CEXP_COMPOSE = Miz3_inline.prove
 (`!f z. f complex_differentiable at z
         ==> complex_derivative (\w. cexp(f w)) z =
             complex_derivative f z * cexp(f z)`,
  ("@binding:Examples/misiurewicz.ml:27:4:COMPLEX_DERIVATIVE_CEXP_COMPOSE:0", {miz|forall f z.
    f complex_differentiable at z
    ==> complex_derivative (\w. cexp (f w)) z =
        complex_derivative f z * cexp (f z)
proof
  let f be real^2->real^2;
  let z be real^2;
  assume f complex_differentiable at z [hyp];
  (f has_complex_derivative complex_derivative f z) (at z) [sufficient2] by ASM_REWRITE_TAC [HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE], hyp;
  ((\w. cexp (f w)) has_complex_derivative
   complex_derivative f z * cexp (f z))
  (at z) [sufficient] by MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_CEXP_COMPOSE, sufficient2;
qed by MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE, sufficient;
|miz}));;

let COMPLEX_DIFFERENTIABLE_ITER_CEXP = Miz3_inline.prove
 (`!n z. (ITER n cexp) complex_differentiable at z`,
  ("@binding:Examples/misiurewicz.ml:35:4:COMPLEX_DIFFERENTIABLE_ITER_CEXP:0", {miz|forall n z. ITER n cexp complex_differentiable at z
proof
  forall z. (\x. ITER 0 cexp x) complex_differentiable at z [base] by ASM_SIMP_TAC [ITER; COMPLEX_DIFFERENTIABLE_ID];
  now [step]
    let n be num;
    assume forall z. (\x. ITER n cexp x) complex_differentiable at z [hyp];
    thus forall z. (\x. ITER (SUC n) cexp x) complex_differentiable at z by ASM_SIMP_TAC [ITER; COMPLEX_DIFFERENTIABLE_ID; COMPLEX_DIFFERENTIABLE_CEXP_COMPOSE], hyp;
  end;
  forall n z. (\x. ITER n cexp x) complex_differentiable at z [sufficient] by INDUCT_TAC, base, step;
qed by GEN_REWRITE_TAC ((o) (funpow 2 BINDER_CONV) LAND_CONV) [GSYM ETA_AX], sufficient;
|miz}));;

let CONTINUOUS_ITER_CEXP = Miz3_inline.prove
 (`!n z. (ITER n cexp) continuous at z`,
  ("@binding:Examples/misiurewicz.ml:41:4:CONTINUOUS_ITER_CEXP:0", {miz|forall n z. ITER n cexp continuous at z by SIMP_TAC
  [COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT;
  COMPLEX_DIFFERENTIABLE_ITER_CEXP];
|miz}));;

let HOLOMORPHIC_ON_ITER_CEXP = Miz3_inline.prove
 (`!n s. (ITER n cexp) holomorphic_on s`,
  ("@binding:Examples/misiurewicz.ml:46:4:HOLOMORPHIC_ON_ITER_CEXP:0", {miz|forall n s. ITER n cexp holomorphic_on s by SIMP_TAC
  [HOLOMORPHIC_ON_DIFFERENTIABLE;
  COMPLEX_DIFFERENTIABLE_AT_WITHIN;
  COMPLEX_DIFFERENTIABLE_ITER_CEXP];
|miz}));;

let CONTINUOUS_ON_ITER_CEXP = Miz3_inline.prove
 (`!n s. (ITER n cexp) continuous_on s`,
  ("@binding:Examples/misiurewicz.ml:51:4:CONTINUOUS_ON_ITER_CEXP:0", {miz|forall n s. ITER n cexp continuous_on s by SIMP_TAC [HOLOMORPHIC_ON_IMP_CONTINUOUS_ON; HOLOMORPHIC_ON_ITER_CEXP];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lemma 1.                                                                  *)
(* ------------------------------------------------------------------------- *)

let LEMMA_1 = Miz3_inline.prove
 (`!n z. 1 <= n
         ==> abs(Im(ITER n cexp z)) <= norm(complex_derivative(ITER n cexp) z)`,
  ("@binding:Examples/misiurewicz.ml:59:4:LEMMA_1:0", {miz|!n z. (1 <= n
==> abs (Im (ITER n cexp z)) <=
    norm (complex_derivative (ITER n cexp) z))
proof
  forall z.
      1 <= 0
      ==> abs (Im (ITER 0 cexp z)) <=
          norm (complex_derivative (ITER 0 cexp) z) [base] by REWRITE_TAC [ITER; ARITH];
  now [step]
    let n be num;
    assume forall z.
        1 <= n
        ==> abs (Im (ITER n cexp z)) <=
            norm (complex_derivative (ITER n cexp) z) [hyp];
    thus forall z.
        1 <= SUC n
        ==> abs (Im (ITER (SUC n) cexp z)) <=
            norm (complex_derivative (ITER (SUC n) cexp) z)
    proof
      forall z.
          1 <= SUC n
          ==> abs (Im (cexp (ITER n cexp z))) <=
              norm (complex_derivative (ITER (SUC n) cexp) z) [sufficient]
      proof
        let z be real^2;
        abs (Im (cexp (ITER n cexp z))) <=
        norm (complex_derivative (ITER n cexp) z * cexp (ITER n cexp z)) [sufficient5]
        proof
          cases;
          suppose n = 0 [case_hyp];
          qed by ASM_REWRITE_TAC
            [ITER_POINTLESS;
            I_DEF;
            o_DEF;
            COMPLEX_DERIVATIVE_ID;
            COMPLEX_MUL_LID;
            COMPLEX_NORM_GE_RE_IM], case_hyp;
          suppose ~(n = 0) [case_hyp2];
            forall w. abs (Im (cexp w)) <= abs (Im w) * norm (cexp w) [sufficient9]
            proof
              let w be real^2;
              abs (Im (cexp w)) <= norm (cexp w) * abs (Im w) [sufficient10] by (REWRITE_TAC [IM_CEXP; NORM_CEXP; REAL_ABS_MUL; REAL_ABS_EXP] THEN SIMP_TAC [REAL_LE_LMUL_EQ; REAL_EXP_POS_LT; REAL_ABS_SIN_BOUND_LE]);
            qed by ONCE_REWRITE_TAC [REAL_MUL_SYM], sufficient10;
            forall w. abs (Im (cexp w)) <= abs (Im w) * norm (cexp w) [sufficient8] by POP_ASSUM_LIST (K ALL_TAC), hyp, case_hyp2, sufficient9;
            abs (Im (cexp (ITER n cexp z))) <=
            abs (Im (ITER n cexp z)) * norm (cexp (ITER n cexp z)) [sufficient7] by SPEC_TAC (`ITER n cexp z`, `w:complex`), hyp, case_hyp2, sufficient8;
            abs (Im (cexp (ITER n cexp z))) <=
            abs (Im (ITER n cexp z)) * norm (cexp (ITER n cexp z)) /\
            abs (Im (ITER n cexp z)) * norm (cexp (ITER n cexp z)) <=
            norm (complex_derivative (ITER n cexp) z * cexp (ITER n cexp z)) [sufficient6] by ASM_SIMP_TAC [COMPLEX_NORM_MUL; REAL_LE_RMUL; NORM_POS_LE; LE_1], hyp, case_hyp2, sufficient7;
          qed by TRANS_TAC REAL_LE_TRANS
            `abs(Im(ITER n cexp z)) * norm(cexp (ITER n cexp z))`, hyp, case_hyp2, sufficient6;
        end;
        abs (Im (cexp (ITER n cexp z))) <=
        norm (complex_derivative (\x. cexp (ITER n cexp x)) z) [sufficient4] by ASM_SIMP_TAC
          [COMPLEX_DERIVATIVE_CEXP_COMPOSE; COMPLEX_DIFFERENTIABLE_ITER_CEXP; ETA_AX], hyp, sufficient5;
        abs (Im (cexp (ITER n cexp z))) <=
        norm (complex_derivative (\x. ITER (SUC n) cexp x) z) [sufficient3] by REWRITE_TAC [ITER], sufficient4;
        abs (Im (cexp (ITER n cexp z))) <=
        norm (complex_derivative (ITER (SUC n) cexp) z) [sufficient2] by GEN_REWRITE_TAC ((o) ((o) RAND_CONV RAND_CONV) LAND_CONV) [GSYM ETA_AX], hyp, sufficient3;
      qed by DISCH_THEN (K ALL_TAC), hyp, sufficient2;
    qed by REWRITE_TAC [ITER; ARITH], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lemma 2 (two parts)                                                       *)
(* ------------------------------------------------------------------------- *)

let LEMMA_2a = Miz3_inline.prove
 (`!z. abs(Im z) <= pi / &3 ==> Re(cexp z) >= Re z + (&1 - log(&2))`,
  ("@binding:Examples/misiurewicz.ml:83:4:LEMMA_2a:0", {miz|forall z. abs (Im z) <= pi / &3 ==> Re (cexp z) >= Re z + &1 - log (&2)
proof
  let z be real^2;
  assume abs (Im z) <= pi / &3 [hyp];
  Re z + &1 - log (&2) <= exp (Re z) / &2 /\
  exp (Re z) / &2 <= exp (Re z) * cos (Im z) [sufficient2]
  proof
    thus Re z + &1 - log (&2) <= exp (Re z) / &2
    proof
      set x = Re z - log (&2);
      Re z - log (&2) = x [fold] by REFL_TAC;
      (x + log (&2)) + &1 - log (&2) <= (exp x * &2) / &2 [sufficient8] by REWRITE_TAC
        [REAL_EXP_LE_X;
        REAL_ARITH `(x + l) + &1 - l <= (e * &2) / &2 <=> &1 + x <= e`];
      (x + log (&2)) + &1 - log (&2) <= exp (x + log (&2)) / &2 [sufficient7] by SIMP_TAC [REAL_EXP_ADD; EXP_LOG; REAL_OF_NUM_LT; ARITH], hyp, fold, sufficient8;
    qed by FIRST_ASSUM
      ((o) SUBST1_TAC
         (MATCH_MP (REAL_ARITH `z - l:real = x ==> z = x + l`))), hyp, fold, sufficient7;
    thus exp (Re z) / &2 <= exp (Re z) * cos (Im z)
    proof
      &0 <= pi / &3 /\ pi / &3 <= pi /\ &0 <= abs (Im z) /\ abs (Im z) <= pi [first] by ASM_REAL_ARITH_TAC, hyp;
      cos (pi / &3) <= cos (Im z) ==> inv (&2) <= cos (Im z) [second]
      proof
        inv (&2) <= cos (pi / &3) [sufficient6] by (REWRITE_TAC [COS_PI3] THEN CONV_TAC REAL_RAT_REDUCE_CONV), hyp;
      qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] REAL_LE_TRANS), sufficient6;
      (&0 <= pi / &3 /\ pi / &3 <= pi /\ &0 <= abs (Im z) /\ abs (Im z) <= pi
       ==> cos (pi / &3) <= cos (Im z))
      ==> inv (&2) <= cos (Im z) [sufficient5] by ANTS_TAC, hyp, first, second;
      (&0 <= pi / &3 /\ pi / &3 <= pi /\ &0 <= abs (Im z) /\ abs (Im z) <= pi
       ==> (cos (pi / &3) <= cos (abs (Im z)) <=> abs (Im z) <= pi / &3))
      ==> inv (&2) <= cos (Im z) [sufficient4] by ASM_REWRITE_TAC [COS_ABS], hyp, sufficient5;
      inv (&2) <= cos (Im z) [sufficient3] by MP_TAC (ISPECL [`pi / &3`; `abs(Im z)`] COS_MONO_LE_EQ), hyp, sufficient4;
    qed by SIMP_TAC [real_div; REAL_LE_LMUL_EQ; REAL_EXP_POS_LT], hyp, sufficient3;
  end;
  Re z + &1 - log (&2) <= exp (Re z) * cos (Im z) [sufficient] by TRANS_TAC REAL_LE_TRANS `exp(Re z) / &2`, hyp, sufficient2;
qed by REWRITE_TAC [RE_CEXP; real_ge], sufficient;
|miz}));;

let LEMMA_2b = Miz3_inline.prove
 (`!z. ~(real z) ==> ?n. abs(Im(ITER n cexp z)) > pi / &3`,
  ("@binding:Examples/misiurewicz.ml:101:4:LEMMA_2b:0", {miz|!z.
    ~real z
    ==> (?n.
             real_gt (real_abs (Im (ITER n cexp z)))
             (real_div pi (real_of_num 3))) [1]
proof
  let z be real^2;
  assume ~real z [2];
  (!n.
       real_le (real_abs (Im (ITER n cexp z)))
       (real_div pi (real_of_num 3)))
  ==> F [3]
  proof
    assume !n.
               real_le (real_abs (Im (ITER n cexp z)))
               (real_div pi (real_of_num 3)) [4];
    !n.
    real_ge (real_abs (Im (ITER (n + 1) cexp z)))
    (real_mul
    (real_mul (real_div (real_of_num 2) (real_of_num 5))
    (exp (Re (ITER n cexp z))))
    (real_abs (Im (ITER n cexp z)))) [5]
    proof
      let n be num;
      !x.
          real_le x (real_div pi (real_of_num 3))
          ==> real_le (real_of_num 0) x
          ==> real_le
              (real_mul (real_div (real_of_num 2) (real_of_num 5)) x)
              (sin x) [6]
      proof
        let x be real;
        assume real_le x (real_div pi (real_of_num 3)) [7];
        assume real_le (real_of_num 0) x [8];
        real_le
        (real_abs
        (real_sub pi
        (real_div (real_of_num 13493037705) (real_of_num 4294967296))))
        (real_inv (real_pow (real_of_num 2) 32))
        ==> real_le (real_of_num 0) pi /\
            real_le pi (real_div (real_of_num 16) (real_of_num 5)) [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),2,8,7;
        real_le (real_of_num 0) pi /\
        real_le pi (real_div (real_of_num 16) (real_of_num 5)) [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC PI_APPROX_32),2,8,7,9;
        real_le (real_pow pi 2)
        (real_pow (real_div (real_of_num 16) (real_of_num 5)) 2) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_LE2),2,8,7,10;
        real_le
        (real_pow (real_div (real_of_num 16) (real_of_num 5)) 2)
        (real_mul (real_of_num 9)
        (real_mul (real_of_num 2)
        (real_sub (real_of_num 1)
        (real_div (real_of_num 2) (real_of_num 5))))) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC REAL_RAT_REDUCE_CONV),2,8,7;
        real_le (real_pow pi 2)
        (real_pow (real_div (real_of_num 16) (real_of_num 5)) 2) /\
        real_le
        (real_pow (real_div (real_of_num 16) (real_of_num 5)) 2)
        (real_mul (real_of_num 9)
        (real_mul (real_of_num 2)
        (real_sub (real_of_num 1)
        (real_div (real_of_num 2) (real_of_num 5))))) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),2,8,7,11,12;
        real_le (real_pow pi 2)
        (real_mul (real_of_num 9)
        (real_mul (real_of_num 2)
        (real_sub (real_of_num 1)
        (real_div (real_of_num 2) (real_of_num 5))))) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC REAL_LE_TRANS (parse_term "(&16 / &5) pow 2")),2,8,7,13;
        real_le (real_pow x 2)
        (real_pow (real_div pi (real_of_num 3)) 2) /\
        real_le (real_pow (real_div pi (real_of_num 3)) 2)
        (real_mul (real_of_num 2)
        (real_sub (real_of_num 1)
        (real_div (real_of_num 2) (real_of_num 5)))) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_POW_LE2;
  REAL_ARITH (parse_term "(pi / &3) pow 2 <= a <=> pi pow 2 <= &9 * a")]),2,8,7,14;
        real_le (real_pow x 2)
        (real_mul (real_of_num 2)
        (real_sub (real_of_num 1)
        (real_div (real_of_num 2) (real_of_num 5)))) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRANS_TAC REAL_LE_TRANS (parse_term "(pi / &3) pow 2")),2,8,7,15;
        real_le (real_of_num 0) x /\
        real_le (real_pow x 2)
        (real_mul (real_of_num 2)
        (real_sub (real_of_num 1)
        (real_div (real_of_num 2) (real_of_num 5)))) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),2,8,7,16;
        real_le (real_mul x (real_pow x 2))
        (real_mul x
        (real_mul (real_of_num 2)
        (real_sub (real_of_num 1)
        (real_div (real_of_num 2) (real_of_num 5))))) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),2,8,7,17;
        real_le (real_div (real_pow (real_abs x) 3) (real_of_num 2))
        (real_mul
         (real_sub (real_of_num 1)
         (real_div (real_of_num 2) (real_of_num 5)))
        x) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [real_abs;
  REAL_ARITH
    (parse_term "x pow 3 / &2 <= a * x <=> x * x pow 2 <= x * &2 * a")]),2,8,7,18;
        real_le
        (real_abs (real_sub (sin x) (real_div x (real_of_num 1))))
        (real_div (real_pow (real_abs x) 3) (real_of_num 2))
        ==> real_le
            (real_mul (real_div (real_of_num 2) (real_of_num 5)) x)
            (sin x) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "e <= (&1 - a) * x ==> abs(sin x - x / &1) <= e ==> a * x <= sin x"))),2,8,7,19;
        real_le
        (vector_norm
        (vector_sub (Cx (sin x))
        (complex_mul (Cx (real_of_num 1))
        (complex_div (Cx x) (Cx (real_of_num 1))))))
        (real_mul (real_of_num 1)
        (real_div (real_pow (vector_norm (Cx x)) 3) (real_of_num 2)))
        ==> real_le
            (real_mul (real_div (real_of_num 2) (real_of_num 5)) x)
            (sin x) [21] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [GSYM CX_DIV;
  GSYM CX_POW;
  GSYM CX_MUL;
  GSYM CX_SUB;
  GSYM CX_ADD;
  GSYM CX_NEG;
  COMPLEX_NORM_CX;
  REAL_MUL_LID]),2,8,7,20;
        real_le
        (vector_norm
        (vector_sub (Cx (sin x))
        (complex_mul (complex_pow (vector_neg (Cx (real_of_num 1))) 0)
        (complex_div (complex_pow (Cx x) 1) (Cx (real_of_num 1))))))
        (real_mul (real_of_num 1)
        (real_div (real_pow (vector_norm (Cx x)) 3) (real_of_num 2)))
        ==> real_le
            (real_mul (real_div (real_of_num 2) (real_of_num 5)) x)
            (sin x) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [complex_pow; COMPLEX_POW_1]),2,8,7,21;
        real_le
        (vector_norm
        (vector_sub (csin (Cx x))
        (complex_mul (complex_pow (vector_neg (Cx (real_of_num 1))) 0)
        (complex_div (complex_pow (Cx x) 1) (Cx (real_of_num 1))))))
        (real_mul (exp (real_abs (Im (Cx x))))
        (real_div (real_pow (vector_norm (Cx x)) 3) (real_of_num 2)))
        ==> real_le
            (real_mul (real_div (real_of_num 2) (real_of_num 5)) x)
            (sin x) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IM_CX; REAL_ABS_NUM; REAL_EXP_0; GSYM CX_SIN]),2,8,7,22;
        real_le
        (vector_norm
        (vector_sub (csin (Cx x))
        (complex_mul (complex_pow (vector_neg (Cx (real_of_num 1))) 0)
        (complex_div (complex_pow (Cx x) (2 * 0 + 1))
        (Cx (real_of_num (FACT (2 * 0 + 1))))))))
        (real_mul (exp (real_abs (Im (Cx x))))
        (real_div (real_pow (vector_norm (Cx x)) (2 * 0 + 3))
        (real_of_num (FACT (2 * 0 + 2)))))
        ==> real_le
            (real_mul (real_div (real_of_num 2) (real_of_num 5)) x)
            (sin x) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC NUM_REDUCE_CONV),2,8,7,23;
        real_le
        (vector_norm
        (vector_sub (csin (Cx x))
        (vsum (0..0)
        (\k.
             complex_mul
             (complex_pow (vector_neg (Cx (real_of_num 1))) k)
             (complex_div (complex_pow (Cx x) (2 * k + 1))
             (Cx (real_of_num (FACT (2 * k + 1)))))))))
        (real_mul (exp (real_abs (Im (Cx x))))
        (real_div (real_pow (vector_norm (Cx x)) (2 * 0 + 3))
        (real_of_num (FACT (2 * 0 + 2)))))
        ==> real_le
            (real_mul (real_div (real_of_num 2) (real_of_num 5)) x)
            (sin x) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [VSUM_SING_NUMSEG]),2,8,7,24;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPECL [parse_term "0"; parse_term "Cx x"] TAYLOR_CSIN)),2,8,7,25;
      !x.
          real_le (real_of_num 0) x
          ==> real_le x (real_div pi (real_of_num 3))
          ==> real_le
              (real_mul (real_div (real_of_num 2) (real_of_num 5)) x)
              (sin x) [26]
        by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),2,6;
      !x.
          real_le (real_of_num 0) x
          ==> real_le (real_abs x) (real_div pi (real_of_num 3))
          ==> real_le
              (real_mul (real_div (real_of_num 2) (real_of_num 5))
              (real_abs x))
              (real_abs (sin x)) [27] by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC
  [real_abs;
  SIN_POS_PI_LE;
  REAL_ARITH (parse_term "&0 <= x /\\ x <= pi / &3 ==> x <= pi")]),2,26;
      (!x.
           (real_le (real_abs (real_neg x))
            (real_div pi (real_of_num 3))
            ==> real_le
                (real_mul (real_div (real_of_num 2) (real_of_num 5))
                (real_abs (real_neg x)))
                (real_abs (sin (real_neg x)))) =
           (real_le (real_abs x) (real_div pi (real_of_num 3))
            ==> real_le
                (real_mul (real_div (real_of_num 2) (real_of_num 5))
                (real_abs x))
                (real_abs (sin x)))) /\
      (!x.
           real_le (real_of_num 0) x
           ==> real_le (real_abs x) (real_div pi (real_of_num 3))
           ==> real_le
               (real_mul (real_div (real_of_num 2) (real_of_num 5))
               (real_abs x))
               (real_abs (sin x))) [28]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SIN_NEG; REAL_ABS_NEG]),2,27;
      !x.
          real_le (real_abs x) (real_div pi (real_of_num 3))
          ==> real_le
              (real_mul (real_div (real_of_num 2) (real_of_num 5))
              (real_abs x))
              (real_abs (sin x)) [29]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (MESON [REAL_LE_NEGTOTAL]
     (parse_term "(!x. P(--x) <=> P x) /\\ (!x. &0 <= x ==> P x) ==> !x. P x"))),2,28;
      real_le (real_abs (Im (ITER n cexp z)))
      (real_div pi (real_of_num 3))
      ==> real_le
          (real_mul (real_div (real_of_num 2) (real_of_num 5))
          (real_abs (Im (ITER n cexp z))))
          (real_abs (sin (Im (ITER n cexp z)))) [30]
        by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "Im(ITER n cexp z)"), (parse_term "x:real"))),2,29;
      real_le
      (real_mul (real_div (real_of_num 2) (real_of_num 5))
      (real_abs (Im (ITER n cexp z))))
      (real_abs (sin (Im (ITER n cexp z)))) [31]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "n:num")))),2,4,30;
      real_le
      (real_mul (exp (Re (ITER n cexp z)))
      (real_mul (real_div (real_of_num 2) (real_of_num 5))
      (real_abs (Im (ITER n cexp z)))))
      (real_mul (exp (Re (ITER n cexp z)))
      (real_abs (sin (Im (ITER n cexp z))))) [32]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [REAL_LE_LMUL_EQ; REAL_EXP_POS_LT]),2,4,31;
      real_ge
      (real_mul (exp (Re (ITER n cexp z)))
      (real_abs (sin (Im (ITER n cexp z)))))
      (real_mul
       (real_mul (real_div (real_of_num 2) (real_of_num 5))
       (exp (Re (ITER n cexp z))))
      (real_abs (Im (ITER n cexp z)))) [33]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [REAL_ARITH (parse_term "e * x >= (y * e) * z <=> e * y * z <= e * x")]),2,4,32;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ITER; GSYM ADD1; IM_CEXP; REAL_ABS_EXP; REAL_ABS_MUL]),2,4,33;
    (!n.
    real_ge (real_abs (Im (ITER (n + 1) cexp z)))
    (real_mul
    (real_mul (real_div (real_of_num 2) (real_of_num 5))
    (exp (Re (ITER n cexp z))))
    (real_abs (Im (ITER n cexp z)))))
    ==> F [34]
    proof
      assume !n.
                 real_ge (real_abs (Im (ITER (n + 1) cexp z)))
                 (real_mul
                  (real_mul (real_div (real_of_num 2) (real_of_num 5))
                  (exp (Re (ITER n cexp z))))
                 (real_abs (Im (ITER n cexp z)))) [35];
      ~(Im (ITER 0 cexp z) = (real_of_num 0)) [36]
        by MIZ3_HOL_CONTEXT [""; ""; "*"] (ASM_MESON_TAC [ITER; real]),2,4,35;
      !n.
          ~(Im (ITER n cexp z) = (real_of_num 0))
          ==> ~(Im (ITER (SUC n) cexp z) = (real_of_num 0)) [37]
      proof
        let n be num;
        assume ~(Im (ITER n cexp z) = (real_of_num 0)) [38];
        Im (ITER (n + 1) cexp z) = (real_of_num 0)
        ==> real_lt (real_of_num 0)
            (real_mul
             (real_mul (real_div (real_of_num 2) (real_of_num 5))
             (exp (Re (ITER n cexp z))))
            (real_abs (Im (ITER n cexp z)))) [39]
        proof
          assume Im (ITER (n + 1) cexp z) = (real_of_num 0) [40];
          real_lt (real_of_num 0)
          (real_div (real_of_num 2) (real_of_num 5)) [41]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (CONV_TAC REAL_RAT_REDUCE_CONV),2,4,38,40;
          real_lt (real_of_num 0) (exp (Re (ITER n cexp z))) [42]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [GSYM REAL_ABS_NZ; REAL_EXP_POS_LT]),2,4,38,40;
          real_lt (real_of_num 0) (real_abs (Im (ITER n cexp z))) [43]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [GSYM REAL_ABS_NZ; REAL_EXP_POS_LT]),2,4,38,40;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 3 (REPEAT (then_ (MATCH_MP_TAC REAL_LT_MUL) CONJ_TAC)),2,4,38,40,41,42,43;
        ~ ~(Im (ITER (SUC n) cexp z) = (real_of_num 0))
        ==> ~real_ge (real_abs (Im (ITER (n + 1) cexp z)))
             (real_mul
              (real_mul (real_div (real_of_num 2) (real_of_num 5))
              (exp (Re (ITER n cexp z))))
             (real_abs (Im (ITER n cexp z)))) [44]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [ADD1; real_ge; REAL_NOT_LE; REAL_ABS_NUM]),2,4,38,39;
        real_ge (real_abs (Im (ITER (n + 1) cexp z)))
        (real_mul
         (real_mul (real_div (real_of_num 2) (real_of_num 5))
         (exp (Re (ITER n cexp z))))
        (real_abs (Im (ITER n cexp z))))
        ==> ~(Im (ITER (SUC n) cexp z) = (real_of_num 0)) [45]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM]),2,4,38,44;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; "*"; ""] 1 (REMOVE_THEN "*" ((o) MP_TAC (SPEC (parse_term "n:num")))),2,4,35,38,45;
      !n. ~(Im (ITER n cexp z) = (real_of_num 0)) [46]
        by MIZ3_HOL_BRANCHES [""; ""; "*"] 2 (INDUCT_TAC),2,4,35,36,37;
      !n. real_lt (real_of_num 0) (real_abs (Im (ITER n cexp z))) [47]
        by MIZ3_HOL_BRANCHES [""; ""; "*"] 1 (REWRITE_TAC [GSYM REAL_ABS_NZ]),2,4,35,46;
      (!n. real_lt (real_of_num 0) (real_abs (Im (ITER n cexp z))))
      ==> F [48]
      proof
        assume !n.
                   real_lt (real_of_num 0)
                   (real_abs (Im (ITER n cexp z))) [49];
        real_le
        (real_abs
        (real_sub (log (real_of_num 2))
        (real_div (real_of_num 2977044471) (real_of_num 4294967296))))
        (real_inv (real_pow (real_of_num 2) 32))
        ==> real_lt (real_of_num 0)
            (real_sub (real_of_num 1) (log (real_of_num 2))) [50]
          by MIZ3_HOL_CONTEXT [""; ""; "*"; ""] (REAL_ARITH_TAC),2,4,35,49;
        real_lt (real_of_num 0)
        (real_sub (real_of_num 1) (log (real_of_num 2))) [51]
          by MIZ3_HOL_BRANCHES [""; ""; "*"; ""] 1 (MP_TAC LOG2_APPROX_32),2,4,35,49,50;
        !N.
            real_lt (real_sub (log (real_of_num 5)) (Re z))
            (real_mul (real_of_num N)
            (real_sub (real_of_num 1) (log (real_of_num 2))))
            ==> (!n'.
                     N <= n'
                     ==> real_ge (real_abs (Im (ITER (n' + 1) cexp z)))
                         (real_mul (real_of_num 2)
                         (real_abs (Im (ITER n' cexp z))))) [52]
        proof
          let N be num;
          real_lt (real_sub (log (real_of_num 5)) (Re z))
          (real_mul (real_of_num N)
          (real_sub (real_of_num 1) (log (real_of_num 2))))
          ==> (!n'.
                   N <= n'
                   ==> real_ge (real_abs (Im (ITER (n' + 1) cexp z)))
                       (real_mul (real_of_num 2)
                       (real_abs (Im (ITER n' cexp z))))) [53]
          proof
            assume real_lt (real_sub (log (real_of_num 5)) (Re z))
                   (real_mul (real_of_num N)
                   (real_sub (real_of_num 1) (log (real_of_num 2)))) [54];
            !n.
                N <= n
                ==> real_ge (real_abs (Im (ITER (n + 1) cexp z)))
                    (real_mul (real_of_num 2)
                    (real_abs (Im (ITER n cexp z)))) [55]
            proof
              let n be num;
              N <= n
              ==> real_ge (real_abs (Im (ITER (n + 1) cexp z)))
                  (real_mul (real_of_num 2)
                  (real_abs (Im (ITER n cexp z)))) [56]
              proof
                assume N <= n [57];
                real_le (log (real_of_num 5))
                (real_add (Re z)
                (real_mul (real_of_num N)
                (real_sub (real_of_num 1) (log (real_of_num 2))))) [58]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),2,4,49,54,57;
                real_le
                (real_abs
                (real_sub (log (real_of_num 2))
                (real_div (real_of_num 2977044471)
                (real_of_num 4294967296))))
                (real_inv (real_pow (real_of_num 2) 32))
                ==> real_le (real_of_num 0)
                    (real_sub (real_of_num 1) (log (real_of_num 2))) [59]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REAL_ARITH_TAC),2,4,49,54,57;
                real_le (real_of_num 0)
                (real_sub (real_of_num 1) (log (real_of_num 2))) [60]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC LOG2_APPROX_32),2,4,49,54,57,59;
                real_le (real_of_num N) (real_of_num n) /\
                real_le (real_of_num 0)
                (real_sub (real_of_num 1) (log (real_of_num 2))) [61]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_OF_NUM_LE]),2,4,49,54,57,60;
                real_le
                (real_mul (real_of_num N)
                (real_sub (real_of_num 1) (log (real_of_num 2))))
                (real_mul (real_of_num n)
                (real_sub (real_of_num 1) (log (real_of_num 2)))) [62]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_RMUL),2,4,49,54,57,61;
                real_le
                (real_add (Re z)
                (real_mul (real_of_num N)
                (real_sub (real_of_num 1) (log (real_of_num 2)))))
                (real_add (Re z)
                (real_mul (real_of_num n)
                (real_sub (real_of_num 1) (log (real_of_num 2))))) [63]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_LE_LADD]),2,4,49,54,57,62;
                real_le
                (real_add (Re z)
                (real_mul (real_of_num 0)
                (real_sub (real_of_num 1) (log (real_of_num 2)))))
                (Re (ITER 0 cexp z)) [64]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [ITER; REAL_MUL_LZERO; REAL_ADD_RID; REAL_LE_REFL]),2,4,49,54,57;
                !m.
                    real_le
                    (real_add (Re z)
                    (real_mul (real_of_num m)
                    (real_sub (real_of_num 1) (log (real_of_num 2)))))
                    (Re (ITER m cexp z))
                    ==> real_le
                        (real_add (Re z)
                        (real_mul (real_of_num (SUC m))
                        (real_sub (real_of_num 1)
                        (log (real_of_num 2)))))
                        (Re (ITER (SUC m) cexp z)) [65]
                proof
                  let m be num;
                  assume real_le
                         (real_add (Re z)
                         (real_mul (real_of_num m)
                         (real_sub (real_of_num 1)
                         (log (real_of_num 2)))))
                         (Re (ITER m cexp z)) [66];
                  real_le (real_abs (Im (ITER m cexp z)))
                  (real_div pi (real_of_num 3)) [67]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),2,4,49,54,57;
                  real_ge (Re (cexp (ITER m cexp z)))
                  (real_add (Re (ITER m cexp z))
                  (real_sub (real_of_num 1) (log (real_of_num 2)))) [68]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LEMMA_2a),2,4,49,54,57,67;
                  real_ge (Re (ITER (SUC m) cexp z))
                  (real_add (Re (ITER m cexp z))
                  (real_sub (real_of_num 1) (log (real_of_num 2)))) [69]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [ITER]),2,4,49,54,57,68;
                  real_le
                  (real_add (Re z)
                  (real_mul (real_add (real_of_num m) (real_of_num 1))
                  (real_sub (real_of_num 1) (log (real_of_num 2)))))
                  (Re (ITER (SUC m) cexp z)) [70]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP
        (REAL_ARITH
           (parse_term
              "z + m * l <= n ==> s >= n + l ==> z + (m + &1) * l <= s"))))),2,4,49,54,57,66,69;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_SUC]),2,4,49,54,57,66,70;
                !m.
                    real_le
                    (real_add (Re z)
                    (real_mul (real_of_num m)
                    (real_sub (real_of_num 1) (log (real_of_num 2)))))
                    (Re (ITER m cexp z)) [71]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (INDUCT_TAC),2,4,49,54,57,64,65;
                real_le
                (real_add (Re z)
                (real_mul (real_of_num n)
                (real_sub (real_of_num 1) (log (real_of_num 2)))))
                (Re (ITER n cexp z)) [72]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "m:num"))),2,4,49,54,57,71;
                real_le
                (real_add (Re z)
                (real_mul (real_of_num N)
                (real_sub (real_of_num 1) (log (real_of_num 2)))))
                (real_add (Re z)
                (real_mul (real_of_num n)
                (real_sub (real_of_num 1) (log (real_of_num 2))))) /\
                real_le
                (real_add (Re z)
                (real_mul (real_of_num n)
                (real_sub (real_of_num 1) (log (real_of_num 2)))))
                (Re (ITER n cexp z)) [73]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),2,4,49,54,57,63,72;
                real_le
                (real_add (Re z)
                (real_mul (real_of_num N)
                (real_sub (real_of_num 1) (log (real_of_num 2)))))
                (Re (ITER n cexp z)) [74]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (TRANS_TAC REAL_LE_TRANS (parse_term "Re z + &n * (&1 - log(&2))")),2,4,49,54,57,73;
                real_le (log (real_of_num 5))
                (real_add (Re z)
                (real_mul (real_of_num N)
                (real_sub (real_of_num 1) (log (real_of_num 2))))) /\
                real_le
                (real_add (Re z)
                (real_mul (real_of_num N)
                (real_sub (real_of_num 1) (log (real_of_num 2)))))
                (Re (ITER n cexp z)) [75]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),2,4,49,54,57,58,74;
                real_le (log (real_of_num 5)) (Re (ITER n cexp z)) [76]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (TRANS_TAC REAL_LE_TRANS (parse_term "Re z + &N * (&1 - log(&2))")),2,4,49,54,57,75;
                real_le (exp (log (real_of_num 5)))
                (exp (Re (ITER n cexp z))) [77]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_EXP_MONO_LE]),2,4,49,54,57,76;
                real_le (real_of_num 5) (exp (Re (ITER n cexp z))) [78]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SYM (MATCH_MP EXP_LOG (REAL_ARITH (parse_term "&0 < &5")))]),2,4,49,54,57,77;
                real_le (real_of_num 5) (exp (Re (ITER n cexp z))) /\
                real_le (real_of_num 0) (real_abs (Im (ITER n cexp z))) [79]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_POS]),2,4,49,54,57,78;
                real_le
                (real_mul (real_of_num 5)
                (real_abs (Im (ITER n cexp z))))
                (real_mul (exp (Re (ITER n cexp z)))
                (real_abs (Im (ITER n cexp z)))) [80]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_RMUL),2,4,49,54,57,79;
                real_ge (real_abs (Im (ITER (n + 1) cexp z)))
                (real_mul
                 (real_mul (real_div (real_of_num 2) (real_of_num 5))
                 (exp (Re (ITER n cexp z))))
                (real_abs (Im (ITER n cexp z))))
                ==> real_ge (real_abs (Im (ITER (n + 1) cexp z)))
                    (real_mul (real_of_num 2)
                    (real_abs (Im (ITER n cexp z)))) [81]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term "&5 * b <= u * v ==> x >= (&2 / &5 * u) * v ==> x >= &2 * b"))),2,4,49,54,57,80;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; "*"; ""; ""; ""] 1 (REMOVE_THEN "*" ((o) MP_TAC (SPEC (parse_term "n:num")))),2,4,35,49,54,57,81;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; "*"; ""; ""] 1 (DISCH_TAC),2,4,35,49,54,56;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; "*"; ""; ""] 1 (X_GEN_TAC (parse_term "n:num")),2,4,35,49,54,55;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; "*"; ""] 1 (DISCH_TAC),2,4,35,49,53;
        !n.
            real_lt (real_sub (log (real_of_num 5)) (Re z))
            (real_mul (real_of_num n)
            (real_sub (real_of_num 1) (log (real_of_num 2))))
            ==> (!n'.
                     n <= n'
                     ==> real_ge (real_abs (Im (ITER (n' + 1) cexp z)))
                         (real_mul (real_of_num 2)
                         (real_abs (Im (ITER n' cexp z))))) [82]
          by MIZ3_HOL_BRANCHES [""; ""; "*"; ""] 1 (X_GEN_TAC (parse_term "N:num")),2,4,35,49,52;
        (?n.
             real_lt (real_sub (log (real_of_num 5)) (Re z))
             (real_mul (real_of_num n)
             (real_sub (real_of_num 1) (log (real_of_num 2)))))
        ==> (?N.
                 !n.
                     N <= n
                     ==> real_ge (real_abs (Im (ITER (n + 1) cexp z)))
                         (real_mul (real_of_num 2)
                         (real_abs (Im (ITER n cexp z))))) [83]
          by MIZ3_HOL_BRANCHES [""; ""; "*"; ""] 1 (MATCH_MP_TAC MONO_EXISTS),2,4,35,49,82;
        (!y.
             ?n.
                 real_lt y
                 (real_mul (real_of_num n)
                 (real_sub (real_of_num 1) (log (real_of_num 2)))))
        ==> (?N.
                 !n.
                     N <= n
                     ==> real_ge (real_abs (Im (ITER (n + 1) cexp z)))
                         (real_mul (real_of_num 2)
                         (real_abs (Im (ITER n cexp z))))) [84]
          by MIZ3_HOL_BRANCHES [""; ""; "*"; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "log(&5) - Re z")))),2,4,35,49,83;
        (real_lt (real_of_num 0)
         (real_sub (real_of_num 1) (log (real_of_num 2)))
         ==> (!y.
                  ?n.
                      real_lt y
                      (real_mul (real_of_num n)
                      (real_sub (real_of_num 1) (log (real_of_num 2))))))
        ==> (?N.
                 !n.
                     N <= n
                     ==> real_ge (real_abs (Im (ITER (n + 1) cexp z)))
                         (real_mul (real_of_num 2)
                         (real_abs (Im (ITER n cexp z))))) [85]
          by MIZ3_HOL_BRANCHES [""; ""; "*"; ""] 2 (ANTS_TAC),2,4,35,49,51,84;
        ?N.
            !n.
                N <= n
                ==> real_ge (real_abs (Im (ITER (n + 1) cexp z)))
                    (real_mul (real_of_num 2)
                    (real_abs (Im (ITER n cexp z)))) [86]
          by MIZ3_HOL_BRANCHES [""; ""; "*"; ""] 1 (MP_TAC (ISPEC (parse_term "&1 - log(&2)") REAL_ARCH)),2,4,35,49,85;
        !N.
            (!n.
                 N <= n
                 ==> real_ge (real_abs (Im (ITER (n + 1) cexp z)))
                     (real_mul (real_of_num 2)
                     (real_abs (Im (ITER n cexp z)))))
            ==> F [87]
        proof
          let N be num;
          assume !n.
                     N <= n
                     ==> real_ge (real_abs (Im (ITER (n + 1) cexp z)))
                         (real_mul (real_of_num 2)
                         (real_abs (Im (ITER n cexp z)))) [88];
          !d.
              real_lt (real_div pi (real_of_num 3))
              (real_mul (real_pow (real_of_num 2) d)
              (real_abs (Im (ITER N cexp z))))
              ==> ~(!n.
                        real_le (real_abs (Im (ITER n cexp z)))
                        (real_div pi (real_of_num 3))) [89]
          proof
            let d be num;
            assume real_lt (real_div pi (real_of_num 3))
                   (real_mul (real_pow (real_of_num 2) d)
                   (real_abs (Im (ITER N cexp z)))) [90];
            real_le
            (real_mul (real_pow (real_of_num 2) 0)
            (real_abs (Im (ITER N cexp z))))
            (real_abs (Im (ITER (N + 0) cexp z))) [91]
              by MIZ3_HOL_CONTEXT [""; "*"; ""; ""] (REWRITE_TAC [ADD_CLAUSES; real_pow; REAL_MUL_LID; REAL_LE_REFL]),2,35,49,88;
            !m.
                real_le
                (real_mul (real_pow (real_of_num 2) m)
                (real_abs (Im (ITER N cexp z))))
                (real_abs (Im (ITER (N + m) cexp z)))
                ==> real_le
                    (real_mul (real_pow (real_of_num 2) (SUC m))
                    (real_abs (Im (ITER N cexp z))))
                    (real_abs (Im (ITER (N + SUC m) cexp z))) [92]
            proof
              let m be num;
              assume real_le
                     (real_mul (real_pow (real_of_num 2) m)
                     (real_abs (Im (ITER N cexp z))))
                     (real_abs (Im (ITER (N + m) cexp z))) [93];
              N <= N + m [94]
                by MIZ3_HOL_CONTEXT [""; "*"; ""] (REWRITE_TAC [LE_ADD]),2,35,49;
              real_ge (real_abs (Im (ITER ((N + m) + 1) cexp z)))
              (real_mul (real_of_num 2)
              (real_abs (Im (ITER (N + m) cexp z)))) [95]
                by MIZ3_HOL_BRANCHES [""; "*"; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),2,35,49,88,94;
              real_ge (real_abs (Im (ITER (SUC (N + m)) cexp z)))
              (real_mul (real_of_num 2)
              (real_abs (Im (ITER (N + m) cexp z)))) [96]
                by MIZ3_HOL_BRANCHES [""; "*"; ""; ""] 1 (REWRITE_TAC [ADD1]),2,35,49,88,95;
              real_le
              (real_mul
               (real_mul (real_of_num 2) (real_pow (real_of_num 2) m))
              (real_abs (Im (ITER N cexp z))))
              (real_abs (Im (ITER (SUC (N + m)) cexp z))) [97]
                by MIZ3_HOL_BRANCHES [""; "*"; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP
        (REAL_ARITH
           (parse_term "m * a <= b ==> c >= &2 * b  ==> (&2 * m) * a <= c"))))),2,35,49,88,93,96;
            qed
              by MIZ3_HOL_BRANCHES [""; "*"; ""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES; real_pow; REAL_MUL_LID; REAL_LE_REFL]),2,35,49,88,93,97;
            !m.
                real_le
                (real_mul (real_pow (real_of_num 2) m)
                (real_abs (Im (ITER N cexp z))))
                (real_abs (Im (ITER (N + m) cexp z))) [98]
              by MIZ3_HOL_BRANCHES [""; "*"; ""; ""] 2 (INDUCT_TAC),2,35,49,88,91,92;
            real_le
            (real_mul (real_pow (real_of_num 2) d)
            (real_abs (Im (ITER N cexp z))))
            (real_abs (Im (ITER (N + d) cexp z))) [99]
              by MIZ3_HOL_BRANCHES [""; "*"; ""; ""] 1 (SPEC_TAC ((parse_term "d:num"), (parse_term "m:num"))),2,35,49,88,98;
            real_le (real_abs (Im (ITER (N + d) cexp z)))
            (real_div pi (real_of_num 3))
            ==> F [100]
              by MIZ3_HOL_BRANCHES [""; "*"; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP (REAL_ARITH (parse_term "p < x ==> x <= a ==> a <= p ==> F"))))),2,35,49,88,90,99;
          qed
            by MIZ3_HOL_BRANCHES [""; "*"; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "N + d:num")))),2,35,49,88,90,100;
          (?n.
               real_lt (real_div pi (real_of_num 3))
               (real_mul (real_pow (real_of_num 2) n)
               (real_abs (Im (ITER N cexp z)))))
          ==> ~(!n.
                    real_le (real_abs (Im (ITER n cexp z)))
                    (real_div pi (real_of_num 3))) [101]
            by MIZ3_HOL_BRANCHES [""; "*"; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "d:num"))),2,35,49,88,89;
          (real_lt (real_of_num 1) (real_of_num 2)
           ==> (?n.
                    real_lt (real_div pi (real_of_num 3))
                    (real_mul (real_pow (real_of_num 2) n)
                    (real_abs (Im (ITER N cexp z))))))
          ==> ~(!n.
                    real_le (real_abs (Im (ITER n cexp z)))
                    (real_div pi (real_of_num 3))) [102]
            by MIZ3_HOL_BRANCHES [""; "*"; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),2,35,49,88,101;
          (real_lt (real_of_num 1) (real_of_num 2)
           ==> (?n.
                    real_lt
                    (real_div (real_div pi (real_of_num 3))
                    (real_abs (Im (ITER N cexp z))))
                    (real_pow (real_of_num 2) n)))
          ==> (!n.
                   real_le (real_abs (Im (ITER n cexp z)))
                   (real_div pi (real_of_num 3)))
          ==> F [103]
            by MIZ3_HOL_BRANCHES [""; "*"; ""; ""] 1 (ASM_SIMP_TAC [REAL_LT_LDIV_EQ]),2,35,49,88,102;
          (!n.
               real_le (real_abs (Im (ITER n cexp z)))
               (real_div pi (real_of_num 3)))
          ==> F [104] by MIZ3_HOL_BRANCHES [""; "*"; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "&2"; parse_term "pi / &3 / abs(Im (ITER N cexp z))"]
     REAL_ARCH_POW)),2,35,49,88,103;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; "*"; ""; ""] 1 (UNDISCH_TAC (parse_term "!n. abs(Im(ITER n cexp z)) <= pi / &3")),2,4,35,49,88,104;
      qed by MIZ3_HOL_BRANCHES [""; ""; "*"; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?N. !n. N <= n\n            ==> abs(Im(ITER (n + 1) cexp z)) >= &2 * abs(Im(ITER n cexp z))")
  CHOOSE_TAC),2,4,35,49,86,87;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; "*"] 2 (SUBGOAL_THEN (parse_term "!n. &0 < abs(Im(ITER n cexp z))") ASSUME_TAC),2,4,35,47,48;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!n. abs(Im(ITER (n + 1) cexp z)) >=\n        (&2 / &5 * exp(Re(ITER n cexp z))) * abs(Im(ITER n cexp z))")
  (LABEL_TAC "*")),2,4,5,34;
  ~(!n.
        real_le (real_abs (Im (ITER n cexp z)))
        (real_div pi (real_of_num 3))) [105]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),2,3;
  (!n.
       ~real_gt (real_abs (Im (ITER n cexp z)))
        (real_div pi (real_of_num 3)))
  ==> F [106]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [real_gt; REAL_NOT_LT]),2,105;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [MESON [] (parse_term "(?n. P n) <=> (!n. ~P n) ==> F")]),2,106;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lemma 3.                                                                  *)
(* ------------------------------------------------------------------------- *)

let LEMMA_3 = prove
 (`!n b r s.
        &0 < r /\
        (!w z. w IN ball(b,r) /\ z IN ball(b,r) /\
               ITER n cexp w = ITER n cexp z
               ==> w = z) /\
        (!z. z IN ball(b,r)
             ==> s <= r * norm(complex_derivative (ITER n cexp) z))
        ==> ball(ITER n cexp b,s) SUBSET IMAGE (ITER n cexp) (ball(b,r))`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_TAC(REAL_ARITH `s <= &0 \/ &0 < s`) THENL
   [ASM_MESON_TAC[BALL_EQ_EMPTY; EMPTY_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPEC `n:num` COMPLEX_DIFFERENTIABLE_ITER_CEXP) THEN
  SPEC_TAC(`ITER n cexp`,`f:complex->complex`) THEN
  REWRITE_TAC[INJECTIVE_ON_ALT] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:complex->complex`; `ball(b:complex,r)`]
        HOLOMORPHIC_ON_INVERSE) THEN
  ASM_REWRITE_TAC[INJECTIVE_ON_ALT; OPEN_BALL] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_DIFFERENTIABLE;
                 COMPLEX_DIFFERENTIABLE_AT_WITHIN];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC))] THEN
  ABBREV_TAC
   `c = closest_point ((:complex) DIFF IMAGE f (ball(b:complex,r))) (f b)` THEN
  MP_TAC(ISPECL [`(:complex) DIFF IMAGE f (ball(b:complex,r))`;
                 `(f:complex->complex) b`]
        CLOSEST_POINT_EXISTS) THEN
  ASM_REWRITE_TAC[GSYM OPEN_CLOSED; IN_DIFF; IN_UNIV] THEN ANTS_TAC THENL
   [REWRITE_TAC[SET_RULE `UNIV DIFF s = {} <=> s = UNIV`] THEN
    DISCH_THEN(MP_TAC o AP_TERM `bounded:(complex->bool)->bool`) THEN
    REWRITE_TAC[NOT_BOUNDED_UNIV] THEN
    MATCH_MP_TAC BOUNDED_SUBSET THEN
    EXISTS_TAC `IMAGE (f:complex->complex) (cball(b,r))` THEN
    SIMP_TAC[IMAGE_SUBSET; BALL_SUBSET_CBALL] THEN
    MATCH_MP_TAC COMPACT_IMP_BOUNDED THEN
    MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
    REWRITE_TAC[COMPACT_CBALL] THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_DIFFERENTIABLE;
                 HOLOMORPHIC_ON_IMP_CONTINUOUS_ON;
                 COMPLEX_DIFFERENTIABLE_AT_WITHIN];
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o BINDER_CONV)
     [GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[GSYM IN_BALL; REAL_NOT_LE; GSYM SUBSET]] THEN
  ABBREV_TAC `t = dist((f:complex->complex) b,c)` THEN STRIP_TAC THEN
  ASM_CASES_TAC `s:real <= t` THENL
   [ASM_MESON_TAC[SUBSET_BALL; SUBSET_TRANS]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[REAL_NOT_LE]) THEN
  MATCH_MP_TAC(TAUT `F ==> p`) THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[GSYM DIST_NZ] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
     `~(y IN IMAGE f s) ==> x IN s ==> ~(f x = y)`)) THEN
    ASM_REWRITE_TAC[CENTRE_IN_BALL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `c IN closure(IMAGE (f:complex->complex) (ball (b,r)) INTER
                 ball(f b,t))`
  MP_TAC THENL
   [ASM_SIMP_TAC[SET_RULE `s SUBSET t ==> t INTER s = s`] THEN
    ASM_SIMP_TAC[CLOSURE_BALL] THEN
    ASM_REWRITE_TAC[IN_CBALL; REAL_LE_REFL];
    REWRITE_TAC[CLOSURE_SEQUENTIAL]] THEN
  REWRITE_TAC[IN_IMAGE; IN_INTER; SKOLEM_THM; FORALL_AND_THM] THEN
  ONCE_REWRITE_TAC[GSYM FUN_EQ_THM] THEN
  REWRITE_TAC[ETA_AX; LEFT_AND_EXISTS_THM; GSYM CONJ_ASSOC] THEN
  ONCE_REWRITE_TAC[SWAP_EXISTS_THM] THEN REWRITE_TAC[UNWIND_THM2] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:num->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!n. (z:num->complex) n IN cball(b,t / s * r)`
  ASSUME_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPEC `cball(b:complex,t / s * r)` compact) THEN
    REWRITE_TAC[COMPACT_CBALL] THEN
    DISCH_THEN(MP_TAC o SPEC `z:num->complex`) THEN
    ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`w:complex`; `r:num->num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [IN_IMAGE]) THEN
    REWRITE_TAC[] THEN EXISTS_TAC `w:complex` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
      EXISTS_TAC `(f:complex->complex) o z o (r:num->num)` THEN
      REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
       [REWRITE_TAC[o_ASSOC] THEN MATCH_MP_TAC LIM_SUBSEQUENCE THEN
        ASM_REWRITE_TAC[o_DEF];
        MP_TAC(ISPECL [`f:complex->complex`; `sequentially`]
          LIM_CONTINUOUS_FUNCTION) THEN
        REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[GSYM o_DEF] THEN
        ASM_SIMP_TAC[COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT]];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
       `x IN s ==> s SUBSET t ==> x IN t`)) THEN
      REWRITE_TAC[SUBSET_BALLS; DIST_REFL; REAL_ADD_LID] THEN
      DISJ1_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      ASM_SIMP_TAC[REAL_LT_RMUL_EQ; REAL_LT_LDIV_EQ; REAL_MUL_LID]]] THEN
  UNDISCH_TAC `!n:num. (f:complex->complex) (z n) IN ball (f b,t)` THEN
  UNDISCH_TAC `!n:num. z n IN ball(b:complex,r)` THEN
  REWRITE_TAC[AND_FORALL_THM; IMP_IMP] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `nn:num` THEN
  SPEC_TAC(`(z:num->complex) nn`,`w:complex`) THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:complex->complex`; `complex_derivative g`;
                `ball((f:complex->complex) b,t)`;
                 `r / s:real`]
        COMPLEX_MVT) THEN
  REWRITE_TAC[CONVEX_BALL] THEN ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPECL
     [`(f:complex->complex) b`; `(f:complex->complex) w`]) THEN
    ASM_SIMP_TAC[CENTRE_IN_BALL; IN_CBALL] THEN
    MATCH_MP_TAC(NORM_ARITH
     `s <= t ==> norm(w - b) <= s ==> dist(b,w) <= t`) THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_ARITH `t / s * r:real = r / s * t`] THEN
    ASM_SIMP_TAC[REAL_LE_LMUL_EQ; REAL_LT_DIV] THEN
    ASM_MESON_TAC[IN_BALL; dist; DIST_SYM; REAL_LT_IMP_LE]] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [HOLOMORPHIC_ON_DIFFERENTIABLE]) THEN
  ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_WITHIN_OPEN; OPEN_BALL;
               COMPLEX_DIFFERENTIABLE_WITHIN_OPEN] THEN
  REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
  DISCH_TAC THEN CONJ_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
   `t SUBSET IMAGE f s
    ==> (!x. x IN s ==> P(f x)) ==> !x. x IN t ==> P x`)) THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN
  EXISTS_TAC `norm(complex_derivative f z)` THEN
  ASM_SIMP_TAC[GSYM COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  REWRITE_TAC[REAL_ARITH `n * r / s:real = (r * n) / s`] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; COMPLEX_NORM_NZ; REAL_MUL_LID] THEN
  ASM_MESON_TAC[COMPLEX_RING `a * b = Cx(&1) ==> ~(a = Cx(&0))`]);;

(* ------------------------------------------------------------------------- *)
(* Lemma 4.                                                                  *)
(* ------------------------------------------------------------------------- *)

let LEMMA_4 = prove
 (`!v. ~(v = {}) /\ open v /\ connected v
        ==> FINITE {n | DISJOINT (IMAGE (ITER n cexp) v)
                                 {z | abs(Im z) <= pi / &3}}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?N. !n. N < n
            ==> ~DISJOINT (IMAGE (ITER n cexp) v) {z | abs(Im z) <= pi / &3}`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> p) ==> p`) THEN DISCH_TAC;
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..N` THEN
    REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    ASM_REWRITE_TAC[NOT_LE]] THEN
  SUBGOAL_THEN
   `?n z:complex. z IN v /\ integer(Im(ITER n cexp z) / pi)`
  STRIP_ASSUME_TAC THENL
   [ALL_TAC;
    EXISTS_TAC `n:num` THEN REWRITE_TAC[LT_EXISTS; LEFT_IMP_EXISTS_THM] THEN
    SUBGOAL_THEN `!d. real(ITER (n + SUC d) cexp z)` ASSUME_TAC THENL
     [INDUCT_TAC THEN ONCE_REWRITE_TAC[ADD_CLAUSES] THENL
       [REWRITE_TAC[ADD_CLAUSES; ITER; real; IM_CEXP; REAL_ENTIRE] THEN
        DISJ2_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP SIN_INTEGER_PI) THEN
        SIMP_TAC[REAL_DIV_RMUL; PI_NZ];
        ASM_SIMP_TAC[ITER; REAL_EXP]];
      MAP_EVERY X_GEN_TAC [`q:num`; `d:num`] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `d:num`) THEN MATCH_MP_TAC(SET_RULE
       `(!x. real x ==> x IN t) /\ z IN s
        ==> real(f z) ==> ~DISJOINT (IMAGE f s) t`) THEN
      ASM_SIMP_TAC[real; IN_ELIM_THM] THEN MP_TAC PI_POS THEN
      REAL_ARITH_TAC]] THEN
  SUBGOAL_THEN
   `?n w z. w IN v /\ z IN v /\
            pi <= abs(Im(ITER n cexp w) - Im(ITER n cexp z))`
  MP_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN MATCH_MP_TAC WLOG_RELATION THEN
    EXISTS_TAC `\w z. Im(ITER n cexp z) <= Im(ITER n cexp w)` THEN
    REWRITE_TAC[REAL_LE_TOTAL] THEN
    CONJ_TAC THENL [MESON_TAC[REAL_ABS_SUB]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`w:complex`; `z:complex`] THEN
    SIMP_TAC[real_abs; REAL_SUB_LE] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`IMAGE (ITER n cexp) v`; `ITER n cexp z`; `ITER n cexp w`;
      `floor(Im(ITER n cexp w) / pi) * pi`; `2`]
        CONNECTED_IVT_COMPONENT) THEN
    REWRITE_TAC[DIMINDEX_2; ARITH; GSYM IM_DEF; EXISTS_IN_IMAGE] THEN
    SIMP_TAC[PI_POS; REAL_ARITH `&0 < &2`; REAL_LT_MUL;
             GSYM REAL_LE_LDIV_EQ; GSYM REAL_LE_RDIV_EQ] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FLOOR] THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONNECTED_CONTINUOUS_IMAGE THEN ASM_REWRITE_TAC[] THEN
        SIMP_TAC[HOLOMORPHIC_ON_DIFFERENTIABLE;
                 COMPLEX_DIFFERENTIABLE_ITER_CEXP;
                 HOLOMORPHIC_ON_IMP_CONTINUOUS_ON;
                 COMPLEX_DIFFERENTIABLE_AT_WITHIN];
        REPEAT(CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC]) THEN
        MATCH_MP_TAC(REAL_ARITH
         `x + &1 <= y /\ y < floor y + &1 ==> x <= floor y`) THEN
        REWRITE_TAC[FLOOR] THEN
        ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ADD_RDISTRIB; REAL_DIV_RMUL;
                     PI_POS; REAL_LT_IMP_NZ;
                     IM_ADD; IM_MUL_II; RE_CX; REAL_LE_LADD] THEN
        ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:complex` THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC[PI_NZ; FLOOR; REAL_FIELD
       `~(pi = &0) ==> (x * pi) / pi = x`]]] THEN
  ASM_CASES_TAC
   `!n w z. w IN v /\ z IN v /\ ITER n cexp w = ITER n cexp z ==> w = z`
  THENL
   [ALL_TAC;
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN INDUCT_TAC THEN SIMP_TAC[ITER] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (TAUT
     `(p ==> r) ==> (~p ==> q ==> r) ==> (q ==> r)`)) THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN
    DISCH_THEN(fun th -> EXISTS_TAC `n:num` THEN MP_TAC th) THEN
    REWRITE_TAC[NOT_FORALL_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:complex` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:complex` THEN
    REWRITE_TAC[NOT_IMP] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`w:complex`; `z:complex`]) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CEXP_EQ]) THEN
    DISCH_THEN(X_CHOOSE_THEN `i:real` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[IM_ADD; REAL_ADD_SUB; IM_MUL_II; RE_CX] THEN
    ASM_CASES_TAC `i = &0` THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; COMPLEX_MUL_LZERO;
                    COMPLEX_ADD_RID] THEN
    DISCH_THEN(K ALL_TAC) THEN
    SIMP_TAC[REAL_ABS_MUL; REAL_ABS_PI; REAL_ABS_NUM] THEN
    REWRITE_TAC[REAL_ARITH `pi <= &2 * x * pi <=> pi * &1 <= pi * &2 * x`] THEN
    SIMP_TAC[REAL_LE_LMUL_EQ; PI_POS] THEN
    MATCH_MP_TAC(REAL_ARITH `&1 <= x ==> &1 <= &2 * x`) THEN
    MATCH_MP_TAC REAL_ABS_INTEGER_LEMMA THEN
    ASM_REWRITE_TAC[]] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INJECTIVE_ON_ALT]) THEN
  SUBGOAL_THEN
   `?r. ((!n. 0 < r n) /\
         (!n. DISJOINT (IMAGE (ITER (r n) cexp) v)
              {z | abs (Im z) <= pi / &3})) /\
        (!n. r n < r(SUC n))`
  STRIP_ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[AND_FORALL_THM] THEN
    MATCH_MP_TAC DEPENDENT_CHOICE THEN
    ASM_MESON_TAC[ARITH_RULE `m < n ==> 0 < n`];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m n. m < n ==> (r:num->num) m < r n` ASSUME_TAC THENL
   [MATCH_MP_TAC TRANSITIVE_STEPWISE_LT THEN ASM_MESON_TAC[LT_TRANS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n z. z IN v
          ==> (pi / &3) pow n <= norm(complex_derivative (ITER (r n) cexp) z)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `abs(Im(ITER (r 0) cexp z))` THEN
      ASM_SIMP_TAC[real_pow; LE_1; LEMMA_1] THEN
      UNDISCH_TAC `(z:complex) IN v` THEN
      SPEC_TAC(`z:complex`,`z:complex`) THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
       `DISJOINT (IMAGE f s) t ==> (!z. ~(z IN t) ==> P z)
         ==> !z. z IN s ==> P(f z)`) o SPEC `0`) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ITER (r (SUC n)) cexp = ITER (r(SUC n) - r n) cexp o ITER (r n) cexp`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; ITER_ADD] THEN
      ASM_SIMP_TAC[SUB_ADD; LT_IMP_LE];
      SIMP_TAC[COMPLEX_DERIVATIVE_CHAIN;COMPLEX_DIFFERENTIABLE_ITER_CEXP]] THEN
    REWRITE_TAC[real_pow; COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x / &3 <=> &0 < x`; PI_POS; REAL_POW_LE;
                 REAL_LT_IMP_LE] THEN
    W(MP_TAC o PART_MATCH (rand o rand) LEMMA_1 o rand o snd) THEN
    ASM_SIMP_TAC[ARITH_RULE `m < n ==> 1 <= n - m`] THEN
    ASM_SIMP_TAC[ITER_ADD; SUB_ADD; LT_IMP_LE] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] REAL_LE_TRANS) THEN
    UNDISCH_TAC `(z:complex) IN v` THEN
      SPEC_TAC(`z:complex`,`z:complex`) THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP (SET_RULE
       `DISJOINT (IMAGE f s) t ==> !P. (!z. ~(z IN t) ==> P z)
         ==> !z. z IN s ==> P(f z)`) o SPEC `SUC n`) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  DISCH_THEN(X_CHOOSE_TAC `z:complex`) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `r:real` THEN
  STRIP_TAC THEN MP_TAC(ISPECL [`pi / &3`; `pi / r`] REAL_ARCH_POW) THEN
  ANTS_TAC THENL [MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[ONCE_REWRITE_RULE[REAL_MUL_SYM] REAL_LT_LDIV_EQ] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN EXISTS_TAC `(r:num->num) n` THEN
  MP_TAC(ISPECL [`(r:num->num) n`; `z:complex`; `r:real`; `pi`] LEMMA_3) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM SET_TAC[]; X_GEN_TAC `w:complex`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `pi < x ==> x <= y ==> pi <= y`)) THEN
    ASM_SIMP_TAC[REAL_LE_LMUL_EQ] THEN ASM SET_TAC[];
    ABBREV_TAC `w = ITER (r(n:num)) cexp z` THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPEC `w - pi / &2 % basis 2:complex` th) THEN
      MP_TAC(SPEC `w + pi / &2 % basis 2:complex` th)) THEN
    SIMP_TAC[IN_BALL; NORM_MUL; NORM_BASIS; DIMINDEX_2; ARITH; PI_POS;
      REAL_ARITH `&0 < pi ==> abs(pi / &2) * &1 < pi`;
      NORM_ARITH `dist(w,w + x) = norm x /\ dist(w,w - x) = norm x`] THEN
    REWRITE_TAC[IN_IMAGE; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `a:complex` THEN DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
    X_GEN_TAC `b:complex` THEN DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
    MAP_EVERY EXISTS_TAC [`a:complex`; `b:complex`] THEN
    REPEAT(CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC]) THEN
    ASM_REWRITE_TAC[IM_ADD; IM_SUB; COMPLEX_CMUL; IM_MUL_CX] THEN
    SIMP_TAC[IM_DEF; BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Lemma 5.                                                                  *)
(* ------------------------------------------------------------------------- *)

let LEMMA_5 = prove
 (`!v. ~(v = {}) /\ open v /\ connected v /\
       INFINITE {n | IMAGE (ITER n cexp) v SUBSET {z | Re z > &4}}
       ==> ?n. ~(IMAGE (ITER n cexp) v INTER real = {})`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM NOT_FORALL_THM] THEN
  DISCH_TAC THEN MAP_EVERY ABBREV_TAC
   [`h = {z | Re z > &4}`;
    `s = {z | abs(Im z) <= pi / &3}`;
    `w = {z | abs(Im z) <= &2 * pi /\ abs(Im(cexp z)) <= &2 * pi}`] THEN
  SUBGOAL_THEN `DISJOINT (frontier s) (w INTER h:complex->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    REWRITE_TAC[IM_DEF; FRONTIER_STRIP_COMPONENT_LE] THEN
    REWRITE_TAC[GSYM IM_DEF] THEN MATCH_MP_TAC(SET_RULE
     `(!x. x IN s /\ x IN u ==> ~(x IN t)) ==> DISJOINT s (t INTER u)`) THEN
    MAP_EVERY EXPAND_TAC ["h"; "w"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `z:complex` THEN REWRITE_TAC[IM_CEXP; real_gt] THEN
    STRIP_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[REAL_NOT_LE; REAL_ABS_MUL; REAL_ABS_EXP] THEN
    SUBGOAL_THEN `abs(sin(Im z)) = sqrt(&3) / &2` SUBST1_TAC THENL
     [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP (REAL_ARITH
       `abs x = a ==> x = a \/ x = --a`)) THEN
      REWRITE_TAC[SIN_NEG; SIN_PI3; REAL_ABS_NEG] THEN
      SIMP_TAC[REAL_ABS_REFL; REAL_LE_DIV; SQRT_POS_LE; REAL_POS];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
      `pi < &4 /\ &2 pow 4 <= x * y ==> &2 * pi < x * y / &2`) THEN
    CONJ_TAC THENL [MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= x /\ x * &1 <= x * s ==> a <= x * s`) THEN
    CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `exp(&4 * &1)` THEN CONJ_TAC THENL
       [REWRITE_TAC[REAL_EXP_N] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
        MP_TAC E_APPROX_32 THEN REAL_ARITH_TAC;
        REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      SUBST1_TAC(SYM SQRT_1) THEN MATCH_MP_TAC SQRT_MONO_LE THEN
      CONV_TAC REAL_RAT_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. IMAGE (ITER n cexp) v INTER frontier {z | abs (Im z) <= &2 * pi} = {}`
  ASSUME_TAC THENL
   [REWRITE_TAC[IM_DEF; FRONTIER_STRIP_COMPONENT_LE] THEN
    REWRITE_TAC[GSYM IM_DEF] THEN X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC n`) THEN
    REWRITE_TAC[ITER_POINTLESS; IMAGE_o] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x. x IN t ==> real(f x))
      ==> IMAGE f s INTER real = {} ==> s INTER t = {}`) THEN
    REWRITE_TAC[IN_ELIM_THM; real; IM_CEXP] THEN GEN_TAC THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP (REAL_ARITH
     `abs x = a ==> x = a \/ x = --a`)) THEN
    REWRITE_TAC[SIN_NEG; SIN_NPI; REAL_MUL_RZERO; REAL_NEG_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. IMAGE (ITER n cexp) v INTER frontier {z | abs(Im(cexp z)) <= &2 * pi} =
        {}`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN FIRST_X_ASSUM(MP_TAC o SPEC `SUC n`) THEN
    REWRITE_TAC[ITER_POINTLESS; IMAGE_o] THEN MATCH_MP_TAC(SET_RULE
     `IMAGE f u SUBSET t
      ==> IMAGE f s INTER t = {} ==> s INTER u = {}`) THEN
    REWRITE_TAC[FRONTIER_CLOSURES; REAL_NOT_LE; SET_RULE
     `UNIV DIFF {x | P x} = {x | ~P x}`] THEN
    MATCH_MP_TAC(SET_RULE
     `IMAGE f s SUBSET t /\ IMAGE f u SUBSET v
      ==> IMAGE f (s INTER u) SUBSET t INTER v`) THEN
    CONJ_TAC THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    MATCH_MP_TAC FORALL_IN_CLOSURE THEN
    REWRITE_TAC[CLOSED_CLOSURE; CONTINUOUS_ON_CEXP] THEN
    GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_SUBSET) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {n | DISJOINT (IMAGE (ITER n cexp) v) w}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{n | DISJOINT (IMAGE (ITER n cexp) v)
                              {z | abs(Im z) <= pi / &3}} UNION
                {n | DISJOINT (IMAGE (ITER (n + 1) cexp) v)
                              {z | abs(Im z) <= pi / &3}}` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_UNION; LEMMA_4] THEN
      GEN_REWRITE_TAC
       (RAND_CONV o RAND_CONV o ABS_CONV o BINDER_CONV o RAND_CONV)
       [ARITH_RULE `n = (n + 1) - 1`] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `IMAGE (\n. n - 1)
                        {n | DISJOINT (IMAGE (ITER n cexp) v)
                                      {z | abs (Im z) <= pi / &3}}` THEN
      ASM_SIMP_TAC[LEMMA_4; FINITE_IMAGE] THEN SET_TAC[];
      EXPAND_TAC "w" THEN
      REWRITE_TAC[SET_RULE `{x | P x /\ Q x} = {x | P x} INTER {x | Q x}`] THEN
      MATCH_MP_TAC(SET_RULE
       `((!n. f n SUBSET s \/ DISJOINT (f n) s) /\
         (!n. f n SUBSET t \/ DISJOINT (f n) t))/\
        {n | DISJOINT (f n) s} UNION {n | DISJOINT (f n) t} SUBSET u
        ==> {n | DISJOINT (f n) (s INTER t)} SUBSET u`) THEN
      CONJ_TAC THENL
       [CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC(SET_RULE
         `~(~(s INTER (UNIV DIFF t) = {}) /\ ~(s DIFF (UNIV DIFF t) = {}))
          ==> s SUBSET t \/ DISJOINT s t`) THEN
        DISCH_THEN(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT]
          CONNECTED_INTER_FRONTIER)) THEN
        ASM_REWRITE_TAC[FRONTIER_COMPLEMENT] THEN
        ASM_SIMP_TAC[CONNECTED_CONTINUOUS_IMAGE; CONTINUOUS_ON_ITER_CEXP];
        MATCH_MP_TAC(SET_RULE
         `s SUBSET s' /\ t SUBSET t'
          ==> (s UNION t) SUBSET (s' UNION t')`) THEN
        CONJ_TAC THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        X_GEN_TAC `n:num` THENL
         [MATCH_MP_TAC(SET_RULE
           `(!x. x IN s ==> x IN t) ==> DISJOINT u t ==> DISJOINT u s`);
          REWRITE_TAC[GSYM ADD1; ITER_POINTLESS; IMAGE_o] THEN
          MATCH_MP_TAC(SET_RULE
           `(!z. Q z ==> P z) ==> DISJOINT t {z | P(cexp z)}
             ==> DISJOINT (IMAGE cexp t) {z | Q z}`)] THEN
        REWRITE_TAC[IN_ELIM_THM] THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {n | ~(IMAGE (ITER n cexp) v SUBSET w)}`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      FINITE_SUBSET)) THEN
    GEN_REWRITE_TAC I [SUBSET] THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MATCH_MP_TAC(SET_RULE
     `(~(s INTER (UNIV DIFF t) = {}) /\ ~(s DIFF (UNIV DIFF t) = {}) ==> F)
      ==> ~(s SUBSET t) ==> DISJOINT s t`) THEN
    DISCH_THEN(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT]
          CONNECTED_INTER_FRONTIER)) THEN
    ASM_SIMP_TAC[CONNECTED_CONTINUOUS_IMAGE; CONTINUOUS_ON_ITER_CEXP] THEN
    REWRITE_TAC[FRONTIER_COMPLEMENT] THEN EXPAND_TAC "w" THEN
    REWRITE_TAC[SET_RULE `{x | P x /\ Q x} = {x | P x} INTER {x | Q x}`] THEN
    W(MP_TAC o PART_MATCH lhand FRONTIER_INTER_SUBSET o
      rand o lhand o snd) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?N. (!n. N <= n ==> ~(IMAGE (ITER n cexp) v INTER s = {})) /\
        (!n. N <= n ==> IMAGE (ITER n cexp) v SUBSET w)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`\n:num. n`;
      `{n | ~(IMAGE (ITER n cexp) v SUBSET w)} UNION
       {n | DISJOINT (IMAGE (ITER n cexp) v) s}`]
     UPPER_BOUND_FINITE_SET) THEN ASM_SIMP_TAC[FINITE_UNION] THEN
     ANTS_TAC THENL [ASM_MESON_TAC[LEMMA_4]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num`
     (fun th -> EXISTS_TAC `N + 1` THEN MP_TAC th)) THEN
    REWRITE_TAC[ARITH_RULE `N + 1 <= n <=> ~(n <= N)`; CONTRAPOS_THM] THEN
    REWRITE_TAC[DISJOINT; IN_ELIM_THM; IN_UNION] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~({n | IMAGE (ITER n cexp) v SUBSET w INTER h} SUBSET 0..N)`
  MP_TAC THENL
   [DISCH_THEN(MP_TAC o
      MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET)) THEN
    REWRITE_TAC[FINITE_NUMSEG; GSYM INFINITE] THEN
    MATCH_MP_TAC INFINITE_SUPERSET THEN
    EXISTS_TAC `{n | IMAGE (ITER n cexp) v SUBSET h} DIFF
                {n |  ~(IMAGE (ITER n cexp) v SUBSET w)}` THEN
    ASM_SIMP_TAC[INFINITE_DIFF_FINITE] THEN SET_TAC[];
    ALL_TAC] THEN
  PURE_ONCE_REWRITE_TAC[SUBSET] THEN
  REWRITE_TAC[NOT_IMP; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[SUBSET_INTER] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `~(m:num <= n) ==> n <= m`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`IMAGE (ITER n cexp) v`; `s:complex->bool`]
        CONNECTED_INTER_FRONTIER) THEN
  ASM_SIMP_TAC[CONNECTED_CONTINUOUS_IMAGE; CONTINUOUS_ON_ITER_CEXP;
               NOT_IMP] THEN
  CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
  REWRITE_TAC[SET_RULE `s DIFF t = {} <=> s SUBSET t`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?m. ~(IMAGE (ITER (n + m) cexp) v SUBSET s)`
  MP_TAC THENL
   [SUBGOAL_THEN `?z. z IN IMAGE (ITER n cexp) v` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(SPEC `z:complex` LEMMA_2b) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `x > y <=> ~(x <= y)`] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o LAND_CONV o LAND_CONV)
      [GSYM ETA_AX] THEN
    REWRITE_TAC[ONCE_REWRITE_RULE[ADD_SYM] (GSYM ITER_ADD)] THEN ASM SET_TAC[];
    REWRITE_TAC[NOT_EXISTS_THM]] THEN
  SUBGOAL_THEN
   `!m. IMAGE (ITER (n + m) cexp) v SUBSET (w INTER h INTER s)`
  MP_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
  INDUCT_TAC THENL
   [ASM_REWRITE_TAC[ADD_CLAUSES; ITER_POINTLESS; SUBSET_INTER]; ALL_TAC] THEN
  REWRITE_TAC[ADD_CLAUSES; SUBSET_INTER] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[ITER_POINTLESS; IMAGE_o] THEN FIRST_X_ASSUM(MATCH_MP_TAC o
      MATCH_MP (SET_RULE
        `u SUBSET w INTER h INTER s ==> (!x. x IN h /\ x IN s ==> f x IN h)
         ==> IMAGE f u SUBSET h`)) THEN
    MAP_EVERY EXPAND_TAC ["h"; "s"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o MATCH_MP LEMMA_2a) THEN
    MP_TAC LOG2_APPROX_32 THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC THEN
    MP_TAC(ISPECL [`IMAGE (ITER (SUC(n + m)) cexp) v`; `s:complex->bool`]
      CONNECTED_INTER_FRONTIER) THEN
     ASM_SIMP_TAC[CONNECTED_CONTINUOUS_IMAGE; CONTINUOUS_ON_ITER_CEXP] THEN
     REWRITE_TAC[SET_RULE `s DIFF t = {} <=> s SUBSET t`] THEN
    MATCH_MP_TAC(TAUT `~p /\ r ==> (~p /\ ~q ==> ~r) ==> q`) THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ASM SET_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Lemma 6.                                                                  *)
(* ------------------------------------------------------------------------- *)

let LEMMA_6 = prove
 (`!v. ~(v = {}) /\ open v /\ connected v
       ==> ?n. ~(IMAGE (ITER n cexp) v INTER real = {})`,
  let lemma = Miz3_inline.prove
   (`!v. ~(v = {}) /\ open v /\ connected v /\
         (!n. IMAGE (ITER n cexp) v INTER real = {})
         ==> FINITE {n | IMAGE (ITER n cexp) v INTER
                         cball(Cx(&0),exp(&4)) = {}}`,
    ("@binding:Examples/misiurewicz.ml:726:14:__miz3_local_36354:0", {miz|!v. (~(v = {}) /\
open v /\
connected v /\
(forall n. IMAGE (ITER n cexp) v INTER real = {})
==> FINITE
    {n | IMAGE (ITER n cexp) v INTER cball (Cx (&0),exp (&4)) = {}})
proof
  let v be real^2->bool;
  assume ~(v = {}) /\
  open v /\
  connected v /\
  (forall n. IMAGE (ITER n cexp) v INTER real = {}) [hyp];
  FINITE {n | IMAGE (ITER n cexp) v SUBSET {z | Re z > &4}}
  ==> FINITE
      {n | IMAGE (ITER n cexp) v INTER cball (Cx (&0),exp (&4)) = {}} [sufficient2]
  proof
    assume FINITE {n | IMAGE (ITER n cexp) v SUBSET {z | Re z > &4}} [hyp2];
    exists t.
        FINITE t /\
        {n | IMAGE (ITER n cexp) v INTER cball (Cx (&0),exp (&4)) = {}} SUBSET
        t [sufficient3]
    proof
      take 0 INSERT
      IMAGE (\n. n + 1) {n | IMAGE (ITER n cexp) v SUBSET {z | Re z > &4}};
      now [sufficient9]
        let n be num;
        thus (IMAGE (ITER n cexp) v INTER cball (Cx (&0),exp (&4)) = {}
         ==> n = 0 \/
             n IN
             IMAGE (\n. n + 1)
             {n | IMAGE (ITER n cexp) v SUBSET {z | Re z > &4}})
        ==> IMAGE (ITER (SUC n) cexp) v INTER cball (Cx (&0),exp (&4)) = {}
        ==> SUC n = 0 \/
            SUC n IN
            IMAGE (\n. n + 1)
            {n | IMAGE (ITER n cexp) v SUBSET {z | Re z > &4}}
        proof
          IMAGE (ITER (SUC n) cexp) v INTER cball (Cx (&0),exp (&4)) = {}
          ==> SUC n = 0 \/
              SUC n IN
              IMAGE (\n. n + 1)
              {n | IMAGE (ITER n cexp) v SUBSET {z | Re z > &4}} [sufficient10]
          proof
            assume IMAGE (ITER (SUC n) cexp) v INTER cball (Cx (&0),exp (&4)) = {} [hyp3];
            exists x.
                SUC n = x + 1 /\
                x IN {n | IMAGE (ITER n cexp) v SUBSET {z | Re z > &4}} [sufficient12]
            proof
              take n;
              now [sufficient14]
                assume IMAGE cexp (IMAGE (ITER n cexp) v) INTER cball (Cx (&0),exp (&4)) = {} [hyp4];
                thus IMAGE (ITER n cexp) v SUBSET {z | Re z > &4}
                proof
                  forall x.
                      ~(x IN {z | Re z > &4}) ==> cexp x IN cball (Cx (&0),exp (&4)) [sufficient15] by REWRITE_TAC [IN_ELIM_THM; COMPLEX_IN_CBALL_0; real_gt; REAL_NOT_LT; NORM_CEXP; REAL_EXP_MONO_LE];
                qed by FIRST_X_ASSUM
                  ((o) MATCH_MP_TAC
                     (MATCH_MP
                        (SET_RULE
                           `IMAGE f s INTER t = {}
                      ==> (!x. ~(x IN u) ==> f x IN t)
                      ==> s SUBSET u`))), hyp, hyp2, hyp4, sufficient15;
              end;
              IMAGE (ITER n cexp) v SUBSET {z | Re z > &4} [sufficient13] by RULE_ASSUM_TAC (REWRITE_RULE [ITER_POINTLESS; IMAGE_o]), hyp, hyp2, hyp3, sufficient14;
            qed by ASM_REWRITE_TAC [ADD1; IN_ELIM_THM], hyp, hyp2, hyp3, sufficient13;
            SUC n IN
            IMAGE (\n. n + 1) {n | IMAGE (ITER n cexp) v SUBSET {z | Re z > &4}} [sufficient11] by REWRITE_TAC [IN_IMAGE], sufficient12;
          qed by DISJ2_TAC, hyp, hyp2, hyp3, sufficient11;
        qed by DISCH_THEN (K ALL_TAC), hyp, hyp2, sufficient10;
      end;
      forall x.
          (IMAGE (ITER x cexp) v INTER cball (Cx (&0),exp (&4)) = {}
           ==> x = 0 \/
               x IN
               IMAGE (\n. n + 1)
               {n | IMAGE (ITER n cexp) v SUBSET {z | Re z > &4}})
          ==> IMAGE (ITER (SUC x) cexp) v INTER cball (Cx (&0),exp (&4)) = {}
          ==> SUC x = 0 \/
              SUC x IN
              IMAGE (\n. n + 1)
              {n | IMAGE (ITER n cexp) v SUBSET {z | Re z > &4}} [sufficient8] by X_GEN_TAC `n:num`, hyp, hyp2, sufficient9;
      (IMAGE (ITER 0 cexp) v INTER cball (Cx (&0),exp (&4)) = {}
       ==> 0 = 0 \/
           0 IN
           IMAGE (\n. n + 1)
           {n | IMAGE (ITER n cexp) v SUBSET {z | Re z > &4}}) /\
      (forall x.
           (IMAGE (ITER x cexp) v INTER cball (Cx (&0),exp (&4)) = {}
            ==> x = 0 \/
                x IN
                IMAGE (\n. n + 1)
                {n | IMAGE (ITER n cexp) v SUBSET {z | Re z > &4}})
           ==> IMAGE (ITER (SUC x) cexp) v INTER cball (Cx (&0),exp (&4)) =
               {}
           ==> SUC x = 0 \/
               SUC x IN
               IMAGE (\n. n + 1)
               {n | IMAGE (ITER n cexp) v SUBSET {z | Re z > &4}}) [sufficient7] by REWRITE_TAC [], sufficient8;
      forall x.
          IMAGE (ITER x cexp) v INTER cball (Cx (&0),exp (&4)) = {}
          ==> x = 0 \/
              x IN
              IMAGE (\n. n + 1)
              {n | IMAGE (ITER n cexp) v SUBSET {z | Re z > &4}} [sufficient6] by MATCH_MP_TAC num_INDUCTION, sufficient7;
      forall x.
          x IN
          {n | IMAGE (ITER n cexp) v INTER cball (Cx (&0),exp (&4)) = {}}
          ==> x IN
              0 INSERT
              IMAGE (\n. n + 1)
              {n | IMAGE (ITER n cexp) v SUBSET {z | Re z > &4}} [sufficient5] by REWRITE_TAC [IN_INSERT; IN_ELIM_THM], sufficient6;
      {n | IMAGE (ITER n cexp) v INTER cball (Cx (&0),exp (&4)) = {}} SUBSET
      0 INSERT
      IMAGE (\n. n + 1) {n | IMAGE (ITER n cexp) v SUBSET {z | Re z > &4}} [sufficient4] by GEN_REWRITE_TAC I [SUBSET], hyp, hyp2, sufficient5;
    qed by ASM_SIMP_TAC [FINITE_INSERT; FINITE_IMAGE], hyp, hyp2, sufficient4;
  qed by MATCH_MP_TAC FINITE_SUBSET, sufficient3;
  (~(v = {}) /\
   open v /\
   connected v /\
   INFINITE {n | IMAGE (ITER n cexp) v SUBSET {z | Re z > &4}}
   ==> (exists n. ~(IMAGE (ITER n cexp) v INTER real = {})))
  ==> FINITE
      {n | IMAGE (ITER n cexp) v INTER cball (Cx (&0),exp (&4)) = {}} [sufficient] by ASM_REWRITE_TAC [INFINITE], hyp, sufficient2;
qed by MP_TAC (SPEC `v:complex->bool` LEMMA_5), hyp, sufficient;
|miz})) in
  REWRITE_TAC[GSYM NOT_FORALL_THM] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `d = cball(Cx(&0),exp(&4))` THEN
  MAP_EVERY ABBREV_TAC
   [`h = {z | Re z > &4}`; `s = {z | abs(Im z) <= pi / &3}`] THEN
  SUBGOAL_THEN
   `?g r:num->num.
        g holomorphic_on v /\
        (!m n. m < n ==> r m < r n) /\
        (!x. x IN v ==> ((\n. ITER (r n) cexp x) --> g x) sequentially) /\
        (!x e. x IN v /\ &0 < e
               ==> ?d N. &0 < d /\
                         !n y. N <= n /\ y IN cball(x,d)
                               ==> norm(ITER (r n) cexp y - g x) < e)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\n. ITER n cexp`; `{ITER n cexp | n IN (:num)}`;
                   `v:complex->bool`; `Cx(&0)`; `Cx(&1)`] MONTEL_OMITTING) THEN
    ASM_REWRITE_TAC[NOT_IMP] THEN ANTS_TAC THENL
     [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
      ASM_REWRITE_TAC[FORALL_IN_GSPEC; IN_UNIV; NOT_IMP] THEN
      CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
      REWRITE_TAC[HOLOMORPHIC_ON_ITER_CEXP] THEN
      X_GEN_TAC `n:num` THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
      MATCH_MP_TAC(SET_RULE
       `P a /\ P b ==> IMAGE f s INTER P = {}
          ==> !x. x IN s ==> ~(f x = a) /\ ~(f x = b)`) THEN
      REWRITE_TAC[REAL_CX];
      ONCE_REWRITE_TAC[SWAP_EXISTS_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `r:num->num` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      ASM_REWRITE_TAC[]] THEN
    DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
     [MATCH_MP_TAC(TAUT `~q ==> p /\ q ==> r`) THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
      DISCH_THEN(X_CHOOSE_TAC `w:complex`) THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [OPEN_CONTAINS_CBALL]) THEN
      DISCH_THEN(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC) THEN
      DISCH_THEN(MP_TAC o SPECL [`cball(w:complex,b)`; `exp(&4)`]) THEN
      ASM_REWRITE_TAC[COMPACT_CBALL; NOT_EXISTS_THM] THEN
      X_GEN_TAC `N:num` THEN MP_TAC(SPEC `ball(w:complex,b)` lemma) THEN
      ASM_REWRITE_TAC[OPEN_BALL; CONNECTED_BALL; BALL_EQ_EMPTY] THEN
      ASM_REWRITE_TAC[REAL_NOT_LE] THEN ANTS_TAC THENL
       [MP_TAC(ISPECL [`w:complex`; `b:real`] BALL_SUBSET_CBALL) THEN
        ASM SET_TAC[];
        DISCH_THEN(MP_TAC o ISPEC `\n:num. n` o
           MATCH_MP UPPER_BOUND_FINITE_SET) THEN
        REWRITE_TAC[LEFT_IMP_EXISTS_THM; FORALL_IN_GSPEC] THEN
        X_GEN_TAC `M:num` THEN DISCH_THEN(fun th ->
         DISCH_THEN(MP_TAC o SPEC `M + N + 1`) THEN
         MP_TAC(SPEC `r(M + N + 1):num` th)) THEN
        FIRST_ASSUM(ASSUME_TAC o MATCH_MP MONOTONE_BIGGER) THEN
        ASM_SIMP_TAC[ARITH_RULE
         `M + N + 1 >= N /\
          (M + N + 1 <= r(M + N + 1) ==> ~(r(M + N + 1) <= M))`] THEN
        EXPAND_TAC "d" THEN
        REWRITE_TAC[EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
        REWRITE_TAC[IN_BALL; IN_CBALL; CONTRAPOS_THM] THEN
        REWRITE_TAC[dist; COMPLEX_SUB_LZERO; NORM_NEG] THEN
        REWRITE_TAC[LEFT_AND_EXISTS_THM; NOT_EXISTS_THM] THEN
        ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN MATCH_MP_TAC MONO_FORALL THEN
        X_GEN_TAC `y:complex` THEN
        REWRITE_TAC[TAUT `~((p /\ q) /\ r) <=> p ==> q ==> ~r`] THEN
        REWRITE_TAC[FORALL_UNWIND_THM2; REAL_NOT_LE] THEN
        SIMP_TAC[REAL_LT_IMP_LE]];
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:complex->complex` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`w:complex`; `e:real`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(g:complex->complex) continuous at w` MP_TAC THENL
       [ASM_MESON_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT;
                      HOLOMORPHIC_ON_IMP_CONTINUOUS_ON];
        REWRITE_TAC[continuous_at]] THEN
      DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
      DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [OPEN_CONTAINS_CBALL]) THEN
      DISCH_THEN(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `min b (d / &2)` THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`cball(w:complex,b)`; `e / &2`]) THEN
      ASM_REWRITE_TAC[COMPACT_CBALL; REAL_HALF; GE; REAL_LT_MIN; IN_CBALL] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
      MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `n:num` THEN
      MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `y:complex` THEN
      REWRITE_TAC[REAL_LE_MIN] THEN DISCH_THEN(fun th ->
        STRIP_TAC THEN MP_TAC th THEN ASM_REWRITE_TAC[]) THEN
      MATCH_MP_TAC(NORM_ARITH
       `dist(y,x) < e / &2 ==> norm(z - y) < e / &2 ==> norm(z - x) < e`) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ONCE_REWRITE_TAC[DIST_SYM] THEN
      ASM_REAL_ARITH_TAC];
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
    DISCH_THEN(X_CHOOSE_TAC `w:complex`) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `?k. ITER k cexp (g(w:complex)) IN h UNION ((:complex) DIFF s)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[IN_UNION; IN_DIFF; IN_UNIV; EXISTS_OR_THM] THEN
      ASM_CASES_TAC `real(g(w:complex))` THENL
       [ALL_TAC;
        DISJ2_TAC THEN EXPAND_TAC "s" THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP LEMMA_2b) THEN
        REWRITE_TAC[real_gt; REAL_NOT_LE; IN_ELIM_THM]] THEN
      DISJ1_TAC THEN EXPAND_TAC "h" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MP_TAC(SPEC `&5 - Re(g(w:complex))` REAL_ARCH_SIMPLE) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
      MATCH_MP_TAC(REAL_ARITH
       `x + n <= y ==> &5 - x <= n ==> y > &4`) THEN
      MATCH_MP_TAC(TAUT `!p. p /\ q ==> q`) THEN
      EXISTS_TAC `real(ITER n cexp (g(w:complex)))` THEN
      SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
      ASM_REWRITE_TAC[ITER; REAL_ADD_RID; REAL_LE_REFL] THEN
      ASM_SIMP_TAC[REAL_EXP; GSYM REAL_OF_NUM_SUC] THEN
      MATCH_MP_TAC(REAL_ARITH
       `g + n <= Re x /\ &1 + Re x <= Re(cexp x)
        ==> g + n + &1 <= Re(cexp x)`) THEN
      ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(REWRITE_RULE[real]) THEN
      ASM_REWRITE_TAC[RE_CEXP; COS_0; REAL_MUL_RID; REAL_EXP_LE_X];
      ALL_TAC] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o REWRITE_RULE[IN_UNION]) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (MESON[OPEN_CONTAINS_BALL]
     `ITER n f x IN s
      ==> open s ==> ?e. &0 < e /\ ball(ITER n f x,e) SUBSET s`)) THEN
    (ANTS_TAC THENL
      [EXPAND_TAC "h" THEN REWRITE_TAC[RE_DEF; OPEN_HALFSPACE_COMPONENT_GT] THEN
       EXPAND_TAC "s" THEN
       REWRITE_TAC[GSYM closed; IM_DEF; CLOSED_STRIP_COMPONENT_LE];
       ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:num`; `(:complex)`] CONTINUOUS_ON_ITER_CEXP) THEN
    REWRITE_TAC[continuous_on; IN_UNIV] THEN
    DISCH_THEN(MP_TAC o SPECL [`(g:complex->complex) w`; `e:real`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `d:real`) THEN
    ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`b:real`; `N:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN
    DISCH_THEN(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THENL
     [MP_TAC(SPEC `ball(w:complex,min b c)` LEMMA_5) THEN
      ASM_REWRITE_TAC[OPEN_BALL; CONNECTED_BALL; BALL_EQ_EMPTY] THEN
      REWRITE_TAC[NOT_IMP] THEN REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        ALL_TAC;
        REWRITE_TAC[NOT_EXISTS_THM] THEN
        SUBGOAL_THEN `ball(w:complex,min b c) SUBSET ball(w,c)` MP_TAC THENL
         [REWRITE_TAC[SUBSET_BALLS; DIST_REFL] THEN REAL_ARITH_TAC;
          ASM SET_TAC[]]];
      MP_TAC(SPEC `ball(w:complex,min b c)` LEMMA_4) THEN
      ASM_REWRITE_TAC[OPEN_BALL; CONNECTED_BALL; BALL_EQ_EMPTY] THEN
      REWRITE_TAC[NOT_IMP] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; REWRITE_TAC[GSYM INFINITE]]] THEN
    (MATCH_MP_TAC INFINITE_SUPERSET THEN
      EXISTS_TAC `IMAGE (\n. r n + (k:num)) ((:num) DIFF (0..N))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC INFINITE_IMAGE THEN
        SIMP_TAC[INFINITE_DIFF_FINITE; num_INFINITE; FINITE_NUMSEG] THEN
        REWRITE_TAC[IN_UNIV; IN_NUMSEG; IN_DIFF; LE_0; NOT_LE] THEN
        MATCH_MP_TAC WLOG_LT THEN REWRITE_TAC[EQ_ADD_RCANCEL] THEN
        ASM_MESON_TAC[LT_REFL];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV; IN_ELIM_THM; IN_DIFF] THEN
        REWRITE_TAC[FORALL_IN_IMAGE; SET_RULE
         `DISJOINT s t <=> !x. x IN s ==> x IN (UNIV DIFF t)`] THEN
        X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
        X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
        REWRITE_TAC[ONCE_REWRITE_RULE[ADD_SYM] (GSYM ITER_ADD)] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
        REWRITE_TAC[IN_BALL] THEN ONCE_REWRITE_TAC[DIST_SYM] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[dist] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        CONJ_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[IN_CBALL]] THEN
        RULE_ASSUM_TAC(REWRITE_RULE[IN_BALL]) THEN ASM_REAL_ARITH_TAC])]);;

(* ------------------------------------------------------------------------- *)
(* Main theorem that the iterates of the exponential do not give a           *)
(* "normal family" in the sense of Montel's theorem.                         *)
(* ------------------------------------------------------------------------- *)

let THEOREM = prove
 (`!v. open v /\ connected v /\ ~(v = {})
       ==> ?q. (!m n. m < n ==> (q:num->num) m < q n) /\
               !r. (!m n. m < n ==> r m < r n) /\
                   ((!x. x IN v
                         ==> ((\n. inv (ITER (q(r n)) cexp x)) --> Cx (&0))
                             sequentially) /\
                    (!k c.
                         compact k /\ k SUBSET v
                         ==> (?N. !n x. n >= N /\ x IN k
                                        ==> c < norm(ITER (q(r n)) cexp x))) \/
                    (?g. g holomorphic_on v /\
                         (!x. x IN v
                              ==> ((\n. ITER (q(r n)) cexp x) --> g x)
                                  sequentially) /\
                         (!k e.
                              compact k /\ k SUBSET v /\ &0 < e
                              ==> (?N. !n x.
                                           n >= N /\ x IN k
                                           ==> norm(ITER (q(r n)) cexp x - g x)
                                                < e)))) ==> F`,
  SUBGOAL_THEN
   `!v. ~(open v /\ connected v /\ bounded v /\ ~(v = {}) /\
          (!c. ?N. !n x. n >= N /\ x IN v ==> c < norm(ITER n cexp x)))`
  ASSUME_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `v:complex->bool` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
    DISCH_THEN(X_CHOOSE_TAC `z:complex`) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ball(z:complex,d / &2)`) THEN
    ASM_REWRITE_TAC[OPEN_BALL; CONNECTED_BALL; BALL_EQ_EMPTY;
                    REAL_NOT_LE; REAL_HALF; BOUNDED_BALL] THEN
    ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_EXISTS_THM; NOT_IMP] THEN
    REWRITE_TAC[GSYM CONJ_ASSOC; REAL_NOT_LT] THEN
    DISCH_THEN(X_CHOOSE_TAC `c:real`) THEN
    SUBGOAL_THEN
     `?q. (!n. ?x. x IN IMAGE (ITER (q n) cexp) (ball(z,d / &2)) /\
                   norm(x) <= c) /\
          (!n. q n < q(SUC n))`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC DEPENDENT_CHOICE THEN
      REWRITE_TAC[EXISTS_IN_IMAGE] THEN
      ASM_MESON_TAC[ARITH_RULE `n >= N + 1 ==> N < n`];
      ALL_TAC] THEN
    SUBGOAL_THEN `!m n. m < n ==> (q:num->num) m < q n` ASSUME_TAC THENL
     [MATCH_MP_TAC TRANSITIVE_STEPWISE_LT THEN ASM_MESON_TAC[LT_TRANS];
      ALL_TAC] THEN
    EXISTS_TAC `q:num->num` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:num->num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ABBREV_TAC `r n = (q:num->num) (p(n:num))` THEN
    SUBGOAL_THEN `!m n. m < n ==> (r:num->num) m < r n` MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!n:num. ?x. x IN IMAGE (ITER (r n) cexp) (ball(z,d / &2)) /\ norm x <= c`
    MP_TAC THENL [ASM_MESON_TAC[]; REWRITE_TAC[EXISTS_IN_IMAGE]] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check is_forall o concl)) THEN
    REPEAT STRIP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`cball(z:complex,d / &2)`; `c:real`]) THEN
      REWRITE_TAC[COMPACT_CBALL; NOT_IMP] THEN CONJ_TAC THENL
       [TRANS_TAC SUBSET_TRANS `ball(z:complex,d)` THEN
        ASM_REWRITE_TAC[SUBSET_BALLS; DIST_REFL] THEN ASM_REAL_ARITH_TAC;
        DISCH_THEN(X_CHOOSE_THEN `n:num` (MP_TAC o SPEC `n:num`)) THEN
        REWRITE_TAC[GE; LE_REFL; GSYM REAL_NOT_LE] THEN
        ASM_MESON_TAC[REWRITE_RULE[SUBSET] BALL_SUBSET_CBALL]];
      MP_TAC(SPEC `v:complex->bool` LEMMA_6) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN
      REWRITE_TAC[SET_RULE `P /\ x IN real <=> real x /\ P`] THEN
      REWRITE_TAC[EXISTS_REAL; IN_IMAGE] THEN REWRITE_TAC[NOT_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`n:num`; `x:real`; `w:complex`] THEN
      DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN
      ASM_REWRITE_TAC[LIM_SEQUENTIALLY] THEN
      DISCH_THEN(MP_TAC o SPEC `&1`) THEN REWRITE_TAC[REAL_LT_01] THEN
      DISCH_THEN(X_CHOOSE_THEN `N:num` (LABEL_TAC "*")) THEN
      MP_TAC(SPEC `Re(g(w:complex)) + &1 - x` REAL_ARCH_SIMPLE) THEN
      DISCH_THEN(X_CHOOSE_TAC `M:num`) THEN
      REMOVE_THEN "*" (MP_TAC o SPEC `N + M + n:num`) THEN
      REWRITE_TAC[LE_ADD; dist] THEN
      DISCH_THEN(MP_TAC o MATCH_MP (MESON[COMPONENT_LE_NORM; REAL_LET_TRANS]
       `norm(x) < &1 ==> abs(x$1) < &1`)) THEN
      REWRITE_TAC[GSYM RE_DEF; RE_SUB; REAL_NOT_LT] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
       `g + &1 - x <= m ==> m + x <= f ==> &1 <= abs(f - g)`)) THEN
      TRANS_TAC REAL_LE_TRANS `(&N + &M) + x:real` THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; REWRITE_TAC[REAL_OF_NUM_ADD; ADD_ASSOC]] THEN
      SPEC_TAC(`N + M:num`,`m:num`) THEN GEN_TAC THEN
      SUBGOAL_THEN `m + n <= (r:num->num) (m + n)` MP_TAC THENL
       [ASM_MESON_TAC[MONOTONE_BIGGER]; REWRITE_TAC[LE_EXISTS]] THEN
      DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC) THEN
      TRANS_TAC REAL_LE_TRANS `(&m + &d) + x:real` THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; REWRITE_TAC[REAL_OF_NUM_ADD; ADD_ASSOC]] THEN
      ONCE_REWRITE_TAC[ARITH_RULE `(m + n) + d:num = n + (m + d)`] THEN
      SPEC_TAC(`m + d:num`,`d:num`) THEN
      SUBGOAL_THEN
       `!d. real(ITER (n + d) cexp w) /\
            &d + x <= Re(ITER (n + d) cexp w)`
       (fun th -> MESON_TAC[th]) THEN
      INDUCT_TAC THEN
      ASM_SIMP_TAC[ADD_CLAUSES; ITER; REAL_CX; RE_CX; REAL_ADD_LID;
                   REAL_LE_REFL; REAL_EXP; RE_CEXP] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[real]) THEN
      ASM_REWRITE_TAC[COS_0; GSYM REAL_OF_NUM_SUC] THEN
      MATCH_MP_TAC(REAL_ARITH
       `d + y <= x /\ &1 + x <= exp x ==> (d + &1) + y <= exp(x) * &1`) THEN
      ASM_REWRITE_TAC[REAL_EXP_LE_X]]] THEN
  REPEAT STRIP_TAC THEN
  MAP_EVERY ABBREV_TAC
   [`h = {z | Re z > &4}`;
    `s = {z | abs(Im z) <= pi / &3}`;
    `w = {z | abs(Im z) <= &2 * pi /\ abs(Im(cexp z)) <= &2 * pi}`] THEN
  SUBGOAL_THEN
   `FINITE {n | ~(IMAGE (ITER n cexp) v SUBSET h)}`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `exp(&4)`) THEN
    DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..N` THEN
    REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_NUMSEG; IN_ELIM_THM; LE_0] THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[NOT_LE] THEN DISCH_TAC THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN EXPAND_TAC "h" THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n + 1`; `w:complex`]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[ARITH_RULE `N < n ==> SUC n >= N`; GSYM ADD1] THEN
    REWRITE_TAC[real_gt; ITER; NORM_CEXP; REAL_EXP_MONO_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `FINITE {n | DISJOINT (IMAGE (ITER n cexp) v) real}`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `v:complex->bool` LEMMA_6) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num` (LABEL_TAC "*")) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..N` THEN
    REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_NUMSEG; LE_0; IN_ELIM_THM] THEN
    MATCH_MP_TAC(MESON[ARITH_RULE `~(n:num <= N) ==> n = N + (n - N)`]
     `(!d:num. ~P (N + d)) ==> (!n. P n ==> n <= N)`) THEN
    REWRITE_TAC[DISJOINT] THEN MATCH_MP_TAC num_INDUCTION THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; ITER_POINTLESS] THEN X_GEN_TAC `d:num` THEN
    REWRITE_TAC[IMAGE_o] THEN MATCH_MP_TAC(SET_RULE
     `(!x. real x ==> real(cexp x))
      ==> ~(s INTER real = {}) ==> ~(IMAGE cexp s INTER real = {})`) THEN
    REWRITE_TAC[REAL_EXP];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `INFINITE {n | IMAGE (ITER n cexp) v SUBSET h /\
                   ~(DISJOINT (IMAGE (ITER n cexp) v) real) /\
                   ~(IMAGE (ITER n cexp) v SUBSET s)}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SET_RULE
     `{x | P x /\ Q x /\ R x} =
      {x | R x} DIFF ({x | ~P x} UNION {x | ~Q x})`] THEN
    MATCH_MP_TAC INFINITE_DIFF_FINITE THEN
    ASM_REWRITE_TAC[FINITE_UNION; INFINITE] THEN
    DISCH_THEN(MP_TAC o ISPEC `\n:num. n` o
      MATCH_MP UPPER_BOUND_FINITE_SET) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `N:num` THEN
    SUBGOAL_THEN `?z. z IN IMAGE (ITER (N + 1) cexp) v /\ ~(real z)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(SET_RULE `~(s SUBSET t) ==> ?z. z IN s /\ ~t z`) THEN
      DISCH_THEN(MP_TAC o MATCH_MP SUBSET_INTERIOR) THEN
      REWRITE_TAC[INTERIOR_REAL] THEN MATCH_MP_TAC(SET_RULE
       `interior(IMAGE f s) = IMAGE f s /\ ~(s = {})
        ==> ~(interior(IMAGE f s) SUBSET {})`) THEN
      ASM_REWRITE_TAC[INTERIOR_EQ] THEN
      SPEC_TAC(`N + 1`,`n:num`) THEN
      INDUCT_TAC THEN ASM_REWRITE_TAC[ITER_POINTLESS; IMAGE_I; IMAGE_o] THEN
      MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
         OPEN_MAPPING_THM) THEN
      EXISTS_TAC `IMAGE (ITER n cexp) v` THEN
      ASM_REWRITE_TAC[SUBSET_REFL; HOLOMORPHIC_ON_CEXP] THEN
      ASM_SIMP_TAC[CONNECTED_CONTINUOUS_IMAGE; CONTINUOUS_ON_ITER_CEXP] THEN
      DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
      SUBGOAL_THEN `?x. x IN IMAGE (ITER n cexp) v` STRIP_ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPEC `x:complex` CEXP_NZ) THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC COMPLEX_DERIVATIVE_UNIQUE_AT THEN
      MAP_EVERY EXISTS_TAC [`cexp`; `x:complex`] THEN
      REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CEXP] THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
      MAP_EVERY EXISTS_TAC
       [`(\z. c):complex->complex`; `IMAGE (ITER n cexp) v`] THEN
      ASM_REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CONST] THEN ASM_MESON_TAC[];
      FIRST_X_ASSUM(MP_TAC o MATCH_MP LEMMA_2b) THEN
      EXPAND_TAC "s" THEN REWRITE_TAC[real_gt; IN_ELIM_THM; SUBSET] THEN
      DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
      DISCH_THEN(MP_TAC o SPEC `n + N + 1:num`) THEN REWRITE_TAC[] THEN
      ONCE_REWRITE_TAC[ITER_ADD_POINTLESS] THEN
      SIMP_TAC[ARITH_RULE `~(n + N + 1 <= N)`; IMAGE_o; GSYM REAL_NOT_LT] THEN
      ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `INFINITE {n | ~(IMAGE (ITER n cexp) v SUBSET w)}`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
        INFINITE_SUPERSET)) THEN
    GEN_REWRITE_TAC I [SUBSET] THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`IMAGE (ITER n cexp) v`; `s:complex->bool`]
        CONNECTED_INTER_FRONTIER) THEN
    ASM_SIMP_TAC[CONNECTED_CONTINUOUS_IMAGE; CONTINUOUS_ON_ITER_CEXP] THEN
    REWRITE_TAC[NOT_IMP] THEN REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
       `~(DISJOINT s real) ==> {x | real x} SUBSET t
        ==> ~(s INTER t = {})`)) THEN
      EXPAND_TAC "s" THEN SIMP_TAC[real; IN_ELIM_THM; SUBSET] THEN
      MP_TAC PI_POS THEN REAL_ARITH_TAC;
      ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `DISJOINT (frontier s) (w INTER h:complex->bool)`
    ASSUME_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
    EXPAND_TAC "s" THEN
    REWRITE_TAC[IM_DEF; FRONTIER_STRIP_COMPONENT_LE] THEN
    REWRITE_TAC[GSYM IM_DEF] THEN MATCH_MP_TAC(SET_RULE
     `(!x. x IN s /\ x IN u ==> ~(x IN t)) ==> DISJOINT s (t INTER u)`) THEN
    MAP_EVERY EXPAND_TAC ["h"; "w"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `z:complex` THEN REWRITE_TAC[IM_CEXP; real_gt] THEN
    STRIP_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[REAL_NOT_LE; REAL_ABS_MUL; REAL_ABS_EXP] THEN
    SUBGOAL_THEN `abs(sin(Im z)) = sqrt(&3) / &2` SUBST1_TAC THENL
     [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP (REAL_ARITH
       `abs x = a ==> x = a \/ x = --a`)) THEN
      REWRITE_TAC[SIN_NEG; SIN_PI3; REAL_ABS_NEG] THEN
      SIMP_TAC[REAL_ABS_REFL; REAL_LE_DIV; SQRT_POS_LE; REAL_POS];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
      `pi < &4 /\ &2 pow 4 <= x * y ==> &2 * pi < x * y / &2`) THEN
    CONJ_TAC THENL [MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= x /\ x * &1 <= x * s ==> a <= x * s`) THEN
    CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `exp(&4 * &1)` THEN CONJ_TAC THENL
       [REWRITE_TAC[REAL_EXP_N] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
        MP_TAC E_APPROX_32 THEN REAL_ARITH_TAC;
        REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      SUBST1_TAC(SYM SQRT_1) THEN MATCH_MP_TAC SQRT_MONO_LE THEN
      CONV_TAC REAL_RAT_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `INFINITE {n | ~(IMAGE (ITER n cexp) v SUBSET {z | abs(Im z) <= &2 * pi}) /\
                  ~DISJOINT (IMAGE (ITER n cexp) v) real}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SET_RULE `{x | P x /\ ~Q x} = {x | P x} DIFF {x | Q x}`] THEN
    MATCH_MP_TAC INFINITE_DIFF_FINITE THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `INFINITE {n | ~(IMAGE (ITER n cexp) v SUBSET w)}` THEN
    REWRITE_TAC[INFINITE; CONTRAPOS_THM] THEN
    EXPAND_TAC "w" THEN
    REWRITE_TAC[SET_RULE `{x | P x /\ Q x} = {x | P x} INTER {x | Q x}`;
                SUBSET_INTER; FINITE_SUBSET_NUMSEG] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
    ONCE_REWRITE_TAC[SUBSET] THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN
    REWRITE_TAC[IN_ELIM_THM; CONTRAPOS_THM; GSYM NOT_LT] THEN
    DISCH_THEN(fun th -> X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      MP_TAC(SPEC `k:num` th) THEN MP_TAC(SPEC `SUC k` th)) THEN
    ASM_SIMP_TAC[LT_SUC_LE; LT_IMP_LE; ITER_POINTLESS] THEN
    REWRITE_TAC[IMAGE_o] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `INFINITE {n | ~(IMAGE (ITER n cexp) v INTER {x | abs(Im x) = pi} = {})}`
  MP_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      INFINITE_SUPERSET)) THEN
    GEN_REWRITE_TAC I [SUBSET] THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; SUBSET; DISJOINT; IN_ELIM_THM] THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; IN_INTER; REAL_NOT_LE; real;
                IN_ELIM_THM; SET_RULE `x IN real <=> real x`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `b:complex` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `a:complex` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL
     [`IMAGE (lift o abs o Im) (IMAGE (ITER n cexp) v)`;
      `(lift o abs o Im) a`; `(lift o abs o Im) b`;
      `pi`; `1`] CONNECTED_IVT_COMPONENT) THEN
    ASM_SIMP_TAC[DIMINDEX_1; LE_REFL; FUN_IN_IMAGE] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [EXISTS_IN_IMAGE] THEN
    REWRITE_TAC[GSYM drop; o_THM; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [ALL_TAC; MP_TAC PI_POS THEN ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC CONNECTED_CONTINUOUS_IMAGE THEN
    ASM_SIMP_TAC[CONNECTED_CONTINUOUS_IMAGE; CONTINUOUS_ON_ITER_CEXP] THEN
    REWRITE_TAC[o_DEF; IM_DEF] THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_ABS_COMPONENT THEN
    REWRITE_TAC[CONTINUOUS_ON_ID];
    REWRITE_TAC[INFINITE]] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&1`) THEN REWRITE_TAC[FINITE_SUBSET_NUMSEG] THEN
  REWRITE_TAC[SUBSET; GE; IN_NUMSEG; LE_0; IN_ELIM_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
  REWRITE_TAC[GSYM NOT_LT; CONTRAPOS_THM] THEN
  REWRITE_TAC[IN_ELIM_THM; NOT_LT;
    SET_RULE `IMAGE f s INTER t = {} <=> !x. x IN s ==> ~(f x IN t)`] THEN
  DISCH_THEN(fun th ->
   X_GEN_TAC `n:num` THEN DISCH_TAC THEN X_GEN_TAC `x:complex` THEN
   DISCH_TAC THEN MP_TAC(ISPECL [`SUC(SUC n)`; `x:complex`] th)) THEN
  ASM_SIMP_TAC[ARITH_RULE `N < n ==> N <= SUC(SUC n)`; GSYM REAL_NOT_LE;
               CONTRAPOS_THM] THEN
  SIMP_TAC[ITER; NORM_CEXP; RE_CEXP] THEN
  ONCE_REWRITE_TAC[GSYM COS_ABS] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COS_PI; GSYM REAL_EXP_0; REAL_EXP_MONO_LE] THEN
  REWRITE_TAC[REAL_EXP_0; REAL_ARITH `x * -- &1 <= &0 <=> &0 <= x`] THEN
  REWRITE_TAC[REAL_EXP_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* Hence a strong form of topological transitivity.                          *)
(* ------------------------------------------------------------------------- *)

let STRONG = Miz3_inline.prove
 (`!u a. open u /\ ~(u = {}) /\ ~(a = Cx(&0))
         ==> ?n. a IN IMAGE (ITER n cexp) u`,
  ("@binding:Examples/misiurewicz.ml:1233:4:STRONG:0", {miz|forall u a.
    open u /\ ~(u = {}) /\ ~(a = Cx (&0))
    ==> (exists n. a IN IMAGE (ITER n cexp) u)
proof
  forall v a.
      open v /\
      ~(v = {}) /\
      connected v /\
      ~(Cx (&0) IN v) /\
      ~(a = Cx (&0))
      ==> (exists n. a IN IMAGE (ITER n cexp) v) [fact]
  proof
    let v be real^2->bool;
    let a be real^2;
    assume open v /\ ~(v = {}) /\ connected v /\ ~(Cx (&0) IN v) /\ ~(a = Cx (&0)) [hyp7];
    open v [part4] by MESON_TAC, hyp7;
    ~(v = {}) [part5] by MESON_TAC, hyp7;
    connected v [part6] by MESON_TAC, hyp7;
    ~(Cx (&0) IN v) [part7] by MESON_TAC, hyp7;
    ~(a = Cx (&0)) [part8] by MESON_TAC, hyp7;
    (forall n. ~(a IN IMAGE (ITER n cexp) v)) ==> false [sufficient15]
    proof
      assume forall n. ~(a IN IMAGE (ITER n cexp) v) [hyp8];
      forall q.
          ~((forall (m :num) n. (m :num) < n ==> q (m :num) < q n) /\
            (forall r.
                 ~((forall (m :num) n. (m :num) < n ==> r (m :num) < r n) /\
                   ((forall x.
                         x IN v
                         ==> ((\n. inv (ITER (q (r n)) cexp x)) --> Cx (&0))
                             sequentially) /\
                    (forall k c.
                         compact k /\ k SUBSET v
                         ==> (exists N.
                                  forall n x.
                                      n >= N /\ x IN k
                                      ==> c < norm (ITER (q (r n)) cexp x))) \/
                    (exists g.
                         g holomorphic_on v /\
                         (forall x.
                              x IN v
                              ==> ((\n. ITER (q (r n)) cexp x) --> g x)
                                  sequentially) /\
                         (forall k e.
                              compact k /\ k SUBSET v /\ &0 < e
                              ==> (exists N.
                                       forall n x.
                                           n >= N /\ x IN k
                                           ==> norm
                                               (ITER (q (r n)) cexp x - g x) <
                                               e))))))) [sufficient17]
      proof
        let q be num->num;
        now [sufficient18]
          assume forall m n. m < n ==> q m < q n [hyp9];
          thus (forall r.
               ~((forall m n. m < n ==> r m < r n) /\
                 ((forall x.
                       x IN v
                       ==> ((\n. inv (ITER (q (r n)) cexp x)) --> Cx (&0))
                           sequentially) /\
                  (forall k c.
                       compact k /\ k SUBSET v
                       ==> (exists N.
                                forall n x.
                                    n >= N /\ x IN k
                                    ==> c < norm (ITER (q (r n)) cexp x))) \/
                  (exists g.
                       g holomorphic_on v /\
                       (forall x.
                            x IN v
                            ==> ((\n. ITER (q (r n)) cexp x) --> g x)
                                sequentially) /\
                       (forall k e.
                            compact k /\ k SUBSET v /\ &0 < e
                            ==> (exists N.
                                     forall n x.
                                         n >= N /\ x IN k
                                         ==> norm (ITER (q (r n)) cexp x - g x) <
                                             e))))))
          ==> false
          proof
            (forall h.
                 h IN {ITER n cexp | n IN (:num)}
                 ==> h holomorphic_on v /\
                     (forall z. z IN v ==> ~(h z = Cx (&0)) /\ ~(h z = a))) /\
            (forall n. ITER (q n) cexp IN {ITER n cexp | n IN (:num)}) [sufficient21]
            proof
              thus forall h.
                  h IN {ITER n cexp | n IN (:num)}
                  ==> h holomorphic_on v /\
                      (forall z. z IN v ==> ~(h z = Cx (&0)) /\ ~(h z = a))
              proof
                (forall n z. z IN v ==> ~(ITER n cexp z = Cx (&0))) /\
                (forall n z. z IN v ==> ~(ITER n cexp z = a)) [sufficient25]
                proof
                  thus forall n z. z IN v ==> ~(ITER n cexp z = Cx (&0))
                  proof
                    forall z. z IN v ==> ~(ITER 0 cexp z = Cx (&0)) [base] by (REWRITE_TAC [ITER; CEXP_NZ] THEN ASM SET_TAC []), part4, part5, part6, part7, part8, hyp8, hyp9;
                    now [step]
                      let n be num;
                      thus forall z. z IN v ==> ~(ITER (SUC n) cexp z = Cx (&0)) by REWRITE_TAC [ITER; CEXP_NZ];
                    end;
                  qed by INDUCT_TAC, base, step;
                  thus forall n z. z IN v ==> ~(ITER n cexp z = a) by ASM SET_TAC [], part4, part5, part6, part7, part8, hyp8, hyp9;
                end;
                forall n z.
                    (z IN v ==> ~(ITER n cexp z = Cx (&0))) /\
                    (z IN v ==> ~(ITER n cexp z = a)) [sufficient24] by REWRITE_TAC [FORALL_AND_THM], sufficient25;
                forall n z.
                    z IN v ==> ~(ITER n cexp z = Cx (&0)) /\ ~(ITER n cexp z = a) [sufficient23] by REWRITE_TAC [TAUT `p ==> q /\ r <=> (p ==> q) /\ (p ==> r)`], sufficient24;
                forall n.
                    n IN (:num)
                    ==> ITER n cexp holomorphic_on v /\
                        (forall z.
                             z IN v
                             ==> ~(ITER n cexp z = Cx (&0)) /\ ~(ITER n cexp z = a)) [sufficient22] by REWRITE_TAC [IN_UNIV; HOLOMORPHIC_ON_ITER_CEXP], sufficient23;
              qed by REWRITE_TAC [FORALL_IN_GSPEC], sufficient22;
              thus forall n. ITER (q n) cexp IN {ITER n cexp | n IN (:num)} by SET_TAC [], part4, part5, part6, part7, part8, hyp8, hyp9;
            end;
            ((forall h.
                  h IN {ITER n cexp | n IN (:num)}
                  ==> h holomorphic_on v /\
                      (forall z. z IN v ==> ~(h z = Cx (&0)) /\ ~(h z = a))) /\
             (forall n. ITER (q n) cexp IN {ITER n cexp | n IN (:num)})
             ==> (exists r.
                      (forall m n. m < n ==> r m < r n) /\
                      ((forall x.
                            x IN v
                            ==> ((\n. inv (ITER (q (r n)) cexp x)) --> Cx (&0))
                                sequentially) /\
                       (forall k c.
                            compact k /\ k SUBSET v
                            ==> (exists N.
                                     forall n x.
                                         n >= N /\ x IN k
                                         ==> c < norm (ITER (q (r n)) cexp x))) \/
                       (exists g.
                            g holomorphic_on v /\
                            (forall x.
                                 x IN v
                                 ==> ((\n. ITER (q (r n)) cexp x) --> g x)
                                     sequentially) /\
                            (forall k e.
                                 compact k /\ k SUBSET v /\ &0 < e
                                 ==> (exists N.
                                          forall n x.
                                              n >= N /\ x IN k
                                              ==> norm
                                                  (ITER (q (r n)) cexp x - g x) <
                                                  e))))))
            ==> (exists r.
                     (forall m n. m < n ==> r m < r n) /\
                     ((forall x.
                           x IN v
                           ==> ((\n. inv (ITER (q (r n)) cexp x)) --> Cx (&0))
                               sequentially) /\
                      (forall k c.
                           compact k /\ k SUBSET v
                           ==> (exists N.
                                    forall n x.
                                        n >= N /\ x IN k
                                        ==> c < norm (ITER (q (r n)) cexp x))) \/
                      (exists g.
                           g holomorphic_on v /\
                           (forall x.
                                x IN v
                                ==> ((\n. ITER (q (r n)) cexp x) --> g x)
                                    sequentially) /\
                           (forall k e.
                                compact k /\ k SUBSET v /\ &0 < e
                                ==> (exists N.
                                         forall n x.
                                             n >= N /\ x IN k
                                             ==> norm (ITER (q (r n)) cexp x - g x) <
                                                 e))))) [sufficient20] by DISCH_THEN MATCH_MP_TAC, part4, part5, part6, part7, part8, hyp8, hyp9, sufficient21;
            (open v /\
             connected v /\
             ~(Cx (&0) = a) /\
             (forall h.
                  h IN {ITER n cexp | n IN (:num)}
                  ==> h holomorphic_on v /\
                      (forall z. z IN v ==> ~(h z = Cx (&0)) /\ ~(h z = a))) /\
             (forall n. (\n. ITER (q n) cexp) n IN {ITER n cexp | n IN (:num)})
             ==> (exists r.
                      (forall m n. m < n ==> r m < r n) /\
                      ((forall x.
                            x IN v
                            ==> ((\n. inv ((\n. ITER (q n) cexp) (r n) x)) -->
                                 Cx (&0))
                                sequentially) /\
                       (forall k c.
                            compact k /\ k SUBSET v
                            ==> (exists N.
                                     forall n x.
                                         n >= N /\ x IN k
                                         ==> c <
                                             norm ((\n. ITER (q n) cexp) (r n) x))) \/
                       (exists g.
                            g holomorphic_on v /\
                            (forall x.
                                 x IN v
                                 ==> ((\n. (\n. ITER (q n) cexp) (r n) x) --> g x)
                                     sequentially) /\
                            (forall k e.
                                 compact k /\ k SUBSET v /\ &0 < e
                                 ==> (exists N.
                                          forall n x.
                                              n >= N /\ x IN k
                                              ==> norm
                                                  ((\n. ITER (q n) cexp) (r n) x -
                                                   g x) <
                                                  e))))))
            ==> (forall r.
                     ~((forall m n. m < n ==> r m < r n) /\
                       ((forall x.
                             x IN v
                             ==> ((\n. inv (ITER (q (r n)) cexp x)) --> Cx (&0))
                                 sequentially) /\
                        (forall k c.
                             compact k /\ k SUBSET v
                             ==> (exists N.
                                      forall n x.
                                          n >= N /\ x IN k
                                          ==> c < norm (ITER (q (r n)) cexp x))) \/
                        (exists g.
                             g holomorphic_on v /\
                             (forall x.
                                  x IN v
                                  ==> ((\n. ITER (q (r n)) cexp x) --> g x)
                                      sequentially) /\
                             (forall k e.
                                  compact k /\ k SUBSET v /\ &0 < e
                                  ==> (exists N.
                                           forall n x.
                                               n >= N /\ x IN k
                                               ==> norm
                                                   (ITER (q (r n)) cexp x - g x) <
                                                   e))))))
            ==> false [sufficient19] by ASM_REWRITE_TAC [NOT_IMP; NOT_FORALL_THM], part4, part5, part6, part7, part8, hyp8, hyp9, sufficient20;
          qed by MP_TAC
            (ISPECL
               [`\n:num. ITER (q n) cexp`;
               `{ITER n cexp | n IN (:num)}`;
               `v:complex->bool`;
               `Cx(&0)`;
               `a:complex`] MONTEL_OMITTING), part4, part5, part6, part7, part8, hyp8, hyp9, sufficient19;
        end;
      qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), part4, part5, part6, part7, part8, hyp8, sufficient18;
      (open v /\ connected v /\ ~(v = {})
       ==> (exists q.
                (forall (m :num) n. (m :num) < n ==> q (m :num) < q n) /\
                (forall r.
                     (forall (m :num) n. (m :num) < n ==> r (m :num) < r n) /\
                     ((forall x.
                           x IN v
                           ==> ((\n. inv (ITER (q (r n)) cexp x)) -->
                                Cx (&0))
                               sequentially) /\
                      (forall k c.
                           compact k /\ k SUBSET v
                           ==> (exists N.
                                    forall n x.
                                        n >= N /\ x IN k
                                        ==> c < norm (ITER (q (r n)) cexp x))) \/
                      (exists g.
                           g holomorphic_on v /\
                           (forall x.
                                x IN v
                                ==> ((\n. ITER (q (r n)) cexp x) --> g x)
                                    sequentially) /\
                           (forall k e.
                                compact k /\ k SUBSET v /\ &0 < e
                                ==> (exists N.
                                         forall n x.
                                             n >= N /\ x IN k
                                             ==> norm
                                                 (ITER (q (r n)) cexp x -
                                                  g x) <
                                                 e))))
                     ==> false)))
      ==> false [sufficient16] by ASM_REWRITE_TAC [NOT_EXISTS_THM], part4, part5, part6, part7, part8, hyp8, sufficient17;
    qed by MP_TAC (SPEC `v:complex->bool` THEOREM), part4, part5, part6, part7, part8, hyp8, sufficient16;
  qed by MATCH_MP_TAC (MESON [] `((!x. ~P x) ==> F) ==> ?x. P x`), sufficient15;
  let u be real^2->bool;
  let a be real^2;
  assume open u /\ ~(u = {}) /\ ~(a = Cx (&0)) [hyp];
  open u [part] by MESON_TAC, hyp;
  ~(u = {}) [part2] by MESON_TAC, hyp;
  ~(a = Cx (&0)) [part3] by MESON_TAC, hyp;
  ~(u SUBSET {Cx (&0), a}) [first]
  proof
    (FINITE {Cx (&0), a} ==> FINITE u) ==> false [sufficient] by (REWRITE_TAC [FINITE_INSERT; FINITE_EMPTY] THEN ASM_MESON_TAC [FINITE_IMP_NOT_OPEN]), fact, part, part2, part3;
  qed by DISCH_THEN
    ((o) MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] FINITE_SUBSET))), fact, part, part2, part3, sufficient;
  ~(u SUBSET {Cx (&0), a}) ==> (exists n. a IN IMAGE (ITER n cexp) u) [second]
  proof
    now [sufficient3]
      let b be real^2;
      assume b IN u [hyp2];
      assume ~(b = Cx (&0)) [hyp3];
      assume ~(b = a) [hyp4];
      thus exists n. a IN IMAGE (ITER n cexp) u
      proof
        now [sufficient7]
          let r be real;
          assume &0 < r [hyp5];
          assume ball (b,r) SUBSET u [hyp6];
          thus exists n. a IN IMAGE (ITER n cexp) u
          proof
            open (ball (b,min r (min (norm b) (dist (b,a))))) /\
            ~(ball (b,min r (min (norm b) (dist (b,a)))) = {}) /\
            connected (ball (b,min r (min (norm b) (dist (b,a))))) /\
            ~(Cx (&0) IN ball (b,min r (min (norm b) (dist (b,a))))) /\
            ~(a = Cx (&0))
            ==> (exists n.
                     a IN
                     IMAGE (ITER n cexp)
                     (ball (b,min r (min (norm b) (dist (b,a)))))) [fact2] by SPECL
              [`ball(b:complex,min r (min (norm b) (dist(b,a))))`;
              `a:complex`], fact;
            ~(norm b < min r (min (norm b) (norm (b - a)))) [first2] by REAL_ARITH_TAC, part2, part3, hyp2, hyp3, hyp4, hyp5, hyp6;
            (exists n.
                 a IN
                 IMAGE (ITER n cexp) (ball (b,min r (min (norm b) (norm (b - a))))))
            ==> (exists n. a IN IMAGE (ITER n cexp) u) [second2]
            proof
              forall n.
                  a IN
                  IMAGE (ITER n cexp) (ball (b,min r (min (norm b) (norm (b - a)))))
                  ==> a IN IMAGE (ITER n cexp) u [sufficient12]
              proof
                let n be num;
                ball (b,min r (min (norm b) (norm (b - a)))) SUBSET ball (b,r) /\
                ball (b,r) SUBSET u [sufficient14] by (ASM_REWRITE_TAC [SUBSET_BALLS; DIST_REFL] THEN REAL_ARITH_TAC), part2, part3, hyp2, hyp3, hyp4, hyp5, hyp6;
                ball (b,min r (min (norm b) (norm (b - a)))) SUBSET u [sufficient13] by TRANS_TAC SUBSET_TRANS `ball(b:complex,r)`, part2, part3, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient14;
              qed by MATCH_MP_TAC
                (SET_RULE `s SUBSET t ==> a IN IMAGE f s ==> a IN IMAGE f t`), sufficient13;
            qed by MATCH_MP_TAC MONO_EXISTS, sufficient12;
            (~(norm b < min r (min (norm b) (norm (b - a))))
             ==> (exists n.
                      a IN
                      IMAGE (ITER n cexp)
                      (ball (b,min r (min (norm b) (norm (b - a)))))))
            ==> (exists n. a IN IMAGE (ITER n cexp) u) [sufficient11] by ANTS_TAC, part2, part3, hyp2, hyp3, hyp4, hyp5, hyp6, first2, second2;
            (~(Cx (&0) IN ball (b,min r (min (norm b) (dist (b,a)))))
             ==> (exists n.
                      a IN
                      IMAGE (ITER n cexp)
                      (ball (b,min r (min (norm b) (dist (b,a)))))))
            ==> (exists n. a IN IMAGE (ITER n cexp) u) [sufficient10] by REWRITE_TAC [IN_BALL; dist; COMPLEX_SUB_RZERO], sufficient11;
            (~(min r (min (norm b) (dist (b,a))) <= &0) /\
             ~(Cx (&0) IN ball (b,min r (min (norm b) (dist (b,a)))))
             ==> (exists n.
                      a IN
                      IMAGE (ITER n cexp)
                      (ball (b,min r (min (norm b) (dist (b,a)))))))
            ==> (exists n. a IN IMAGE (ITER n cexp) u) [sufficient9] by ASM_REWRITE_TAC [REAL_NOT_LE; REAL_LT_MIN; GSYM DIST_NZ; COMPLEX_NORM_NZ], part2, part3, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient10;
            (open (ball (b,min r (min (norm b) (dist (b,a))))) /\
             ~(ball (b,min r (min (norm b) (dist (b,a)))) = {}) /\
             connected (ball (b,min r (min (norm b) (dist (b,a))))) /\
             ~(Cx (&0) IN ball (b,min r (min (norm b) (dist (b,a))))) /\
             ~(a = Cx (&0))
             ==> (exists n.
                      a IN
                      IMAGE (ITER n cexp)
                      (ball (b,min r (min (norm b) (dist (b,a)))))))
            ==> (exists n. a IN IMAGE (ITER n cexp) u) [sufficient8] by ASM_REWRITE_TAC [OPEN_BALL; CONNECTED_BALL; BALL_EQ_EMPTY], part2, part3, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient9;
          qed by MATCH_MP_TAC, sufficient8, fact2;
        end;
        (exists e. &0 < e /\ ball (b,e) SUBSET u)
        ==> (exists n. a IN IMAGE (ITER n cexp) u) [sufficient6] by DISCH_THEN (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC), fact, part2, part3, hyp2, hyp3, hyp4, sufficient7;
        (b IN u ==> (exists e. &0 < e /\ ball (b,e) SUBSET u))
        ==> (exists n. a IN IMAGE (ITER n cexp) u) [sufficient5] by ASM_REWRITE_TAC [], fact, part2, part3, hyp2, hyp3, hyp4, sufficient6;
        (forall x. x IN u ==> (exists e. &0 < e /\ ball (x,e) SUBSET u))
        ==> (exists n. a IN IMAGE (ITER n cexp) u) [sufficient4] by DISCH_THEN ((o) MP_TAC (SPEC `b:complex`)), fact, part2, part3, hyp2, hyp3, hyp4, sufficient5;
      qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL])), fact, part, part2, part3, hyp2, hyp3, hyp4, sufficient4;
    end;
    (exists x. x IN u /\ ~(x = Cx (&0)) /\ ~(x = a))
    ==> (exists n. a IN IMAGE (ITER n cexp) u) [sufficient2] by DISCH_THEN (X_CHOOSE_THEN `b:complex` STRIP_ASSUME_TAC), fact, part, part2, part3, sufficient3;
  qed by REWRITE_TAC
    [SUBSET; IN_INSERT; NOT_IN_EMPTY; NOT_FORALL_THM; NOT_IMP; DE_MORGAN_THM], sufficient2;
qed by SUBGOAL_THEN `~(u SUBSET {Cx(&0),a})` MP_TAC, fact, part, part2, part3, first, second;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The usual formulation.                                                    *)
(* ------------------------------------------------------------------------- *)

let COROLLARY = Miz3_inline.prove
 (`!u v. open u /\ ~(u = {}) /\ open v /\ ~(v = {})
         ==> ?n. ~(IMAGE (ITER n cexp) u INTER v = {})`,
  ("@binding:Examples/misiurewicz.ml:1283:4:COROLLARY:0", {miz|forall u v.
    open u /\ ~(u = {}) /\ open v /\ ~(v = {})
    ==> (exists n. ~(IMAGE (ITER n cexp) u INTER v = {}))
proof
  let u v be real^2->bool;
  assume open u /\ ~(u = {}) /\ open v /\ ~(v = {}) [hyp];
  ~(v SUBSET {Cx (&0)}) [first]
  proof
    (FINITE {Cx (&0)} ==> FINITE v) ==> false [sufficient] by (REWRITE_TAC [FINITE_SING] THEN ASM_MESON_TAC [FINITE_IMP_NOT_OPEN]), hyp;
  qed by DISCH_THEN
    ((o) MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] FINITE_SUBSET))), hyp, sufficient;
  ~(v SUBSET {Cx (&0)})
  ==> (exists n. ~(IMAGE (ITER n cexp) u INTER v = {})) [second]
  proof
    now [sufficient3]
      let b be real^2;
      assume b IN v [hyp2];
      assume ~(b = Cx (&0)) [hyp3];
      thus exists n. ~(IMAGE (ITER n cexp) u INTER v = {})
      proof
        (open u /\ ~(u = {}) /\ ~(b = Cx (&0))
         ==> (exists n. b IN IMAGE (ITER n cexp) u))
        ==> (exists n. ~(IMAGE (ITER n cexp) u INTER v = {})) [sufficient4] by (ASM_REWRITE_TAC [] THEN ASM SET_TAC []), hyp, hyp2, hyp3;
      qed by MP_TAC (ISPECL [`u:complex->bool`; `b:complex`] STRONG), hyp, hyp2, hyp3, sufficient4;
    end;
    (exists a. a IN v /\ ~(a = Cx (&0)))
    ==> (exists n. ~(IMAGE (ITER n cexp) u INTER v = {})) [sufficient2] by DISCH_THEN (X_CHOOSE_THEN `b:complex` STRIP_ASSUME_TAC), hyp, sufficient3;
  qed by DISCH_THEN
    ((o) MP_TAC
       (MATCH_MP
          (SET_RULE `~(s SUBSET {z}) ==> ?a. a IN s /\ ~(a = z)`))), hyp, sufficient2;
qed by SUBGOAL_THEN `~(v SUBSET {Cx(&0)})` MP_TAC, hyp, first, second;
|miz}));;

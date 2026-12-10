(* ========================================================================= *)
(* Pi series in Bailey/Borwein/Plouffe "polylogarithmic constants" paper.    *)
(* ========================================================================= *)

needs "Library/transc.ml";;

let FACTOR_1X4_LEMMA = Miz3_inline.prove
 (`!x. (x * x + x * sqrt (&2) + &1) * (x * x - x * sqrt (&2) + &1) =
       &1 + x pow 4`,
  ("@binding:Examples/polylog.ml:7:4:FACTOR_1X4_LEMMA:0", {miz|!x. ((x * x + x * sqrt (&2) + &1) * (x * x - x * sqrt (&2) + &1) =
&1 + x pow 4)
proof
  forall x. &1 + (x * x) * x * x = &1 + x pow 4 [sufficient4] by (SUBST1_TAC (SYM (NUM_REDUCE_CONV `SUC(SUC(SUC(SUC 0)))`)) THEN REWRITE_TAC [real_pow; REAL_MUL_ASSOC; REAL_MUL_RID]);
  forall x. (&2 - &2) * x * x + &1 + (x * x) * x * x = &1 + x pow 4 [sufficient3] by REWRITE_TAC [REAL_SUB_REFL; REAL_MUL_LZERO; REAL_ADD_LID], sufficient4;
  forall x.
      (&2 - sqrt (&2) * sqrt (&2)) * x * x + &1 + (x * x) * x * x =
      &1 + x pow 4 [sufficient2] by SIMP_TAC [REWRITE_RULE [REAL_POW_2] SQRT_POW_2; REAL_POS], sufficient3;
  forall x.
      &2 * (x * x) * &1 +
      (x * x) * x * x - (x * sqrt (&2)) * x * sqrt (&2) +
      &1 * &1 =
      &1 + x pow 4 [sufficient] by REWRITE_TAC
    [REAL_ARITH
       `&2 * (x * x) * &1 + a - (x * s) * x * s + &1 * &1 =
     (&2 - s * s) * x * x + (&1 + a)`], sufficient2;
qed by REWRITE_TAC
  [REAL_ARITH
     `(a + b + c) * (a - b + c) = &2 * a * c + a * a - b * b + c * c`], sufficient;
|miz}));;

let MAGIC_DERIVATIVE = Miz3_inline.prove
 (`!x. abs(x) < &1
       ==> ((\x. ln((x - &1) pow 2) +
                 ln((x + &1) pow 2) +
                 ln((x pow 2 + x * sqrt(&2) + &1) /
                    (x pow 2 - x * sqrt(&2) + &1)) +
                 &2 * atn(x * sqrt(&2) + &1) +
                 &2 * atn(x * sqrt(&2) - &1) +
                 &2 * atn(x pow 2) -
                 ln(x pow 4 + &1))
            diffl ((&4 * sqrt(&2) -
                    &8 * x pow 3 -
                    &4 * sqrt(&2) * x pow 4 -
                    &8 * x pow 5) / (&1 - x pow 8)))(x)`,
  ("@binding:Examples/polylog.ml:20:4:MAGIC_DERIVATIVE:0", {miz|!x. (abs x < &1
==> ((\x.
          ln ((x - &1) pow 2) +
          ln ((x + &1) pow 2) +
          ln
          ((x pow 2 + x * sqrt (&2) + &1) /
           (x pow 2 - x * sqrt (&2) + &1)) +
          &2 * atn (x * sqrt (&2) + &1) +
          &2 * atn (x * sqrt (&2) - &1) +
          &2 * atn (x pow 2) - ln (x pow 4 + &1)) diffl
     (&4 * sqrt (&2) -
      &8 * x pow 3 -
      &4 * sqrt (&2) * x pow 4 -
      &8 * x pow 5) /
     (&1 - x pow 8))
    x)
proof
  let x be real;
  assume abs x < &1 [hyp];
  ((((&0 < (x - &1) pow 2 /\ &0 < (x + &1) pow 2) /\
     &0 < (x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1)) /\
    &0 < x pow 4 + &1) /\
   ~(x pow 2 - x * sqrt (&2) + &1 = &0)) /\
  ((((&0 < (x - &1) pow 2 /\ &0 < (x + &1) pow 2) /\
     &0 < (x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1)) /\
    &0 < x pow 4 + &1) /\
   ~(x pow 2 - x * sqrt (&2) + &1 = &0)
   ==> (((\x.
              ln ((x - &1) pow 2) +
              ln ((x + &1) pow 2) +
              ln
              ((x pow 2 + x * sqrt (&2) + &1) /
               (x pow 2 - x * sqrt (&2) + &1)) +
              &2 * atn (x * sqrt (&2) + &1) +
              &2 * atn (x * sqrt (&2) - &1) +
              &2 * atn (x pow 2) - ln (x pow 4 + &1)) diffl
         inv ((x - &1) pow 2) * (&2 * (x - &1) pow (2 - 1)) * (&1 - &0) +
         inv ((x + &1) pow 2) * (&2 * (x + &1) pow (2 - 1)) * (&1 + &0) +
         inv
         ((x pow 2 + x * sqrt (&2) + &1) /
          (x pow 2 - x * sqrt (&2) + &1)) *
         (((&2 * x pow (2 - 1)) * &1 + (&1 * sqrt (&2) + &0 * x) + &0) *
          (x pow 2 - x * sqrt (&2) + &1) -
          ((&2 * x pow (2 - 1)) * &1 - (&1 * sqrt (&2) + &0 * x) + &0) *
          (x pow 2 + x * sqrt (&2) + &1)) /
         (x pow 2 - x * sqrt (&2) + &1) pow 2 +
         (&0 * atn (x * sqrt (&2) + &1) +
          (inv (&1 + (x * sqrt (&2) + &1) pow 2) *
           ((&1 * sqrt (&2) + &0 * x) + &0)) *
          &2) +
         (&0 * atn (x * sqrt (&2) - &1) +
          (inv (&1 + (x * sqrt (&2) - &1) pow 2) *
           ((&1 * sqrt (&2) + &0 * x) - &0)) *
          &2) +
         (&0 * atn (x pow 2) +
          (inv (&1 + x pow 2 pow 2) * (&2 * x pow (2 - 1)) * &1) * &2) -
         inv (x pow 4 + &1) * ((&4 * x pow (4 - 1)) * &1 + &0))
        x <=>
        ((\x.
              ln ((x - &1) pow 2) +
              ln ((x + &1) pow 2) +
              ln
              ((x pow 2 + x * sqrt (&2) + &1) /
               (x pow 2 - x * sqrt (&2) + &1)) +
              &2 * atn (x * sqrt (&2) + &1) +
              &2 * atn (x * sqrt (&2) - &1) +
              &2 * atn (x pow 2) - ln (x pow 4 + &1)) diffl
         (&4 * sqrt (&2) -
          &8 * x pow 3 -
          &4 * sqrt (&2) * x pow 4 -
          &8 * x pow 5) /
         (&1 - x pow 8))
        x)) [sufficient3]
  proof
    thus (((&0 < (x - &1) pow 2 /\ &0 < (x + &1) pow 2) /\
      &0 < (x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1)) /\
     &0 < x pow 4 + &1) /\
    ~(x pow 2 - x * sqrt (&2) + &1 = &0)
    proof
      &0 < x pow 4 + &1 [branch]
      proof
        &0 <= x pow 4 [sufficient84] by (SUBST1_TAC (SYM (NUM_REDUCE_CONV `2 + 2`)) THEN REWRITE_TAC [REAL_POW_ADD; REAL_LE_SQUARE]), hyp;
      qed by MATCH_MP_TAC (REAL_ARITH `&0 <= x ==> &0 < x + &1`), sufficient84;
      &0 < x pow 4 + &1 ==> ~(x pow 2 - x * sqrt (&2) + &1 = &0) [branch2]
      proof
        &0 < (x * x + x * sqrt (&2) + &1) * (x * x - x * sqrt (&2) + &1)
        ==> ~(x pow 2 - x * sqrt (&2) + &1 = &0) [sufficient86] by (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LT_IMP_NZ)) THEN SIMP_TAC [REAL_POW_2; REAL_ENTIRE; DE_MORGAN_THM]), hyp;
        &0 < &1 + x pow 4 ==> ~(x pow 2 - x * sqrt (&2) + &1 = &0) [sufficient85] by ONCE_REWRITE_TAC [GSYM FACTOR_1X4_LEMMA], sufficient86;
      qed by GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [REAL_ADD_SYM], hyp, sufficient85;
      &0 < x pow 4 + &1 /\ ~(x pow 2 - x * sqrt (&2) + &1 = &0)
      ==> &0 <
          (x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1) [branch3]
      proof
        assume &0 < x pow 4 + &1 /\ ~(x pow 2 - x * sqrt (&2) + &1 = &0) [hyp9];
        exists y.
            &0 < y /\
            y <=
            (x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1) [sufficient87]
        proof
          take inv ((x pow 2 - x * sqrt (&2) + &1) * (x pow 2 - x * sqrt (&2) + &1)) *
          ((x pow 2 - x * sqrt (&2) + &1) * (x pow 2 - x * sqrt (&2) + &1)) *
          (x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1);
          thus &0 <
          inv ((x pow 2 - x * sqrt (&2) + &1) * (x pow 2 - x * sqrt (&2) + &1)) *
          ((x pow 2 - x * sqrt (&2) + &1) * (x pow 2 - x * sqrt (&2) + &1)) *
          (x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1)
          proof
            &0 <
            inv ((x pow 2 - x * sqrt (&2) + &1) * (x pow 2 - x * sqrt (&2) + &1)) /\
            &0 <
            ((x pow 2 - x * sqrt (&2) + &1) * (x pow 2 - x * sqrt (&2) + &1)) *
            (x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1) [sufficient89]
            proof
              thus &0 <
              inv ((x pow 2 - x * sqrt (&2) + &1) * (x pow 2 - x * sqrt (&2) + &1))
              proof
                &0 <= (x pow 2 - x * sqrt (&2) + &1) pow 2 [sufficient95] by REWRITE_TAC [REAL_LE_SQUARE; REAL_POW_2];
                &0 < (x pow 2 - x * sqrt (&2) + &1) pow 2 [sufficient94] by ASM_REWRITE_TAC
                  [REAL_ARITH `&0 < x <=> &0 <= x /\ ~(x = &0)`; REAL_POW_EQ_0], hyp, hyp9, sufficient95;
              qed by REWRITE_TAC [REAL_LT_INV_EQ; GSYM REAL_POW_2], sufficient94;
              thus &0 <
              ((x pow 2 - x * sqrt (&2) + &1) * (x pow 2 - x * sqrt (&2) + &1)) *
              (x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1)
              proof
                &0 <= x pow 4 [sufficient93] by (SUBST1_TAC (SYM (NUM_REDUCE_CONV `2 + 2`)) THEN REWRITE_TAC [REAL_POW_ADD; REAL_LE_SQUARE]), hyp, hyp9;
                &0 < &1 + x pow 4 [sufficient92] by MATCH_MP_TAC (REAL_ARITH `&0 <= x ==> &0 < &1 + x`), sufficient93;
                &0 < (x pow 2 + x * sqrt (&2) + &1) * (x pow 2 - x * sqrt (&2) + &1) [sufficient91] by REWRITE_TAC [REAL_POW_2; FACTOR_1X4_LEMMA], sufficient92;
                &0 < (x pow 2 - x * sqrt (&2) + &1) * (x pow 2 + x * sqrt (&2) + &1) [sufficient90] by ONCE_REWRITE_TAC [REAL_MUL_SYM], sufficient91;
              qed by ASM_SIMP_TAC [GSYM REAL_MUL_ASSOC; REAL_DIV_LMUL], hyp, hyp9, sufficient90;
            end;
          qed by MATCH_MP_TAC REAL_LT_MUL, sufficient89;
          thus inv ((x pow 2 - x * sqrt (&2) + &1) * (x pow 2 - x * sqrt (&2) + &1)) *
          ((x pow 2 - x * sqrt (&2) + &1) * (x pow 2 - x * sqrt (&2) + &1)) *
          (x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1) <=
          (x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1)
          proof
            (inv ((x pow 2 - x * sqrt (&2) + &1) * (x pow 2 - x * sqrt (&2) + &1)) *
             (x pow 2 - x * sqrt (&2) + &1) *
             (x pow 2 - x * sqrt (&2) + &1)) *
            (x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1) <=
            (x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1) [sufficient88] by (ASM_SIMP_TAC [REAL_MUL_LINV; REAL_ENTIRE; DE_MORGAN_THM] THEN REWRITE_TAC [REAL_LE_REFL; REAL_MUL_LID]), hyp, hyp9;
          qed by ONCE_REWRITE_TAC [REAL_MUL_ASSOC], sufficient88;
        end;
      qed by MATCH_MP_TAC REAL_LTE_TRANS, sufficient87;
      &0 < (x + &1) pow 2 [branch4]
      proof
        abs x < &1 ==> ~(x + &1 = &0) [sufficient98] by REAL_ARITH_TAC;
        ~(x + &1 = &0) [sufficient97] by MATCH_MP_TAC, sufficient98, hyp;
        &0 <= (x + &1) pow 2 /\ ~((x + &1) pow 2 = &0) [sufficient96] by REWRITE_TAC [REAL_POW_2; REAL_LE_SQUARE; REAL_ENTIRE], sufficient97;
      qed by REWRITE_TAC [REAL_ARITH `&0 < x <=> &0 <= x /\ ~(x = &0)`], sufficient96;
      &0 < (x - &1) pow 2 [branch5]
      proof
        abs x < &1 ==> ~(x - &1 = &0) [sufficient101] by REAL_ARITH_TAC;
        ~(x - &1 = &0) [sufficient100] by MATCH_MP_TAC, sufficient101, hyp;
        &0 <= (x - &1) pow 2 /\ ~((x - &1) pow 2 = &0) [sufficient99] by REWRITE_TAC [REAL_POW_2; REAL_LE_SQUARE; REAL_ENTIRE], sufficient100;
      qed by REWRITE_TAC [REAL_ARITH `&0 < x <=> &0 <= x /\ ~(x = &0)`], sufficient99;
      &0 < x pow 4 + &1 /\
      (&0 < x pow 4 + &1 ==> ~(x pow 2 - x * sqrt (&2) + &1 = &0)) /\
      (&0 < x pow 4 + &1 /\ ~(x pow 2 - x * sqrt (&2) + &1 = &0)
       ==> &0 <
           (x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1)) /\
      &0 < (x + &1) pow 2 /\
      &0 < (x - &1) pow 2 [sufficient83] by REPEAT CONJ_TAC, hyp, branch, branch2, branch3, branch4, branch5;
      &0 < (x - &1) pow 2 /\
      &0 < (x + &1) pow 2 /\
      &0 < (x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1) /\
      &0 < x pow 4 + &1 /\
      ~(x pow 2 - x * sqrt (&2) + &1 = &0) [sufficient82] by MATCH_MP_TAC
        (TAUT
           `a /\ (a ==> c) /\ (a /\ c ==> b) /\ d /\ e
            ==> e /\ d /\ b /\ a /\ c`), sufficient83;
    qed by REWRITE_TAC [GSYM CONJ_ASSOC], sufficient82;
    thus (((&0 < (x - &1) pow 2 /\ &0 < (x + &1) pow 2) /\
      &0 < (x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1)) /\
     &0 < x pow 4 + &1) /\
    ~(x pow 2 - x * sqrt (&2) + &1 = &0)
    ==> (((\x.
               ln ((x - &1) pow 2) +
               ln ((x + &1) pow 2) +
               ln
               ((x pow 2 + x * sqrt (&2) + &1) /
                (x pow 2 - x * sqrt (&2) + &1)) +
               &2 * atn (x * sqrt (&2) + &1) +
               &2 * atn (x * sqrt (&2) - &1) +
               &2 * atn (x pow 2) - ln (x pow 4 + &1)) diffl
          inv ((x - &1) pow 2) * (&2 * (x - &1) pow (2 - 1)) * (&1 - &0) +
          inv ((x + &1) pow 2) * (&2 * (x + &1) pow (2 - 1)) * (&1 + &0) +
          inv
          ((x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1)) *
          (((&2 * x pow (2 - 1)) * &1 + (&1 * sqrt (&2) + &0 * x) + &0) *
           (x pow 2 - x * sqrt (&2) + &1) -
           ((&2 * x pow (2 - 1)) * &1 - (&1 * sqrt (&2) + &0 * x) + &0) *
           (x pow 2 + x * sqrt (&2) + &1)) /
          (x pow 2 - x * sqrt (&2) + &1) pow 2 +
          (&0 * atn (x * sqrt (&2) + &1) +
           (inv (&1 + (x * sqrt (&2) + &1) pow 2) *
            ((&1 * sqrt (&2) + &0 * x) + &0)) *
           &2) +
          (&0 * atn (x * sqrt (&2) - &1) +
           (inv (&1 + (x * sqrt (&2) - &1) pow 2) *
            ((&1 * sqrt (&2) + &0 * x) - &0)) *
           &2) +
          (&0 * atn (x pow 2) +
           (inv (&1 + x pow 2 pow 2) * (&2 * x pow (2 - 1)) * &1) * &2) -
          inv (x pow 4 + &1) * ((&4 * x pow (4 - 1)) * &1 + &0))
         x <=>
         ((\x.
               ln ((x - &1) pow 2) +
               ln ((x + &1) pow 2) +
               ln
               ((x pow 2 + x * sqrt (&2) + &1) /
                (x pow 2 - x * sqrt (&2) + &1)) +
               &2 * atn (x * sqrt (&2) + &1) +
               &2 * atn (x * sqrt (&2) - &1) +
               &2 * atn (x pow 2) - ln (x pow 4 + &1)) diffl
          (&4 * sqrt (&2) -
           &8 * x pow 3 -
           &4 * sqrt (&2) * x pow 4 -
           &8 * x pow 5) /
          (&1 - x pow 8))
         x)
    proof
      assume (((&0 < (x - &1) pow 2 /\ &0 < (x + &1) pow 2) /\
        &0 < (x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1)) /\
       &0 < x pow 4 + &1) /\
      ~(x pow 2 - x * sqrt (&2) + &1 = &0) [hyp2];
      ~(x * x + x * sqrt (&2) + &1 = &0) /\
      ~(x * x - x * sqrt (&2) + &1 = &0)
      ==> ((x - &1) * inv (x - &1)) * inv (x - &1) * &2 +
          ((x + &1) * inv (x + &1)) * inv (x + &1) * &2 +
          (inv (x * x - x * sqrt (&2) + &1) * (x * x - x * sqrt (&2) + &1)) *
          (inv (x * x + x * sqrt (&2) + &1) *
           inv (x * x - x * sqrt (&2) + &1)) *
          &2 *
          sqrt (&2) *
          (&1 - x * x) +
          inv (x * x + x * sqrt (&2) + &1) * sqrt (&2) +
          inv (x * x - x * sqrt (&2) + &1) * sqrt (&2) +
          inv (&1 + x * x * x * x) * &2 * x * &2 -
          inv (x pow 4 + &1) * &4 * x pow 3 =
          (&4 * sqrt (&2) -
           &8 * x pow 3 -
           &4 * sqrt (&2) * x pow 4 -
           &8 * x pow 5) *
          inv (&1 - x pow 8) [sufficient31]
      proof
        assume ~(x * x + x * sqrt (&2) + &1 = &0) /\
        ~(x * x - x * sqrt (&2) + &1 = &0) [hyp3];
        forall other.
            inv (x * x + x * sqrt (&2) + &1) * sqrt (&2) +
            inv (x * x - x * sqrt (&2) + &1) * sqrt (&2) +
            other =
            other +
            &2 *
            sqrt (&2) *
            (&1 + x * x) *
            inv (x * x + x * sqrt (&2) + &1) *
            inv (x * x - x * sqrt (&2) + &1) [first]
        proof
          let other be real;
          exists z.
              ~(z = &0) /\
              z *
              (inv (x * x + x * sqrt (&2) + &1) * sqrt (&2) +
               inv (x * x - x * sqrt (&2) + &1) * sqrt (&2) +
               other) =
              z *
              (other +
               &2 *
               sqrt (&2) *
               (&1 + x * x) *
               inv (x * x + x * sqrt (&2) + &1) *
               inv (x * x - x * sqrt (&2) + &1)) [sufficient33]
          proof
            take (x * x + x * sqrt (&2) + &1) * (x * x - x * sqrt (&2) + &1);
            ~((x * x + x * sqrt (&2) + &1) * (x * x - x * sqrt (&2) + &1) = &0) /\
            (~((x * x + x * sqrt (&2) + &1) * (x * x - x * sqrt (&2) + &1) = &0)
             ==> ((x * x + x * sqrt (&2) + &1) * (x * x - x * sqrt (&2) + &1)) *
                 (inv (x * x + x * sqrt (&2) + &1) * sqrt (&2) +
                  inv (x * x - x * sqrt (&2) + &1) * sqrt (&2) +
                  other) =
                 ((x * x + x * sqrt (&2) + &1) * (x * x - x * sqrt (&2) + &1)) *
                 (other +
                  &2 *
                  sqrt (&2) *
                  (&1 + x * x) *
                  inv (x * x + x * sqrt (&2) + &1) *
                  inv (x * x - x * sqrt (&2) + &1))) [sufficient34]
            proof
              thus ~((x * x + x * sqrt (&2) + &1) * (x * x - x * sqrt (&2) + &1) = &0)
              proof
                &0 <= x pow 4 [sufficient44] by (SUBST1_TAC (SYM (NUM_REDUCE_CONV `2 + 2`)) THEN REWRITE_TAC [REAL_POW_ADD; REAL_LE_SQUARE]), hyp, hyp2, hyp3;
                ~(&1 + x pow 4 = &0) [sufficient43] by MATCH_MP_TAC (REAL_ARITH `&0 <= x ==> ~(&1 + x = &0)`), sufficient44;
              qed by REWRITE_TAC [FACTOR_1X4_LEMMA], sufficient43;
              thus ~((x * x + x * sqrt (&2) + &1) * (x * x - x * sqrt (&2) + &1) = &0)
              ==> ((x * x + x * sqrt (&2) + &1) * (x * x - x * sqrt (&2) + &1)) *
                  (inv (x * x + x * sqrt (&2) + &1) * sqrt (&2) +
                   inv (x * x - x * sqrt (&2) + &1) * sqrt (&2) +
                   other) =
                  ((x * x + x * sqrt (&2) + &1) * (x * x - x * sqrt (&2) + &1)) *
                  (other +
                   &2 *
                   sqrt (&2) *
                   (&1 + x * x) *
                   inv (x * x + x * sqrt (&2) + &1) *
                   inv (x * x - x * sqrt (&2) + &1))
              proof
                sqrt (&2) * (x * x - x * sqrt (&2) + &1) +
                sqrt (&2) * (x * x + x * sqrt (&2) + &1) =
                &2 * sqrt (&2) * (&1 + x * x) [sufficient42] by REWRITE_TAC [REAL_ARITH
                  `a * (x - y + z) + a * (x + y + z) = &2 * a * (x + z)`; REAL_ADD_AC];
                &1 * sqrt (&2) * (x * x - x * sqrt (&2) + &1) +
                &1 * sqrt (&2) * (x * x + x * sqrt (&2) + &1) =
                ((x * x + x * sqrt (&2) + &1) * inv (x * x + x * sqrt (&2) + &1)) *
                ((x * x - x * sqrt (&2) + &1) * inv (x * x - x * sqrt (&2) + &1)) *
                &2 *
                sqrt (&2) *
                (&1 + x * x) [sufficient41] by ASM_SIMP_TAC [REAL_MUL_RINV; REAL_MUL_LID; REAL_MUL_RID], hyp, hyp2, hyp3, sufficient42;
                &1 * sqrt (&2) * (x * x - x * sqrt (&2) + &1) +
                &1 * sqrt (&2) * (x * x + x * sqrt (&2) + &1) =
                (x * x + x * sqrt (&2) + &1) *
                (x * x - x * sqrt (&2) + &1) *
                &2 *
                sqrt (&2) *
                (&1 + x * x) *
                inv (x * x + x * sqrt (&2) + &1) *
                inv (x * x - x * sqrt (&2) + &1) [sufficient40] by ONCE_REWRITE_TAC
                  [AC REAL_MUL_AC
                     `p * n * x * y * z * p' * n' =
                      (p * p') * (n * n') * x * y * z`], sufficient41;
                (&1 * sqrt (&2)) * (x * x - x * sqrt (&2) + &1) +
                (&1 * sqrt (&2)) * (x * x + x * sqrt (&2) + &1) =
                ((x * x + x * sqrt (&2) + &1) * (x * x - x * sqrt (&2) + &1)) *
                (((&2 * sqrt (&2)) * (&1 + x * x)) * inv (x * x + x * sqrt (&2) + &1)) *
                inv (x * x - x * sqrt (&2) + &1) [sufficient39] by REWRITE_TAC [GSYM REAL_MUL_ASSOC], sufficient40;
                (&1 * sqrt (&2)) * (x * x - x * sqrt (&2) + &1) +
                (&1 * sqrt (&2)) * (x * x + x * sqrt (&2) + &1) +
                ((x * x + x * sqrt (&2) + &1) * (x * x - x * sqrt (&2) + &1)) * other =
                ((x * x + x * sqrt (&2) + &1) * (x * x - x * sqrt (&2) + &1)) *
                (other +
                 (((&2 * sqrt (&2)) * (&1 + x * x)) * inv (x * x + x * sqrt (&2) + &1)) *
                 inv (x * x - x * sqrt (&2) + &1)) [sufficient38] by REWRITE_TAC
                  [REAL_ARITH
                     `(a + b + x * other = x * (other + c)) <=> (a + b = x * c)`], sufficient39;
                ((x * x + x * sqrt (&2) + &1) *
                 inv (x * x + x * sqrt (&2) + &1) *
                 sqrt (&2)) *
                (x * x - x * sqrt (&2) + &1) +
                ((x * x - x * sqrt (&2) + &1) *
                 inv (x * x - x * sqrt (&2) + &1) *
                 sqrt (&2)) *
                (x * x + x * sqrt (&2) + &1) +
                (x * x + x * sqrt (&2) + &1) * (x * x - x * sqrt (&2) + &1) * other =
                ((x * x + x * sqrt (&2) + &1) * (x * x - x * sqrt (&2) + &1)) *
                (other +
                 &2 *
                 sqrt (&2) *
                 (&1 + x * x) *
                 inv (x * x + x * sqrt (&2) + &1) *
                 inv (x * x - x * sqrt (&2) + &1)) [sufficient37] by ASM_SIMP_TAC [REAL_MUL_ASSOC; REAL_MUL_RINV], hyp, hyp2, hyp3, sufficient38;
                ((x * x + x * sqrt (&2) + &1) * (x * x - x * sqrt (&2) + &1)) *
                (inv (x * x + x * sqrt (&2) + &1) * sqrt (&2) +
                 inv (x * x - x * sqrt (&2) + &1) * sqrt (&2) +
                 other) =
                ((x * x + x * sqrt (&2) + &1) * (x * x - x * sqrt (&2) + &1)) *
                (other +
                 &2 *
                 sqrt (&2) *
                 (&1 + x * x) *
                 inv (x * x + x * sqrt (&2) + &1) *
                 inv (x * x - x * sqrt (&2) + &1)) [sufficient36] by GEN_REWRITE_TAC LAND_CONV
                  [REAL_ARITH
                     `(x * y) * (a + b + c) = (x * a) * y + (y * b) * x + x * y * c`], hyp, hyp2, hyp3, sufficient37;
                ~(x * x + x * sqrt (&2) + &1 = &0) /\
                ~(x * x - x * sqrt (&2) + &1 = &0)
                ==> ((x * x + x * sqrt (&2) + &1) * (x * x - x * sqrt (&2) + &1)) *
                    (inv (x * x + x * sqrt (&2) + &1) * sqrt (&2) +
                     inv (x * x - x * sqrt (&2) + &1) * sqrt (&2) +
                     other) =
                    ((x * x + x * sqrt (&2) + &1) * (x * x - x * sqrt (&2) + &1)) *
                    (other +
                     &2 *
                     sqrt (&2) *
                     (&1 + x * x) *
                     inv (x * x + x * sqrt (&2) + &1) *
                     inv (x * x - x * sqrt (&2) + &1)) [sufficient35] by STRIP_TAC, hyp, hyp2, hyp3, sufficient36;
              qed by REWRITE_TAC [REAL_ENTIRE; DE_MORGAN_THM], sufficient35;
            end;
          qed by MATCH_MP_TAC (TAUT `~a /\ (~a ==> b) ==> ~a /\ b`), sufficient34;
        qed by MATCH_MP_TAC REAL_EQ_LCANCEL_IMP, sufficient33;
        ((x - &1) * inv (x - &1)) * inv (x - &1) * &2 +
        ((x + &1) * inv (x + &1)) * inv (x + &1) * &2 +
        (inv (x * x + x * sqrt (&2) + &1) * inv (x * x - x * sqrt (&2) + &1)) *
        &2 *
        sqrt (&2) *
        (&1 - x * x) +
        inv (&1 + x * x * x * x) * &2 * x * &2 -
        inv (x pow 4 + &1) * &4 * x pow 3 +
        &2 *
        sqrt (&2) *
        (&1 + x * x) *
        inv (x * x + x * sqrt (&2) + &1) *
        inv (x * x - x * sqrt (&2) + &1) =
        (&4 * sqrt (&2) -
         &8 * x pow 3 -
         &4 * sqrt (&2) * x pow 4 -
         &8 * x pow 5) *
        inv (&1 - x pow 8) [second]
        proof
          ~(x + &1 = &0) /\ ~(x - &1 = &0) [first2]
          proof
            thus ~(x + &1 = &0)
            proof
              &0 < (x + &1) pow 2 ==> ~(x + &1 = &0) [sufficient47] by (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LT_IMP_NZ)) THEN SIMP_TAC [REAL_POW_EQ_0; ARITH_EQ]), hyp, hyp2, hyp3;
            qed by MATCH_MP_TAC, sufficient47, hyp2;
            thus ~(x - &1 = &0)
            proof
              &0 < (x - &1) pow 2 ==> ~(x - &1 = &0) [sufficient46] by (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LT_IMP_NZ)) THEN SIMP_TAC [REAL_POW_EQ_0; ARITH_EQ]), hyp, hyp2, hyp3;
            qed by MATCH_MP_TAC, sufficient46, hyp2;
          end;
          now [second2]
            assume ~(x + &1 = &0) [hyp4];
            assume ~(x - &1 = &0) [hyp5];
            thus ((x - &1) * inv (x - &1)) * inv (x - &1) * &2 +
            ((x + &1) * inv (x + &1)) * inv (x + &1) * &2 +
            inv (&1 + x pow 4) * &2 * sqrt (&2) * (&1 - x * x) +
            inv (&1 + x * x * x * x) * &2 * x * &2 -
            inv (x pow 4 + &1) * &4 * x pow 3 +
            &2 * sqrt (&2) * (&1 + x * x) * inv (&1 + x pow 4) =
            (&4 * sqrt (&2) -
             &8 * x pow 3 -
             &4 * sqrt (&2) * x pow 4 -
             &8 * x pow 5) *
            inv (&1 - x pow 8)
            proof
              exists z.
                  ~(z = &0) /\
                  z *
                  (inv (x - &1) * &2 +
                   inv (x + &1) * &2 +
                   &4 * sqrt (&2) * inv (&1 + x pow 4) +
                   inv (&1 + x * x * x * x) * &2 * x * &2 -
                   inv (x pow 4 + &1) * &4 * x pow 3) =
                  z *
                  (&4 * sqrt (&2) -
                   &8 * x pow 3 -
                   &4 * sqrt (&2) * x pow 4 -
                   &8 * x pow 5) *
                  inv (&1 - x pow 8) [sufficient50]
              proof
                take &1 - x pow 8;
                ~(&1 - x pow 8 = &0) /\
                (~(&1 - x pow 8 = &0)
                 ==> (&1 - x pow 8) *
                     (inv (x - &1) * &2 +
                      inv (x + &1) * &2 +
                      &4 * sqrt (&2) * inv (&1 + x pow 4) +
                      inv (&1 + x * x * x * x) * &2 * x * &2 -
                      inv (x pow 4 + &1) * &4 * x pow 3) =
                     (&1 - x pow 8) *
                     (&4 * sqrt (&2) -
                      &8 * x pow 3 -
                      &4 * sqrt (&2) * x pow 4 -
                      &8 * x pow 5) *
                     inv (&1 - x pow 8)) [sufficient51]
                proof
                  thus ~(&1 - x pow 8 = &0)
                  proof
                    ~(2 = 0) /\ &0 <= abs x /\ abs x < &1 [sufficient81] by ASM_REWRITE_TAC [REAL_ABS_POS; ARITH_EQ], hyp, hyp2, hyp3, hyp4, hyp5;
                    abs x pow 2 < &1 pow 2 [sufficient80] by MATCH_MP_TAC REAL_POW_LT2, sufficient81;
                    abs x pow 2 < &1 [sufficient79] by SUBST1_TAC (SYM (REAL_RAT_REDUCE_CONV `&1 pow 2`)), hyp, hyp2, hyp3, hyp4, hyp5, sufficient80;
                    x pow 2 < &1 [sufficient78] by ONCE_REWRITE_TAC [GSYM REAL_POW2_ABS], sufficient79;
                    x * x < &1 [sufficient77] by REWRITE_TAC [GSYM REAL_POW_2], sufficient78;
                    ~(4 = 0) /\ &0 <= x pow 2 /\ x pow 2 < &1 [sufficient76] by REWRITE_TAC [ARITH_EQ; REAL_POW_2; REAL_LE_SQUARE], sufficient77;
                    x pow 2 pow 4 < &1 pow 4 [sufficient75] by MATCH_MP_TAC REAL_POW_LT2, sufficient76;
                    x pow (2 * 4) < &1 pow 4 [sufficient74] by REWRITE_TAC [GSYM REAL_POW_POW], sufficient75;
                    x pow (2 * 4) < &1 [sufficient73] by SUBST1_TAC (SYM (REAL_RAT_REDUCE_CONV `&1 pow 4`)), hyp, hyp2, hyp3, hyp4, hyp5, sufficient74;
                    x pow 8 < &1 [sufficient72] by SUBST1_TAC (SYM (NUM_REDUCE_CONV `2 * 4`)), hyp, hyp2, hyp3, hyp4, hyp5, sufficient73;
                  qed by MATCH_MP_TAC (REAL_ARITH `x < &1 ==> ~(&1 - x = &0)`), sufficient72;
                  thus ~(&1 - x pow 8 = &0)
                  ==> (&1 - x pow 8) *
                      (inv (x - &1) * &2 +
                       inv (x + &1) * &2 +
                       &4 * sqrt (&2) * inv (&1 + x pow 4) +
                       inv (&1 + x * x * x * x) * &2 * x * &2 -
                       inv (x pow 4 + &1) * &4 * x pow 3) =
                      (&1 - x pow 8) *
                      (&4 * sqrt (&2) -
                       &8 * x pow 3 -
                       &4 * sqrt (&2) * x pow 4 -
                       &8 * x pow 5) *
                      inv (&1 - x pow 8)
                  proof
                    forall x. &1 - x pow 8 = (&1 + x pow 4) * (&1 - x pow 4) [first3]
                    proof
                      forall x. &1 - x pow 4 pow 2 = (&1 + x pow 4) * (&1 - x pow 4) [sufficient54] by (REWRITE_TAC [REAL_POW_2] THEN REAL_ARITH_TAC), hyp, hyp2, hyp3, hyp4, hyp5;
                      forall x. &1 - x pow (4 * 2) = (&1 + x pow 4) * (&1 - x pow 4) [sufficient53] by REWRITE_TAC [GSYM REAL_POW_POW], sufficient54;
                    qed by SUBST1_TAC (SYM (NUM_REDUCE_CONV `4 * 2`)), hyp, hyp2, hyp3, hyp4, hyp5, sufficient53;
                    ~((&1 + x pow 4) * (&1 - x pow 4) = &0)
                    ==> ((&1 + x pow 4) * (&1 - x pow 4)) *
                        (inv (x - &1) * &2 +
                         inv (x + &1) * &2 +
                         &4 * sqrt (&2) / (&1 + x pow 4) +
                         inv (&1 + x * x * x * x) * &2 * x * &2 -
                         inv (x pow 4 + &1) * &4 * x pow 3) =
                        &4 * sqrt (&2) -
                        &8 * x pow 3 -
                        &4 * sqrt (&2) * x pow 4 -
                        &8 * x pow 5 [second3]
                    proof
                      ~(&1 + x pow 4 = &0) /\ ~(&1 - x pow 4 = &0)
                      ==> ((&1 + x pow 4) * (&1 - x pow 4)) *
                          (inv (x - &1) * &2 +
                           inv (x + &1) * &2 +
                           &4 * sqrt (&2) / (&1 + x pow 4) +
                           inv (&1 + x * x * x * x) * &2 * x * &2 -
                           inv (x pow 4 + &1) * &4 * x pow 3) =
                          &4 * sqrt (&2) -
                          &8 * x pow 3 -
                          &4 * sqrt (&2) * x pow 4 -
                          &8 * x pow 5 [sufficient55]
                      proof
                        assume ~(&1 + x pow 4 = &0) /\ ~(&1 - x pow 4 = &0) [hyp6];
                        forall x. &1 - x pow 4 = (&1 + x pow 2) * (&1 - x pow 2) [first4]
                        proof
                          forall x. &1 - x pow 2 pow 2 = (&1 + x pow 2) * (&1 - x pow 2) [sufficient64] by (REWRITE_TAC [REAL_POW_2] THEN REAL_ARITH_TAC), hyp, hyp2, hyp3, hyp4, hyp5, hyp6;
                          forall x. &1 - x pow (2 * 2) = (&1 + x pow 2) * (&1 - x pow 2) [sufficient63] by REWRITE_TAC [GSYM REAL_POW_POW], sufficient64;
                        qed by SUBST1_TAC (SYM (NUM_REDUCE_CONV `2 * 2`)), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient63;
                        ~((&1 + x pow 2) * (&1 - x pow 2) = &0)
                        ==> ((&1 + x pow 2) * (&1 - x pow 2)) *
                            (inv (x - &1) * &2 + inv (x + &1) * &2) *
                            (&1 + x pow 4) +
                            ((&1 + x pow 2) * (&1 - x pow 2)) *
                            (&4 * sqrt (&2) + &2 * x * &2 - &4 * x pow 3) =
                            &4 * sqrt (&2) -
                            &8 * x pow 3 -
                            &4 * sqrt (&2) * x pow 4 -
                            &8 * x pow 5 [second4]
                        proof
                          ~(&1 + x pow 2 = &0) /\ ~(&1 - x pow 2 = &0)
                          ==> ((&1 + x pow 2) * (&1 - x pow 2)) *
                              (inv (x - &1) * &2 + inv (x + &1) * &2) *
                              (&1 + x pow 4) +
                              ((&1 + x pow 2) * (&1 - x pow 2)) *
                              (&4 * sqrt (&2) + &2 * x * &2 - &4 * x pow 3) =
                              &4 * sqrt (&2) -
                              &8 * x pow 3 -
                              &4 * sqrt (&2) * x pow 4 -
                              &8 * x pow 5 [sufficient65]
                          proof
                            assume ~(&1 + x pow 2 = &0) /\ ~(&1 - x pow 2 = &0) [hyp7];
                            forall x. &1 - x pow 2 = (&1 + x) * (&1 - x) [first5] by (REWRITE_TAC [REAL_POW_2] THEN REAL_ARITH_TAC), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
                            ~((&1 + x) * (&1 - x) = &0)
                            ==> ((&1 + x pow 2) * (&1 + x) * (&1 - x)) *
                                (inv (x - &1) * &2 + inv (x + &1) * &2) *
                                (&1 + x pow 4) +
                                ((&1 + x pow 2) * (&1 + x) * (&1 - x)) *
                                (&4 * sqrt (&2) + &2 * x * &2 - &4 * x pow 3) =
                                &4 * sqrt (&2) -
                                &8 * x pow 3 -
                                &4 * sqrt (&2) * x pow 4 -
                                &8 * x pow 5 [second5]
                            proof
                              ~(&1 + x = &0) /\ ~(&1 - x = &0)
                              ==> ((&1 + x pow 2) * (&1 + x) * (&1 - x)) *
                                  (inv (x - &1) * &2 + inv (x + &1) * &2) *
                                  (&1 + x pow 4) +
                                  ((&1 + x pow 2) * (&1 + x) * (&1 - x)) *
                                  (&4 * sqrt (&2) + &2 * x * &2 - &4 * x pow 3) =
                                  &4 * sqrt (&2) -
                                  &8 * x pow 3 -
                                  &4 * sqrt (&2) * x pow 4 -
                                  &8 * x pow 5 [sufficient67]
                              proof
                                assume ~(&1 + x = &0) /\ ~(&1 - x = &0) [hyp8];
                                -- &(SUC (SUC 0)) *
                                (&(SUC 0) + x * x * &1) *
                                (&(SUC 0) + x * x * x * x * &1) *
                                ((x + &(SUC 0)) * &(SUC 0) + (x - &(SUC 0)) * &(SUC 0)) +
                                ((&(SUC 0) + x * x * &1) * (&(SUC 0) + x) * (&(SUC 0) - x)) *
                                (&(SUC (SUC (SUC (SUC 0)))) * sqrt (&(SUC (SUC 0))) +
                                 &(SUC (SUC 0)) * x * &(SUC (SUC 0)) -
                                 &(SUC (SUC (SUC (SUC 0)))) * x * x * x * &1) =
                                &(SUC (SUC (SUC (SUC 0)))) * sqrt (&(SUC (SUC 0))) -
                                &(SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC 0)))))))) * x * x * x * &1 -
                                &(SUC (SUC (SUC (SUC 0)))) * sqrt (&(SUC (SUC 0))) * x * x * x * x * &1 -
                                &(SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC 0)))))))) *
                                x *
                                x *
                                x *
                                x *
                                x *
                                &1 [sufficient71] by (CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8;
                                -- &(SUC (SUC 0)) *
                                (&(SUC 0) + x pow SUC (SUC 0)) *
                                (&(SUC 0) + x pow SUC (SUC (SUC (SUC 0)))) *
                                ((x + &(SUC 0)) * &(SUC 0) + (x - &(SUC 0)) * &(SUC 0)) +
                                ((&(SUC 0) + x pow SUC (SUC 0)) * (&(SUC 0) + x) * (&(SUC 0) - x)) *
                                (&(SUC (SUC (SUC (SUC 0)))) * sqrt (&(SUC (SUC 0))) +
                                 &(SUC (SUC 0)) * x * &(SUC (SUC 0)) -
                                 &(SUC (SUC (SUC (SUC 0)))) * x pow SUC (SUC (SUC 0))) =
                                &(SUC (SUC (SUC (SUC 0)))) * sqrt (&(SUC (SUC 0))) -
                                &(SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC 0)))))))) *
                                x pow SUC (SUC (SUC 0)) -
                                &(SUC (SUC (SUC (SUC 0)))) *
                                sqrt (&(SUC (SUC 0))) *
                                x pow SUC (SUC (SUC (SUC 0))) -
                                &(SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC 0)))))))) *
                                x pow SUC (SUC (SUC (SUC (SUC 0)))) [sufficient70] by REWRITE_TAC [real_pow], sufficient71;
                                -- &2 *
                                (&1 + x pow 2) *
                                (&1 + x pow 4) *
                                ((x + &1) * &1 + (x - &1) * &1) +
                                ((&1 + x pow 2) * (&1 + x) * (&1 - x)) *
                                (&4 * sqrt (&2) + &2 * x * &2 - &4 * x pow 3) =
                                &4 * sqrt (&2) - &8 * x pow 3 - &4 * sqrt (&2) * x pow 4 - &8 * x pow 5 [sufficient69] by CONV_TAC (TOP_DEPTH_CONV num_CONV), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient70;
                                -- &2 *
                                (&1 + x pow 2) *
                                (&1 + x pow 4) *
                                ((x + &1) * (x - &1) * inv (x - &1) +
                                 (x - &1) * (x + &1) * inv (x + &1)) +
                                ((&1 + x pow 2) * (&1 + x) * (&1 - x)) *
                                (&4 * sqrt (&2) + &2 * x * &2 - &4 * x pow 3) =
                                &4 * sqrt (&2) - &8 * x pow 3 - &4 * sqrt (&2) * x pow 4 - &8 * x pow 5 [sufficient68] by ASM_SIMP_TAC [REAL_MUL_RINV], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, sufficient69;
                              qed by ONCE_REWRITE_TAC
                                [REAL_ARITH
                                   `(x12 * (p1 + p2) * (m1 - m2)) * (m' * &2 + p' * &2) * other =
                                  --(&2) * x12 * other *
                                  ((p2 + p1) * (m2 - m1) * m' + (m2 - m1) * (p2 + p1) * p')`], sufficient68;
                            qed by REWRITE_TAC [REAL_ENTIRE; DE_MORGAN_THM], sufficient67;
                            ~(&1 - x pow 2 = &0)
                            ==> ((&1 + x pow 2) * (&1 - x pow 2)) *
                                (inv (x - &1) * &2 + inv (x + &1) * &2) *
                                (&1 + x pow 4) +
                                ((&1 + x pow 2) * (&1 - x pow 2)) *
                                (&4 * sqrt (&2) + &2 * x * &2 - &4 * x pow 3) =
                                &4 * sqrt (&2) -
                                &8 * x pow 3 -
                                &4 * sqrt (&2) * x pow 4 -
                                &8 * x pow 5 [sufficient66] by SUBGOAL_THEN `!x. &1 - x pow 2 = (&1 + x) * (&1 - x)`
                              (fun th -> REWRITE_TAC [th]), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, first5, second5;
                          qed by MATCH_MP_TAC, sufficient66, hyp7;
                        qed by REWRITE_TAC [REAL_ENTIRE; DE_MORGAN_THM], sufficient65;
                        ~(&1 - x pow 4 = &0)
                        ==> (&1 - x pow 4) *
                            (inv (x - &1) * &2 + inv (x + &1) * &2) *
                            (&1 + x pow 4) +
                            (&1 - x pow 4) * (&4 * sqrt (&2) + &2 * x * &2 - &4 * x pow 3) =
                            &4 * sqrt (&2) -
                            &8 * x pow 3 -
                            &4 * sqrt (&2) * x pow 4 -
                            &8 * x pow 5 [sufficient62] by SUBGOAL_THEN
                          `!x. &1 - x pow 4 = (&1 + x pow 2) * (&1 - x pow 2)`
                          (fun th -> REWRITE_TAC [th]), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, first4, second4;
                        (&1 - x pow 4) *
                        (inv (x - &1) * &2 + inv (x + &1) * &2) *
                        (&1 + x pow 4) +
                        (&1 - x pow 4) * (&4 * sqrt (&2) + &2 * x * &2 - &4 * x pow 3) =
                        &4 * sqrt (&2) - &8 * x pow 3 - &4 * sqrt (&2) * x pow 4 - &8 * x pow 5 [sufficient61] by MATCH_MP_TAC, sufficient62, hyp6;
                        (&1 - x pow 4) *
                        (inv (x - &1) * &2 + inv (x + &1) * &2) *
                        (&1 + x pow 4) +
                        ((&1 + x pow 4) * inv (&1 + x pow 4)) *
                        (&1 - x pow 4) *
                        (&4 * sqrt (&2) + &2 * x * &2 - &4 * x pow 3) =
                        &4 * sqrt (&2) - &8 * x pow 3 - &4 * sqrt (&2) * x pow 4 - &8 * x pow 5 [sufficient60] by ASM_SIMP_TAC [REAL_MUL_RINV; REAL_MUL_LID], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient61;
                        ((&1 + x pow 4) * (&1 - x pow 4)) *
                        ((inv (x - &1) * &2 + inv (x + &1) * &2) +
                         inv (&1 + x pow 4) * (&4 * sqrt (&2) + &2 * x * &2 - &4 * x pow 3)) =
                        &4 * sqrt (&2) - &8 * x pow 3 - &4 * sqrt (&2) * x pow 4 - &8 * x pow 5 [sufficient59] by ONCE_REWRITE_TAC
                          [REAL_ARITH
                             `(p * m) * (x + inv(p) * y) = m * x * p + (p * inv(p)) * m * y`], sufficient60;
                        ((&1 + x pow 4) * (&1 - x pow 4)) *
                        (inv (x - &1) * &2 +
                         inv (x + &1) * &2 +
                         &4 * sqrt (&2) / (&1 + x pow 4) +
                         inv (&1 + x pow 4) * &2 * x * &2 - inv (&1 + x pow 4) * &4 * x pow 3) =
                        &4 * sqrt (&2) - &8 * x pow 3 - &4 * sqrt (&2) * x pow 4 - &8 * x pow 5 [sufficient58] by REWRITE_TAC
                          [real_div;
                          REAL_ARITH
                            `a + b + c1 * c2 * x + x * d - x * e =
                            (a + b) + x * (c1 * c2 + d - e)`], sufficient59;
                        ((&1 + x pow 4) * (&1 - x pow 4)) *
                        (inv (x - &1) * &2 +
                         inv (x + &1) * &2 +
                         &4 * sqrt (&2) / (&1 + x pow 4) +
                         inv (&1 + x pow 4) * &2 * x * &2 - inv (x pow 4 + &1) * &4 * x pow 3) =
                        &4 * sqrt (&2) - &8 * x pow 3 - &4 * sqrt (&2) * x pow 4 - &8 * x pow 5 [sufficient57] by SUBST1_TAC (SPECL [`x pow 4`; `&1`] REAL_ADD_SYM), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient58;
                        ((&1 + x pow 4) * (&1 - x pow 4)) *
                        (inv (x - &1) * &2 +
                         inv (x + &1) * &2 +
                         &4 * sqrt (&2) / (&1 + x pow 4) +
                         inv (&1 + x pow SUC (SUC 2)) * &2 * x * &2 -
                         inv (x pow 4 + &1) * &4 * x pow 3) =
                        &4 * sqrt (&2) - &8 * x pow 3 - &4 * sqrt (&2) * x pow 4 - &8 * x pow 5 [sufficient56] by CONV_TAC NUM_REDUCE_CONV, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient57;
                      qed by REWRITE_TAC [GSYM REAL_POW_2; GSYM (CONJUNCT2 real_pow)], sufficient56;
                    qed by REWRITE_TAC [REAL_ENTIRE; DE_MORGAN_THM], sufficient55;
                    ~(&1 - x pow 8 = &0)
                    ==> (&1 - x pow 8) *
                        (inv (x - &1) * &2 +
                         inv (x + &1) * &2 +
                         &4 * sqrt (&2) / (&1 + x pow 4) +
                         inv (&1 + x * x * x * x) * &2 * x * &2 -
                         inv (x pow 4 + &1) * &4 * x pow 3) =
                        &4 * sqrt (&2) -
                        &8 * x pow 3 -
                        &4 * sqrt (&2) * x pow 4 -
                        &8 * x pow 5 [sufficient52] by SUBGOAL_THEN
                      `!x. &1 - x pow 8 = (&1 + x pow 4) * (&1 - x pow 4)`
                      (fun th -> REWRITE_TAC [th]), hyp, hyp2, hyp3, hyp4, hyp5, first3, second3;
                  qed by SIMP_TAC [GSYM real_div; REAL_DIV_LMUL], hyp, hyp2, hyp3, hyp4, hyp5, sufficient52;
                end;
              qed by MATCH_MP_TAC (TAUT `a /\ (a ==> b) ==> a /\ b`), sufficient51;
              inv (x - &1) * &2 +
              inv (x + &1) * &2 +
              &4 * sqrt (&2) * inv (&1 + x pow 4) +
              inv (&1 + x * x * x * x) * &2 * x * &2 -
              inv (x pow 4 + &1) * &4 * x pow 3 =
              (&4 * sqrt (&2) -
               &8 * x pow 3 -
               &4 * sqrt (&2) * x pow 4 -
               &8 * x pow 5) *
              inv (&1 - x pow 8) [sufficient49] by MATCH_MP_TAC REAL_EQ_LCANCEL_IMP, sufficient50;
              inv (x - &1) * &2 +
              inv (x + &1) * &2 +
              inv (&1 + x pow 4) * &2 * sqrt (&2) * (&1 - x * x) +
              inv (&1 + x * x * x * x) * &2 * x * &2 -
              inv (x pow 4 + &1) * &4 * x pow 3 +
              &2 * sqrt (&2) * (&1 + x * x) * inv (&1 + x pow 4) =
              (&4 * sqrt (&2) -
               &8 * x pow 3 -
               &4 * sqrt (&2) * x pow 4 -
               &8 * x pow 5) *
              inv (&1 - x pow 8) [sufficient48] by REWRITE_TAC
                [REAL_ARITH
                   `i4 * &2 * s * (&1 - x2) + other + &2 * s * (&1 + x2) * i4 =
                  &4 * s * i4 + other`], sufficient49;
            qed by ASM_SIMP_TAC [REAL_MUL_RINV; REAL_MUL_LID], hyp, hyp2, hyp3, hyp4, hyp5, sufficient48;
          end;
          ((x - &1) * inv (x - &1)) * inv (x - &1) * &2 +
          ((x + &1) * inv (x + &1)) * inv (x + &1) * &2 +
          inv (&1 + x pow 4) * &2 * sqrt (&2) * (&1 - x * x) +
          inv (&1 + x * x * x * x) * &2 * x * &2 -
          inv (x pow 4 + &1) * &4 * x pow 3 +
          &2 * sqrt (&2) * (&1 + x * x) * inv (&1 + x pow 4) =
          (&4 * sqrt (&2) -
           &8 * x pow 3 -
           &4 * sqrt (&2) * x pow 4 -
           &8 * x pow 5) *
          inv (&1 - x pow 8) [sufficient45] by SUBGOAL_THEN `~(x + &1 = &0) /\ ~(x - &1 = &0)`
            STRIP_ASSUME_TAC, hyp, hyp2, hyp3, first2, second2;
        qed by REWRITE_TAC [GSYM REAL_INV_MUL; FACTOR_1X4_LEMMA], sufficient45;
        ((x - &1) * inv (x - &1)) * inv (x - &1) * &2 +
        ((x + &1) * inv (x + &1)) * inv (x + &1) * &2 +
        (inv (x * x + x * sqrt (&2) + &1) * inv (x * x - x * sqrt (&2) + &1)) *
        &2 *
        sqrt (&2) *
        (&1 - x * x) +
        inv (x * x + x * sqrt (&2) + &1) * sqrt (&2) +
        inv (x * x - x * sqrt (&2) + &1) * sqrt (&2) +
        inv (&1 + x * x * x * x) * &2 * x * &2 -
        inv (x pow 4 + &1) * &4 * x pow 3 =
        (&4 * sqrt (&2) -
         &8 * x pow 3 -
         &4 * sqrt (&2) * x pow 4 -
         &8 * x pow 5) *
        inv (&1 - x pow 8) [sufficient32] by SUBGOAL_THEN
          `!other. inv(x * x + x * sqrt (&2) + &1) * sqrt (&2) +
                    inv(x * x - x * sqrt (&2) + &1) * sqrt (&2) + other =
                    other + &2 * sqrt(&2) * (&1 + x * x) *
                            inv(x * x + x * sqrt (&2) + &1) *
                            inv(x * x - x * sqrt (&2) + &1)`
          (fun th -> ONCE_REWRITE_TAC [th]), hyp, hyp2, hyp3, first, second;
      qed by ASM_SIMP_TAC [REAL_MUL_LINV; REAL_MUL_LID], hyp, hyp2, hyp3, sufficient32;
      ~(&1 + x pow 4 = &0)
      ==> ((x - &1) * inv (x - &1)) * inv (x - &1) * &2 +
          ((x + &1) * inv (x + &1)) * inv (x + &1) * &2 +
          (inv (x * x - x * sqrt (&2) + &1) * (x * x - x * sqrt (&2) + &1)) *
          (inv (x * x + x * sqrt (&2) + &1) *
           inv (x * x - x * sqrt (&2) + &1)) *
          &2 *
          sqrt (&2) *
          (&1 - x * x) +
          inv (x * x + x * sqrt (&2) + &1) * sqrt (&2) +
          inv (x * x - x * sqrt (&2) + &1) * sqrt (&2) +
          inv (&1 + x * x * x * x) * &2 * x * &2 -
          inv (x pow 4 + &1) * &4 * x pow 3 =
          (&4 * sqrt (&2) -
           &8 * x pow 3 -
           &4 * sqrt (&2) * x pow 4 -
           &8 * x pow 5) *
          inv (&1 - x pow 8) [sufficient30] by REWRITE_TAC [GSYM FACTOR_1X4_LEMMA; REAL_ENTIRE; DE_MORGAN_THM], sufficient31;
      ~(&1 + x pow 2 pow 2 = &0)
      ==> ((x - &1) * inv (x - &1)) * inv (x - &1) * &2 +
          ((x + &1) * inv (x + &1)) * inv (x + &1) * &2 +
          (inv (x * x - x * sqrt (&2) + &1) * (x * x - x * sqrt (&2) + &1)) *
          (inv (x * x + x * sqrt (&2) + &1) *
           inv (x * x - x * sqrt (&2) + &1)) *
          &2 *
          sqrt (&2) *
          (&1 - x * x) +
          inv (x * x + x * sqrt (&2) + &1) * sqrt (&2) +
          inv (x * x - x * sqrt (&2) + &1) * sqrt (&2) +
          inv (&1 + x * x * x * x) * &2 * x * &2 -
          inv (x pow 4 + &1) * &4 * x pow 3 =
          (&4 * sqrt (&2) -
           &8 * x pow 3 -
           &4 * sqrt (&2) * x pow 4 -
           &8 * x pow 5) *
          inv (&1 - x pow 8) [sufficient29] by REWRITE_TAC [REAL_POW_POW; ARITH], sufficient30;
      ~(&1 + x pow 2 * x pow 2 = &0)
      ==> ((x - &1) * inv (x - &1)) * inv (x - &1) * &2 +
          ((x + &1) * inv (x + &1)) * inv (x + &1) * &2 +
          (inv (x * x - x * sqrt (&2) + &1) * (x * x - x * sqrt (&2) + &1)) *
          (inv (x * x + x * sqrt (&2) + &1) *
           inv (x * x - x * sqrt (&2) + &1)) *
          &2 *
          sqrt (&2) *
          (&1 - x * x) +
          inv (x * x + x * sqrt (&2) + &1) * sqrt (&2) +
          inv (x * x - x * sqrt (&2) + &1) * sqrt (&2) +
          inv (&1 + x * x * x * x) * &2 * x * &2 -
          inv (x pow 4 + &1) * &4 * x pow 3 =
          (&4 * sqrt (&2) -
           &8 * x pow 3 -
           &4 * sqrt (&2) * x pow 4 -
           &8 * x pow 5) *
          inv (&1 - x pow 8) [sufficient28] by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [GSYM REAL_POW_2], hyp, hyp2, sufficient29;
      &0 <= x pow 2 * x pow 2
      ==> ((x - &1) * inv (x - &1)) * inv (x - &1) * &2 +
          ((x + &1) * inv (x + &1)) * inv (x + &1) * &2 +
          (inv (x * x - x * sqrt (&2) + &1) * (x * x - x * sqrt (&2) + &1)) *
          (inv (x * x + x * sqrt (&2) + &1) *
           inv (x * x - x * sqrt (&2) + &1)) *
          &2 *
          sqrt (&2) *
          (&1 - x * x) +
          inv (x * x + x * sqrt (&2) + &1) * sqrt (&2) +
          inv (x * x - x * sqrt (&2) + &1) * sqrt (&2) +
          inv (&1 + x * x * x * x) * &2 * x * &2 -
          inv (x pow 4 + &1) * &4 * x pow 3 =
          (&4 * sqrt (&2) -
           &8 * x pow 3 -
           &4 * sqrt (&2) * x pow 4 -
           &8 * x pow 5) *
          inv (&1 - x pow 8) [sufficient27] by DISCH_THEN
        ((o) MP_TAC
           (MATCH_MP (REAL_ARITH `&0 <= x ==> ~(&1 + x = &0)`))), hyp, hyp2, sufficient28;
      ((x - &1) * inv (x - &1)) * inv (x - &1) * &2 +
      ((x + &1) * inv (x + &1)) * inv (x + &1) * &2 +
      (inv (x * x - x * sqrt (&2) + &1) * (x * x - x * sqrt (&2) + &1)) *
      (inv (x * x + x * sqrt (&2) + &1) * inv (x * x - x * sqrt (&2) + &1)) *
      &2 *
      sqrt (&2) *
      (&1 - x * x) +
      inv (x * x + x * sqrt (&2) + &1) * sqrt (&2) +
      inv (x * x - x * sqrt (&2) + &1) * sqrt (&2) +
      inv (&1 + x * x * x * x) * &2 * x * &2 -
      inv (x pow 4 + &1) * &4 * x pow 3 =
      (&4 * sqrt (&2) -
       &8 * x pow 3 -
       &4 * sqrt (&2) * x pow 4 -
       &8 * x pow 5) *
      inv (&1 - x pow 8) [sufficient26] by MP_TAC (SPEC `x pow 2` REAL_LE_SQUARE), hyp, hyp2, sufficient27;
      ((x - &1) * inv (x - &1)) * inv (x - &1) * &2 +
      ((x + &1) * inv (x + &1)) * inv (x + &1) * &2 +
      inv (x * x + x * sqrt (&2) + &1) *
      (x * x - x * sqrt (&2) + &1) *
      &2 *
      sqrt (&2) *
      (&1 - x * x) *
      inv (x * x - x * sqrt (&2) + &1) *
      inv (x * x - x * sqrt (&2) + &1) +
      inv (x * x + x * sqrt (&2) + &1) * sqrt (&2) +
      inv (x * x - x * sqrt (&2) + &1) * sqrt (&2) +
      inv (&1 + x * x * x * x) * &2 * x * &2 -
      inv (x pow 4 + &1) * &4 * x pow 3 =
      (&4 * sqrt (&2) -
       &8 * x pow 3 -
       &4 * sqrt (&2) * x pow 4 -
       &8 * x pow 5) *
      inv (&1 - x pow 8) [sufficient25] by REWRITE_TAC
        [REAL_ARITH
           `p' * n * &2 * s2 * aa * n' * n' =
           (n' * n) * (p' * n') * &2 * s2 * aa`], sufficient26;
      ((x - &1) * inv (x - &1)) * inv (x - &1) * &2 +
      ((x + &1) * inv (x + &1)) * inv (x + &1) * &2 +
      inv (x * x + x * sqrt (&2) + &1) *
      (x * x - x * sqrt (&2) + &1) *
      &2 *
      sqrt (&2) *
      (&1 - x * x) *
      inv (x * x - x * sqrt (&2) + &1) *
      inv (x * x - x * sqrt (&2) + &1) +
      (&2 * inv (&2)) * inv (x * x + x * sqrt (&2) + &1) * sqrt (&2) +
      (&2 * inv (&2)) * inv (x * x - x * sqrt (&2) + &1) * sqrt (&2) +
      inv (&1 + x * x * x * x) * &2 * x * &2 -
      inv (x pow 4 + &1) * &4 * x pow 3 =
      (&4 * sqrt (&2) -
       &8 * x pow 3 -
       &4 * sqrt (&2) * x pow 4 -
       &8 * x pow 5) *
      inv (&1 - x pow 8) [sufficient24] by SIMP_TAC [REAL_MUL_RINV; REAL_OF_NUM_EQ; ARITH_EQ; REAL_MUL_LID], hyp, hyp2, sufficient25;
      inv (x - &1) * inv (x - &1) * &2 * (x - &1) +
      inv (x + &1) * inv (x + &1) * &2 * (x + &1) +
      inv (x * x + x * sqrt (&2) + &1) *
      (x * x - x * sqrt (&2) + &1) *
      &2 *
      sqrt (&2) *
      (&1 - x * x) *
      inv (x * x - x * sqrt (&2) + &1) *
      inv (x * x - x * sqrt (&2) + &1) +
      inv (&2) * inv (x * x + x * sqrt (&2) + &1) * sqrt (&2) * &2 +
      inv (&2) * inv (x * x - x * sqrt (&2) + &1) * sqrt (&2) * &2 +
      inv (&1 + x * x * x * x) * &2 * x * &2 -
      inv (x pow 4 + &1) * &4 * x pow 3 =
      (&4 * sqrt (&2) -
       &8 * x pow 3 -
       &4 * sqrt (&2) * x pow 4 -
       &8 * x pow 5) *
      inv (&1 - x pow 8) [sufficient23] by REWRITE_TAC
        [REAL_ARITH `inv(x) * y * z * x = (x * inv(x)) * y * z`], sufficient24;
      inv (x - &1) * inv (x - &1) * &2 * (x - &1) +
      inv (x + &1) * inv (x + &1) * &2 * (x + &1) +
      inv (x * x + x * sqrt (&2) + &1) *
      (x * x - x * sqrt (&2) + &1) *
      &2 *
      sqrt (&2) *
      (&1 - x * x) *
      inv (x * x - x * sqrt (&2) + &1) *
      inv (x * x - x * sqrt (&2) + &1) +
      inv (&2 * (x * x + x * sqrt (&2) + &1)) * sqrt (&2) * &2 +
      inv (&2 * (x * x - x * sqrt (&2) + &1)) * sqrt (&2) * &2 +
      inv (&1 + x * x * x * x) * &2 * x * &2 -
      inv (x pow 4 + &1) * &4 * x pow 3 =
      (&4 * sqrt (&2) -
       &8 * x pow 3 -
       &4 * sqrt (&2) * x pow 4 -
       &8 * x pow 5) *
      inv (&1 - x pow 8) [sufficient22] by REWRITE_TAC [REAL_INV_MUL; GSYM REAL_MUL_ASSOC], sufficient23;
      inv (x - &1) * inv (x - &1) * &2 * (x - &1) +
      inv (x + &1) * inv (x + &1) * &2 * (x + &1) +
      inv (x * x + x * sqrt (&2) + &1) *
      (x * x - x * sqrt (&2) + &1) *
      &2 *
      sqrt (&2) *
      (&1 - x * x) *
      inv (x * x - x * sqrt (&2) + &1) *
      inv (x * x - x * sqrt (&2) + &1) +
      inv (&2 * (x * x + x * sqrt (&2) + &1)) * sqrt (&2) * &2 +
      inv (&2 * (&1 - x * sqrt (&2) + x * x)) * sqrt (&2) * &2 +
      inv (&1 + x * x * x * x) * &2 * x * &2 -
      inv (x pow 4 + &1) * &4 * x pow 3 =
      (&4 * sqrt (&2) -
       &8 * x pow 3 -
       &4 * sqrt (&2) * x pow 4 -
       &8 * x pow 5) *
      inv (&1 - x pow 8) [sufficient21] by REWRITE_TAC
        [REAL_ARITH `(&1 - x * a) + x * x = x * x - x * a + &1`], sufficient22;
      inv (x - &1) * inv (x - &1) * &2 * (x - &1) +
      inv (x + &1) * inv (x + &1) * &2 * (x + &1) +
      inv (x * x + x * sqrt (&2) + &1) *
      (x * x - x * sqrt (&2) + &1) *
      &2 *
      sqrt (&2) *
      (&1 - x * x) *
      inv (x * x - x * sqrt (&2) + &1) *
      inv (x * x - x * sqrt (&2) + &1) +
      inv (&2 * ((&1 + x * sqrt (&2)) + x * x)) * sqrt (&2) * &2 +
      inv (&2 * (&1 - x * sqrt (&2) + x * x)) * sqrt (&2) * &2 +
      inv (&1 + x * x * x * x) * &2 * x * &2 -
      inv (x pow 4 + &1) * &4 * x pow 3 =
      (&4 * sqrt (&2) -
       &8 * x pow 3 -
       &4 * sqrt (&2) * x pow 4 -
       &8 * x pow 5) *
      inv (&1 - x pow 8) [sufficient20] by REWRITE_TAC
        [REAL_ARITH `(&1 + x * a) + x * x = x * x + x * a + &1`], sufficient21;
      inv (x - &1) * inv (x - &1) * &2 * (x - &1) +
      inv (x + &1) * inv (x + &1) * &2 * (x + &1) +
      inv (x * x + x * sqrt (&2) + &1) *
      (x * x - x * sqrt (&2) + &1) *
      &2 *
      sqrt (&2) *
      (&1 - x * x) *
      inv (x * x - x * sqrt (&2) + &1) *
      inv (x * x - x * sqrt (&2) + &1) +
      inv (&2 * ((&1 + x * sqrt (&2)) + x * x)) * sqrt (&2) * &2 +
      inv (&2 * ((&1 + --(x * sqrt (&2))) + x * x)) * sqrt (&2) * &2 +
      inv (&1 + x * x * x * x) * &2 * x * &2 -
      inv (x pow 4 + &1) * &4 * x pow 3 =
      (&4 * sqrt (&2) -
       &8 * x pow 3 -
       &4 * sqrt (&2) * x pow 4 -
       &8 * x pow 5) *
      inv (&1 - x pow 8) [sufficient19] by REWRITE_TAC [GSYM real_sub], sufficient20;
      inv (x - &1) * inv (x - &1) * &2 * (x - &1) +
      inv (x + &1) * inv (x + &1) * &2 * (x + &1) +
      inv (x * x + x * sqrt (&2) + &1) *
      (x * x - x * sqrt (&2) + &1) *
      &2 *
      sqrt (&2) *
      (&1 - x * x) *
      inv (x * x - x * sqrt (&2) + &1) *
      inv (x * x - x * sqrt (&2) + &1) +
      inv (&2 * ((&1 + x * sqrt (&2)) + x * x)) * sqrt (&2) * &2 +
      inv (&2 * ((&1 + x * --sqrt (&2)) + x * x)) * sqrt (&2) * &2 +
      inv (&1 + x * x * x * x) * &2 * x * &2 -
      inv (x pow 4 + &1) * &4 * x pow 3 =
      (&4 * sqrt (&2) -
       &8 * x pow 3 -
       &4 * sqrt (&2) * x pow 4 -
       &8 * x pow 5) *
      inv (&1 - x pow 8) [sufficient18] by REWRITE_TAC [REAL_MUL_RNEG], sufficient19;
      inv (x - &1) * inv (x - &1) * &2 * (x - &1) +
      inv (x + &1) * inv (x + &1) * &2 * (x + &1) +
      inv (x * x + x * sqrt (&2) + &1) *
      (x * x - x * sqrt (&2) + &1) *
      &2 *
      sqrt (&2) *
      (&1 - x * x) *
      inv (x * x - x * sqrt (&2) + &1) *
      inv (x * x - x * sqrt (&2) + &1) +
      inv (&2 * (&1 + x * (sqrt (&2) + x))) * sqrt (&2) * &2 +
      inv (&2 * (&1 + x * (--sqrt (&2) + x))) * sqrt (&2) * &2 +
      inv (&1 + x * x * x * x) * &2 * x * &2 -
      inv (x pow 4 + &1) * &4 * x pow 3 =
      (&4 * sqrt (&2) -
       &8 * x pow 3 -
       &4 * sqrt (&2) * x pow 4 -
       &8 * x pow 5) *
      inv (&1 - x pow 8) [sufficient17] by REWRITE_TAC
        [REAL_ARITH `&1 + x * (a + b) = (&1 + x * a) + x * b`], sufficient18;
      inv (x - &1) * inv (x - &1) * &2 * (x - &1) +
      inv (x + &1) * inv (x + &1) * &2 * (x + &1) +
      inv (x * x + x * sqrt (&2) + &1) *
      (x * x - x * sqrt (&2) + &1) *
      &2 *
      sqrt (&2) *
      (&1 - x * x) *
      inv (x * x - x * sqrt (&2) + &1) *
      inv (x * x - x * sqrt (&2) + &1) +
      inv (&2 + &2 * x * (sqrt (&2) + x)) * sqrt (&2) * &2 +
      inv (&2 + &2 * x * (--sqrt (&2) + x)) * sqrt (&2) * &2 +
      inv (&1 + x * x * x * x) * &2 * x * &2 -
      inv (x pow 4 + &1) * &4 * x pow 3 =
      (&4 * sqrt (&2) -
       &8 * x pow 3 -
       &4 * sqrt (&2) * x pow 4 -
       &8 * x pow 5) *
      inv (&1 - x pow 8) [sufficient16] by REWRITE_TAC [REAL_ARITH `&2 + &2 * x = &2 * (&1 + x)`], sufficient17;
      inv (x - &1) * inv (x - &1) * &2 * (x - &1) +
      inv (x + &1) * inv (x + &1) * &2 * (x + &1) +
      inv (x * x + x * sqrt (&2) + &1) *
      (x * x - x * sqrt (&2) + &1) *
      &2 *
      sqrt (&2) *
      (&1 - x * x) *
      inv (x * x - x * sqrt (&2) + &1) *
      inv (x * x - x * sqrt (&2) + &1) +
      inv (&2 + &2 * x * sqrt (&2) + &2 * x * x) * sqrt (&2) * &2 +
      inv (&2 + &2 * x * --sqrt (&2) + &2 * x * x) * sqrt (&2) * &2 +
      inv (&1 + x * x * x * x) * &2 * x * &2 -
      inv (x pow 4 + &1) * &4 * x pow 3 =
      (&4 * sqrt (&2) -
       &8 * x pow 3 -
       &4 * sqrt (&2) * x pow 4 -
       &8 * x pow 5) *
      inv (&1 - x pow 8) [sufficient15] by REWRITE_TAC [GSYM REAL_ADD_LDISTRIB], sufficient16;
      inv (x - &1) * inv (x - &1) * &2 * (x - &1) +
      inv (x + &1) * inv (x + &1) * &2 * (x + &1) +
      inv (x * x + x * sqrt (&2) + &1) *
      (x * x - x * sqrt (&2) + &1) *
      &2 *
      sqrt (&2) *
      (&1 - x * x) *
      inv (x * x - x * sqrt (&2) + &1) *
      inv (x * x - x * sqrt (&2) + &1) +
      inv (&2 + &2 * x * sqrt (&2) + (sqrt (&2) * sqrt (&2)) * x * x) *
      sqrt (&2) *
      &2 +
      inv (&2 + &2 * x * --sqrt (&2) + (sqrt (&2) * sqrt (&2)) * x * x) *
      sqrt (&2) *
      &2 +
      inv (&1 + x * x * x * x) * &2 * x * &2 -
      inv (x pow 4 + &1) * &4 * x pow 3 =
      (&4 * sqrt (&2) -
       &8 * x pow 3 -
       &4 * sqrt (&2) * x pow 4 -
       &8 * x pow 5) *
      inv (&1 - x pow 8) [sufficient14] by SIMP_TAC [REWRITE_RULE [REAL_POW_2] SQRT_POW_2; REAL_POS], hyp, hyp2, sufficient15;
      inv (x - &1) * inv (x - &1) * &2 * (x - &1) +
      inv (x + &1) * inv (x + &1) * &2 * (x + &1) +
      inv (x * x + x * sqrt (&2) + &1) *
      (x * x - x * sqrt (&2) + &1) *
      &2 *
      sqrt (&2) *
      (&1 - x * x) *
      inv (x * x - x * sqrt (&2) + &1) *
      inv (x * x - x * sqrt (&2) + &1) +
      inv (&2 + &2 * x * sqrt (&2) + (sqrt (&2) * sqrt (&2)) * x * x) *
      sqrt (&2) *
      &2 +
      inv (&1 + (x * sqrt (&2) - &1) * (x * sqrt (&2) - &1)) * sqrt (&2) * &2 +
      inv (&1 + x * x * x * x) * &2 * x * &2 -
      inv (x pow 4 + &1) * &4 * x pow 3 =
      (&4 * sqrt (&2) -
       &8 * x pow 3 -
       &4 * sqrt (&2) * x pow 4 -
       &8 * x pow 5) *
      inv (&1 - x pow 8) [sufficient13] by REWRITE_TAC
        [REAL_ARITH
           `&1 + (x * s - &1) * (x * s - &1) =
          &2 + &2 * x * --s + (s * s) * x * x`], sufficient14;
      inv (x - &1) * inv (x - &1) * &2 * (x - &1) +
      inv (x + &1) * inv (x + &1) * &2 * (x + &1) +
      inv (x * x + x * sqrt (&2) + &1) *
      (x * x - x * sqrt (&2) + &1) *
      &2 *
      sqrt (&2) *
      (&1 - x * x) *
      inv (x * x - x * sqrt (&2) + &1) *
      inv (x * x - x * sqrt (&2) + &1) +
      inv (&1 + (x * sqrt (&2) + &1) * (x * sqrt (&2) + &1)) * sqrt (&2) * &2 +
      inv (&1 + (x * sqrt (&2) - &1) * (x * sqrt (&2) - &1)) * sqrt (&2) * &2 +
      inv (&1 + x * x * x * x) * &2 * x * &2 -
      inv (x pow 4 + &1) * &4 * x pow 3 =
      (&4 * sqrt (&2) -
       &8 * x pow 3 -
       &4 * sqrt (&2) * x pow 4 -
       &8 * x pow 5) *
      inv (&1 - x pow 8) [sufficient12] by REWRITE_TAC
        [REAL_ARITH
           `&1 + (x * s + &1) * (x * s + &1) =
          &2 + &2 * x * s + (s * s) * x * x`], sufficient13;
      inv ((x - &1) * (x - &1)) * &2 * (x - &1) +
      inv ((x + &1) * (x + &1)) * &2 * (x + &1) +
      inv ((x * x + x * sqrt (&2) + &1) / (x * x - x * sqrt (&2) + &1)) *
      (&2 * sqrt (&2) * (&1 - x * x)) /
      ((x * x - x * sqrt (&2) + &1) * (x * x - x * sqrt (&2) + &1)) +
      (inv (&1 + (x * sqrt (&2) + &1) * (x * sqrt (&2) + &1)) * sqrt (&2)) *
      &2 +
      (inv (&1 + (x * sqrt (&2) - &1) * (x * sqrt (&2) - &1)) * sqrt (&2)) *
      &2 +
      (inv (&1 + (x * x) * x * x) * &2 * x) * &2 -
      inv (x pow 4 + &1) * &4 * x pow 3 =
      (&4 * sqrt (&2) -
       &8 * x pow 3 -
       &4 * sqrt (&2) * x pow 4 -
       &8 * x pow 5) /
      (&1 - x pow 8) [sufficient11] by REWRITE_TAC [real_div; REAL_INV_MUL; REAL_INV_INV; GSYM REAL_MUL_ASSOC], sufficient12;
      inv ((x - &1) * (x - &1)) * &2 * (x - &1) +
      inv ((x + &1) * (x + &1)) * &2 * (x + &1) +
      inv ((x * x + x * sqrt (&2) + &1) / (x * x - x * sqrt (&2) + &1)) *
      (&2 * (sqrt (&2) * x * x + sqrt (&2) - (&2 * x) * x * sqrt (&2))) /
      ((x * x - x * sqrt (&2) + &1) * (x * x - x * sqrt (&2) + &1)) +
      (inv (&1 + (x * sqrt (&2) + &1) * (x * sqrt (&2) + &1)) * sqrt (&2)) *
      &2 +
      (inv (&1 + (x * sqrt (&2) - &1) * (x * sqrt (&2) - &1)) * sqrt (&2)) *
      &2 +
      (inv (&1 + (x * x) * x * x) * &2 * x) * &2 -
      inv (x pow 4 + &1) * &4 * x pow 3 =
      (&4 * sqrt (&2) -
       &8 * x pow 3 -
       &4 * sqrt (&2) * x pow 4 -
       &8 * x pow 5) /
      (&1 - x pow 8) [sufficient10] by REWRITE_TAC
        [REAL_ARITH
           `s * x * x + s - (&2 * x) * x * s = s * (&1 - x * x)`], sufficient11;
      inv ((x - &1) pow 2) * &2 * (x - &1) +
      inv ((x + &1) pow 2) * &2 * (x + &1) +
      inv ((x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1)) *
      (&2 *
       (sqrt (&2) * x pow 2 + sqrt (&2) * &1 - (&2 * x) * x * sqrt (&2))) /
      (x pow 2 - x * sqrt (&2) + &1) pow 2 +
      (inv (&1 + (x * sqrt (&2) + &1) pow 2) * sqrt (&2)) * &2 +
      (inv (&1 + (x * sqrt (&2) - &1) pow 2) * sqrt (&2)) * &2 +
      (inv (&1 + x pow 2 pow 2) * &2 * x) * &2 -
      inv (x pow 4 + &1) * &4 * x pow 3 =
      (&4 * sqrt (&2) -
       &8 * x pow 3 -
       &4 * sqrt (&2) * x pow 4 -
       &8 * x pow 5) /
      (&1 - x pow 8) [sufficient9] by REWRITE_TAC [REAL_POW_2; REAL_MUL_RID], sufficient10;
      inv ((x - &1) pow 2) * &2 * (x - &1) +
      inv ((x + &1) pow 2) * &2 * (x + &1) +
      inv ((x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1)) *
      ((&2 * x + sqrt (&2)) * (x pow 2 - x * sqrt (&2) + &1) -
       (&2 * x - sqrt (&2)) * (x pow 2 + x * sqrt (&2) + &1)) /
      (x pow 2 - x * sqrt (&2) + &1) pow 2 +
      (inv (&1 + (x * sqrt (&2) + &1) pow 2) * sqrt (&2)) * &2 +
      (inv (&1 + (x * sqrt (&2) - &1) pow 2) * sqrt (&2)) * &2 +
      (inv (&1 + x pow 2 pow 2) * &2 * x) * &2 -
      inv (x pow 4 + &1) * &4 * x pow 3 =
      (&4 * sqrt (&2) -
       &8 * x pow 3 -
       &4 * sqrt (&2) * x pow 4 -
       &8 * x pow 5) /
      (&1 - x pow 8) [sufficient8] by REWRITE_TAC
        [REAL_ARITH
           `(a + b) * (x - y + z) - (a - b) * (x + y + z) =
          &2 * (b * x + b * z - a * y)`], sufficient9;
      inv ((x - &1) pow 2) * &2 * (x - &1) pow 1 +
      inv ((x + &1) pow 2) * &2 * (x + &1) pow 1 +
      inv ((x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1)) *
      ((&2 * x pow 1 + sqrt (&2)) * (x pow 2 - x * sqrt (&2) + &1) -
       (&2 * x pow 1 - sqrt (&2)) * (x pow 2 + x * sqrt (&2) + &1)) /
      (x pow 2 - x * sqrt (&2) + &1) pow 2 +
      (inv (&1 + (x * sqrt (&2) + &1) pow 2) * sqrt (&2)) * &2 +
      (inv (&1 + (x * sqrt (&2) - &1) pow 2) * sqrt (&2)) * &2 +
      (inv (&1 + x pow 2 pow 2) * &2 * x pow 1) * &2 -
      inv (x pow 4 + &1) * &4 * x pow 3 =
      (&4 * sqrt (&2) -
       &8 * x pow 3 -
       &4 * sqrt (&2) * x pow 4 -
       &8 * x pow 5) /
      (&1 - x pow 8) [sufficient7] by REWRITE_TAC [REAL_POW_1], sufficient8;
      ((\x.
            ln ((x - &1) pow 2) +
            ln ((x + &1) pow 2) +
            ln
            ((x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1)) +
            &2 * atn (x * sqrt (&2) + &1) +
            &2 * atn (x * sqrt (&2) - &1) +
            &2 * atn (x pow 2) - ln (x pow 4 + &1)) diffl
       inv ((x - &1) pow 2) * &2 * (x - &1) pow 1 +
       inv ((x + &1) pow 2) * &2 * (x + &1) pow 1 +
       inv ((x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1)) *
       ((&2 * x pow 1 + sqrt (&2)) * (x pow 2 - x * sqrt (&2) + &1) -
        (&2 * x pow 1 - sqrt (&2)) * (x pow 2 + x * sqrt (&2) + &1)) /
       (x pow 2 - x * sqrt (&2) + &1) pow 2 +
       (inv (&1 + (x * sqrt (&2) + &1) pow 2) * sqrt (&2)) * &2 +
       (inv (&1 + (x * sqrt (&2) - &1) pow 2) * sqrt (&2)) * &2 +
       (inv (&1 + x pow 2 pow 2) * &2 * x pow 1) * &2 -
       inv (x pow 4 + &1) * &4 * x pow 3) =
      ((\x.
            ln ((x - &1) pow 2) +
            ln ((x + &1) pow 2) +
            ln
            ((x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1)) +
            &2 * atn (x * sqrt (&2) + &1) +
            &2 * atn (x * sqrt (&2) - &1) +
            &2 * atn (x pow 2) - ln (x pow 4 + &1)) diffl
       (&4 * sqrt (&2) -
        &8 * x pow 3 -
        &4 * sqrt (&2) * x pow 4 -
        &8 * x pow 5) /
       (&1 - x pow 8)) [sufficient6] by AP_TERM_TAC, sufficient7;
      ((\x.
            ln ((x - &1) pow 2) +
            ln ((x + &1) pow 2) +
            ln
            ((x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1)) +
            &2 * atn (x * sqrt (&2) + &1) +
            &2 * atn (x * sqrt (&2) - &1) +
            &2 * atn (x pow 2) - ln (x pow 4 + &1)) diffl
       inv ((x - &1) pow 2) * &2 * (x - &1) pow 1 +
       inv ((x + &1) pow 2) * &2 * (x + &1) pow 1 +
       inv ((x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1)) *
       ((&2 * x pow 1 + sqrt (&2)) * (x pow 2 - x * sqrt (&2) + &1) -
        (&2 * x pow 1 - sqrt (&2)) * (x pow 2 + x * sqrt (&2) + &1)) /
       (x pow 2 - x * sqrt (&2) + &1) pow 2 +
       (inv (&1 + (x * sqrt (&2) + &1) pow 2) * sqrt (&2)) * &2 +
       (inv (&1 + (x * sqrt (&2) - &1) pow 2) * sqrt (&2)) * &2 +
       (inv (&1 + x pow 2 pow 2) * &2 * x pow 1) * &2 -
       inv (x pow 4 + &1) * &4 * x pow 3)
      x <=>
      ((\x.
            ln ((x - &1) pow 2) +
            ln ((x + &1) pow 2) +
            ln
            ((x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1)) +
            &2 * atn (x * sqrt (&2) + &1) +
            &2 * atn (x * sqrt (&2) - &1) +
            &2 * atn (x pow 2) - ln (x pow 4 + &1)) diffl
       (&4 * sqrt (&2) -
        &8 * x pow 3 -
        &4 * sqrt (&2) * x pow 4 -
        &8 * x pow 5) /
       (&1 - x pow 8))
      x [sufficient5] by AP_THM_TAC, hyp, hyp2, sufficient6;
      ((\x.
            ln ((x - &1) pow 2) +
            ln ((x + &1) pow 2) +
            ln
            ((x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1)) +
            &2 * atn (x * sqrt (&2) + &1) +
            &2 * atn (x * sqrt (&2) - &1) +
            &2 * atn (x pow 2) - ln (x pow 4 + &1)) diffl
       inv ((x - &1) pow 2) * (&2 * (x - &1) pow 1) * (&1 - &0) +
       inv ((x + &1) pow 2) * (&2 * (x + &1) pow 1) * (&1 + &0) +
       inv ((x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1)) *
       (((&2 * x pow 1) * &1 + (&1 * sqrt (&2) + &0 * x) + &0) *
        (x pow 2 - x * sqrt (&2) + &1) -
        ((&2 * x pow 1) * &1 - (&1 * sqrt (&2) + &0 * x) + &0) *
        (x pow 2 + x * sqrt (&2) + &1)) /
       (x pow 2 - x * sqrt (&2) + &1) pow 2 +
       (&0 * atn (x * sqrt (&2) + &1) +
        (inv (&1 + (x * sqrt (&2) + &1) pow 2) *
         ((&1 * sqrt (&2) + &0 * x) + &0)) *
        &2) +
       (&0 * atn (x * sqrt (&2) - &1) +
        (inv (&1 + (x * sqrt (&2) - &1) pow 2) *
         ((&1 * sqrt (&2) + &0 * x) - &0)) *
        &2) +
       (&0 * atn (x pow 2) +
        (inv (&1 + x pow 2 pow 2) * (&2 * x pow 1) * &1) * &2) -
       inv (x pow 4 + &1) * ((&4 * x pow 3) * &1 + &0))
      x <=>
      ((\x.
            ln ((x - &1) pow 2) +
            ln ((x + &1) pow 2) +
            ln
            ((x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1)) +
            &2 * atn (x * sqrt (&2) + &1) +
            &2 * atn (x * sqrt (&2) - &1) +
            &2 * atn (x pow 2) - ln (x pow 4 + &1)) diffl
       (&4 * sqrt (&2) -
        &8 * x pow 3 -
        &4 * sqrt (&2) * x pow 4 -
        &8 * x pow 5) /
       (&1 - x pow 8))
      x [sufficient4] by REWRITE_TAC
        [REAL_MUL_RZERO;
        REAL_MUL_LZERO;
        REAL_MUL_LID;
        REAL_MUL_RID;
        REAL_SUB_RZERO;
        REAL_SUB_LZERO;
        REAL_SUB_REFL;
        REAL_ADD_LID;
        REAL_ADD_RID], sufficient5;
    qed by CONV_TAC NUM_REDUCE_CONV, hyp, hyp2, sufficient4;
  end;
  ((((&0 < (x - &1) pow 2 /\ &0 < (x + &1) pow 2) /\
     &0 < (x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1)) /\
    &0 < x pow 4 + &1) /\
   ~(x pow 2 - x * sqrt (&2) + &1 = &0)
   ==> ((\x.
             ln ((x - &1) pow 2) +
             ln ((x + &1) pow 2) +
             ln
             ((x pow 2 + x * sqrt (&2) + &1) /
              (x pow 2 - x * sqrt (&2) + &1)) +
             &2 * atn (x * sqrt (&2) + &1) +
             &2 * atn (x * sqrt (&2) - &1) +
             &2 * atn (x pow 2) - ln (x pow 4 + &1)) diffl
        inv ((x - &1) pow 2) * (&2 * (x - &1) pow (2 - 1)) * (&1 - &0) +
        inv ((x + &1) pow 2) * (&2 * (x + &1) pow (2 - 1)) * (&1 + &0) +
        inv
        ((x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1)) *
        (((&2 * x pow (2 - 1)) * &1 + (&1 * sqrt (&2) + &0 * x) + &0) *
         (x pow 2 - x * sqrt (&2) + &1) -
         ((&2 * x pow (2 - 1)) * &1 - (&1 * sqrt (&2) + &0 * x) + &0) *
         (x pow 2 + x * sqrt (&2) + &1)) /
        (x pow 2 - x * sqrt (&2) + &1) pow 2 +
        (&0 * atn (x * sqrt (&2) + &1) +
         (inv (&1 + (x * sqrt (&2) + &1) pow 2) *
          ((&1 * sqrt (&2) + &0 * x) + &0)) *
         &2) +
        (&0 * atn (x * sqrt (&2) - &1) +
         (inv (&1 + (x * sqrt (&2) - &1) pow 2) *
          ((&1 * sqrt (&2) + &0 * x) - &0)) *
         &2) +
        (&0 * atn (x pow 2) +
         (inv (&1 + x pow 2 pow 2) * (&2 * x pow (2 - 1)) * &1) * &2) -
        inv (x pow 4 + &1) * ((&4 * x pow (4 - 1)) * &1 + &0))
       x)
  ==> ((\x.
            ln ((x - &1) pow 2) +
            ln ((x + &1) pow 2) +
            ln
            ((x pow 2 + x * sqrt (&2) + &1) /
             (x pow 2 - x * sqrt (&2) + &1)) +
            &2 * atn (x * sqrt (&2) + &1) +
            &2 * atn (x * sqrt (&2) - &1) +
            &2 * atn (x pow 2) - ln (x pow 4 + &1)) diffl
       (&4 * sqrt (&2) -
        &8 * x pow 3 -
        &4 * sqrt (&2) * x pow 4 -
        &8 * x pow 5) /
       (&1 - x pow 8))
      x [sufficient2] by MATCH_MP_TAC
    (TAUT `a /\ (a ==> (b <=> c)) ==> (a ==> b) ==> c`), sufficient3;
  (&0 < (x - &1) pow 2
   ==> &0 < (x + &1) pow 2
   ==> &0 <
       (x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1)
   ==> &0 < x pow 4 + &1
   ==> ~(x pow 2 - x * sqrt (&2) + &1 = &0)
   ==> ((\x.
             ln ((x - &1) pow 2) +
             ln ((x + &1) pow 2) +
             ln
             ((x pow 2 + x * sqrt (&2) + &1) /
              (x pow 2 - x * sqrt (&2) + &1)) +
             &2 * atn (x * sqrt (&2) + &1) +
             &2 * atn (x * sqrt (&2) - &1) +
             &2 * atn (x pow 2) - ln (x pow 4 + &1)) diffl
        inv ((x - &1) pow 2) * (&2 * (x - &1) pow (2 - 1)) * (&1 - &0) +
        inv ((x + &1) pow 2) * (&2 * (x + &1) pow (2 - 1)) * (&1 + &0) +
        inv
        ((x pow 2 + x * sqrt (&2) + &1) / (x pow 2 - x * sqrt (&2) + &1)) *
        (((&2 * x pow (2 - 1)) * &1 + (&1 * sqrt (&2) + &0 * x) + &0) *
         (x pow 2 - x * sqrt (&2) + &1) -
         ((&2 * x pow (2 - 1)) * &1 - (&1 * sqrt (&2) + &0 * x) + &0) *
         (x pow 2 + x * sqrt (&2) + &1)) /
        (x pow 2 - x * sqrt (&2) + &1) pow 2 +
        (&0 * atn (x * sqrt (&2) + &1) +
         (inv (&1 + (x * sqrt (&2) + &1) pow 2) *
          ((&1 * sqrt (&2) + &0 * x) + &0)) *
         &2) +
        (&0 * atn (x * sqrt (&2) - &1) +
         (inv (&1 + (x * sqrt (&2) - &1) pow 2) *
          ((&1 * sqrt (&2) + &0 * x) - &0)) *
         &2) +
        (&0 * atn (x pow 2) +
         (inv (&1 + x pow 2 pow 2) * (&2 * x pow (2 - 1)) * &1) * &2) -
        inv (x pow 4 + &1) * ((&4 * x pow (4 - 1)) * &1 + &0))
       x)
  ==> ((\x.
            ln ((x - &1) pow 2) +
            ln ((x + &1) pow 2) +
            ln
            ((x pow 2 + x * sqrt (&2) + &1) /
             (x pow 2 - x * sqrt (&2) + &1)) +
            &2 * atn (x * sqrt (&2) + &1) +
            &2 * atn (x * sqrt (&2) - &1) +
            &2 * atn (x pow 2) - ln (x pow 4 + &1)) diffl
       (&4 * sqrt (&2) -
        &8 * x pow 3 -
        &4 * sqrt (&2) * x pow 4 -
        &8 * x pow 5) /
       (&1 - x pow 8))
      x [sufficient] by REWRITE_TAC [IMP_IMP], sufficient2;
qed by W
  ((o)
     ((o)
        ((o) ((o) ((o) MP_TAC (SPEC `x:real`)) DIFF_CONV) lhand)
        rator) snd), hyp, sufficient;
|miz}));;

let POLYLOG_CONVERGES = Miz3_inline.prove
 (`!a b x. ~(a = 0) /\ ~(b = 0) /\ abs(x) < &1
           ==> summable (\n. x pow (a * n + b) / &(a * n + b))`,
  ("@binding:Examples/polylog.ml:222:4:POLYLOG_CONVERGES:0", {miz|forall a b x.
    ~(a = 0) /\ ~(b = 0) /\ abs x < &1
    ==> summable (\n. x pow (a * n + b) / &(a * n + b))
proof
  let a b be num;
  let x be real;
  assume ~(a = 0) /\ ~(b = 0) /\ abs x < &1 [hyp];
  exists g.
      (exists N.
           forall n.
               n >= N
               ==> abs ((\n. x pow (a * n + b) / &(a * n + b)) n) <= g n) /\
      summable g [sufficient]
  proof
    take \n. abs x pow (a * n + b);
    thus exists N.
        forall n.
            n >= N
            ==> abs ((\n. x pow (a * n + b) / &(a * n + b)) n) <=
                (\n. abs x pow (a * n + b)) n
    proof
      take 0;
      let n be num;
      assume n >= 0 [hyp2];
      &0 <= abs (x pow (a * n + b)) /\ inv (&(a * n + b)) <= &1 [sufficient13] by (REWRITE_TAC [REAL_ABS_POS] THEN ASM_SIMP_TAC
        [REAL_INV_LE_1;
        REAL_OF_NUM_LE;
        ARITH_RULE `~(b = 0) ==> 1 <= a + b`]), hyp, hyp2;
      abs (x pow (a * n + b)) * inv (&(a * n + b)) <=
      abs (x pow (a * n + b)) * &1 [sufficient12] by MATCH_MP_TAC REAL_LE_LMUL, sufficient13;
      abs (x pow (a * n + b)) * inv (&(a * n + b)) <= abs (x pow (a * n + b)) [sufficient11] by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID], hyp, hyp2, sufficient12;
      abs (x pow (a * n + b)) / &(a * n + b) <= abs (x pow (a * n + b)) [sufficient10] by REWRITE_TAC [real_div], sufficient11;
    qed by REWRITE_TAC [REAL_ABS_DIV; GSYM REAL_ABS_POW; REAL_ABS_NUM], sufficient10;
    thus summable (\n. abs x pow (a * n + b))
    proof
      exists s. (\n. abs x pow b * abs x pow a pow n) sums s [sufficient4]
      proof
        take abs x pow b * inv (&1 - abs x pow a);
        ~(a = 0) /\ &0 <= abs x /\ abs x < &1 [sufficient9] by ASM_REWRITE_TAC [REAL_ABS_POS], hyp;
        abs x pow a < &1 pow a [sufficient8] by MATCH_MP_TAC REAL_POW_LT2, sufficient9;
        abs x pow a < &1 [sufficient7] by SUBST1_TAC (SYM (SPEC `a:num` REAL_POW_ONE)), hyp, sufficient8;
        abs (abs x pow a) < &1 [sufficient6] by REWRITE_TAC [REAL_ABS_POW; REAL_ABS_ABS], sufficient7;
        (\n. abs x pow a pow n) sums inv (&1 - abs x pow a) [sufficient5] by MATCH_MP_TAC GP, sufficient6;
      qed by MATCH_MP_TAC SER_CMUL, sufficient5;
      summable (\n. abs x pow b * abs x pow a pow n) [sufficient3] by REWRITE_TAC [summable], sufficient4;
      summable (\n. abs x pow (b + a * n)) [sufficient2] by REWRITE_TAC [REAL_POW_ADD; GSYM REAL_POW_POW], sufficient3;
    qed by ONCE_REWRITE_TAC [ADD_SYM], sufficient2;
  end;
qed by MATCH_MP_TAC SER_COMPAR, sufficient;
|miz}));;

let POLYLOG_DERIVATIVE = Miz3_inline.prove
 (`!a b x. ~(a = 0) /\ ~(b = 0) /\ abs(x) < &1
           ==> ((\x. suminf (\n. x pow (a * n + b) / &(a * n + b))) diffl
               (x pow (b - 1) / (&1 - x pow a)))(x)`,
  ("@binding:Examples/polylog.ml:247:4:POLYLOG_DERIVATIVE:0", {miz|!(a:num) (b:num) (x:real).
    ~((a:num) = 0) /\
    ~((b:num) = 0) /\
    (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_of_num:num->real)1)
    ==> ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   ((a:num) * (n:num) + (b:num)))
                   ((real_of_num:num->real)
                   ((a:num) * (n:num) +
                    (b:num))))) diffl
         (real_div:real->real->real)
         ((real_pow:real->num->real) (x:real) ((b:num) - 1))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) (a:num))))
        (x:real) [1]
proof
  !(b:num) (a:num) (x:real).
      (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
      ((real_of_num:num->real)1)
      ==> ~((b:num) = 0)
      ==> ~((a:num) = 0)
      ==> ((\(x:real).
                (suminf:(num->real)->real)
                (\(n:num).
                     (real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     ((a:num) * (n:num) + (b:num)))
                     ((real_of_num:num->real)
                     ((a:num) * (n:num) +
                      (b:num))))) diffl
           (real_div:real->real->real)
           ((real_pow:real->num->real) (x:real) ((b:num) - 1))
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
           ((real_pow:real->num->real) (x:real) (a:num))))
          (x:real) [2]
  proof
    let b a be num;
    let x be real;
    assume (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
           ((real_of_num:num->real)1) [3];
    assume ~((b:num) = 0) [4];
    assume ~((a:num) = 0) [5];
    ~((a:num) = 0) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_abs:real->real) (x:real)) /\
    (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_of_num:num->real)1) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [REAL_ABS_POS]),5,4,3;
    (real_lt:real->real->bool)
    ((real_pow:real->num->real) ((real_abs:real->real) (x:real))
    (a:num))
    ((real_pow:real->num->real) ((real_of_num:num->real)1) (a:num)) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_LT2),5,4,3,6;
    (real_lt:real->real->bool)
    ((real_pow:real->num->real) ((real_abs:real->real) (x:real))
    (a:num))
    ((real_of_num:num->real)1) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBST1_TAC (SYM (SPEC (parse_term "a:num") REAL_POW_ONE))),5,4,3,7;
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_pow:real->num->real) (x:real) (a:num)))
    ((real_of_num:num->real)1) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_POW]),5,4,3,8;
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_pow:real->num->real) (x:real) (a:num)))
    ((real_of_num:num->real)1)
    ==> ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   ((a:num) * (n:num) + (b:num)))
                   ((real_of_num:num->real)
                   ((a:num) * (n:num) +
                    (b:num))))) diffl
         (real_div:real->real->real)
         ((real_pow:real->num->real) (x:real) ((b:num) - 1))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) (a:num))))
        (x:real) [10]
    proof
      assume (real_lt:real->real->bool)
             ((real_abs:real->real)
             ((real_pow:real->num->real) (x:real) (a:num)))
             ((real_of_num:num->real)1) [11];
      (\(n:num).
           (real_pow:real->num->real)
           ((real_pow:real->num->real) (x:real) (a:num))
           (n:num)) sums
      (real_inv:real->real)
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
      ((real_pow:real->num->real) (x:real) (a:num)))
      ==> ((\(x:real).
                (suminf:(num->real)->real)
                (\(n:num).
                     (real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     ((a:num) * (n:num) + (b:num)))
                     ((real_of_num:num->real)
                     ((a:num) * (n:num) +
                      (b:num))))) diffl
           (real_div:real->real->real)
           ((real_pow:real->num->real) (x:real) ((b:num) - 1))
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
           ((real_pow:real->num->real) (x:real) (a:num))))
          (x:real) [12]
      proof
        assume (\(n:num).
                    (real_pow:real->num->real)
                    ((real_pow:real->num->real) (x:real) (a:num))
                    (n:num)) sums
               (real_inv:real->real)
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) (x:real) (a:num))) [13];
        !(k:real).
            (real_div:real->real->real)
            ((real_add:real->real->real)
             ((real_abs:real->real)
             ((real_pow:real->num->real) (x:real) (a:num)))
            ((real_of_num:num->real)1))
            ((real_of_num:num->real)2) =
            (k:real)
            ==> (summable:(num->real)->bool)
                (\(n:num).
                     (real_mul:real->real->real)
                     ((real_inv:real->real)
                     ((real_of_num:num->real)
                     ((a:num) * (n:num) +
                      (b:num))))
                     ((real_pow:real->num->real) (k:real) (n:num))) /\
                (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((real_pow:real->num->real) (x:real) (a:num)))
                ((real_abs:real->real) (k:real)) [14]
        proof
          let k be real;
          assume (real_div:real->real->real)
                 ((real_add:real->real->real)
                  ((real_abs:real->real)
                  ((real_pow:real->num->real) (x:real) (a:num)))
                 ((real_of_num:num->real)1))
                 ((real_of_num:num->real)2) =
                 (k:real) [15];
          (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_pow:real->num->real) (x:real) (a:num)))
          ((real_of_num:num->real)1)
          ==> (real_lt:real->real->bool)
              ((real_mul:real->real->real)
               ((real_abs:real->real)
               ((real_pow:real->num->real) (x:real) (a:num)))
              ((real_of_num:num->real)2))
              ((real_abs:real->real)
              ((real_add:real->real->real)
               ((real_abs:real->real)
               ((real_pow:real->num->real) (x:real) (a:num)))
              ((real_of_num:num->real)1))) /\
              (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_add:real->real->real)
               ((real_abs:real->real)
               ((real_pow:real->num->real) (x:real) (a:num)))
              ((real_of_num:num->real)1)))
              ((real_mul:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)2)) [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,3,13,15;
          (real_lt:real->real->bool)
          ((real_mul:real->real->real)
           ((real_abs:real->real)
           ((real_pow:real->num->real) (x:real) (a:num)))
          ((real_of_num:num->real)2))
          ((real_abs:real->real)
          ((real_add:real->real->real)
           ((real_abs:real->real)
           ((real_pow:real->num->real) (x:real) (a:num)))
          ((real_of_num:num->real)1))) /\
          (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_add:real->real->real)
           ((real_abs:real->real)
           ((real_pow:real->num->real) (x:real) (a:num)))
          ((real_of_num:num->real)1)))
          ((real_mul:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2)) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "abs(x pow a) < &1")),5,4,3,11,13,15,16;
          (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_pow:real->num->real) (x:real) (a:num)))
          ((real_abs:real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real)
            ((real_abs:real->real)
            ((real_pow:real->num->real) (x:real) (a:num)))
           ((real_of_num:num->real)1))
          ((real_of_num:num->real)2))) /\
          (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real)
            ((real_abs:real->real)
            ((real_pow:real->num->real) (x:real) (a:num)))
           ((real_of_num:num->real)1))
          ((real_of_num:num->real)2)))
          ((real_of_num:num->real)1) [18] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [REAL_ABS_DIV;
  REAL_ABS_NUM;
  REAL_LT_RDIV_EQ;
  REAL_LT_LDIV_EQ;
  REAL_OF_NUM_LT;
  ARITH]),5,4,3,11,13,15,17;
          (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_pow:real->num->real) (x:real) (a:num)))
          ((real_abs:real->real) (k:real)) /\
          (real_lt:real->real->bool) ((real_abs:real->real) (k:real))
          ((real_of_num:num->real)1) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "k"),5,4,3,11,13,15,18;
          (real_lt:real->real->bool) ((real_abs:real->real) (k:real))
          ((real_of_num:num->real)1)
          ==> (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_pow:real->num->real) (x:real) (a:num)))
              ((real_abs:real->real) (k:real))
          ==> (summable:(num->real)->bool)
              (\(n:num).
                   (real_mul:real->real->real)
                   ((real_inv:real->real)
                   ((real_of_num:num->real)
                   ((a:num) * (n:num) +
                    (b:num))))
                   ((real_pow:real->num->real) (k:real) (n:num))) /\
              (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_pow:real->num->real) (x:real) (a:num)))
              ((real_abs:real->real) (k:real)) [20]
          proof
            assume (real_lt:real->real->bool)
                   ((real_abs:real->real) (k:real))
                   ((real_of_num:num->real)1) [21];
            assume (real_lt:real->real->bool)
                   ((real_abs:real->real)
                   ((real_pow:real->num->real) (x:real) (a:num)))
                   ((real_abs:real->real) (k:real)) [22];
            !(n:num).
                (n:num) >= 0
                ==> (real_le:real->real->bool)
                    ((real_abs:real->real)
                    ((\(n:num).
                          (real_mul:real->real->real)
                          ((real_inv:real->real)
                          ((real_of_num:num->real)
                          ((a:num) * (n:num) +
                           (b:num))))
                          ((real_pow:real->num->real) (k:real) (n:num)))
                    (n:num)))
                    ((\(n:num).
                          (real_pow:real->num->real)
                          ((real_abs:real->real) (k:real))
                          (n:num))
                    (n:num)) [23]
            proof
              let n be num;
              (n:num) >= 0
              ==> (real_le:real->real->bool)
                  ((real_abs:real->real)
                  ((\(n:num).
                        (real_mul:real->real->real)
                        ((real_inv:real->real)
                        ((real_of_num:num->real)
                        ((a:num) * (n:num) +
                         (b:num))))
                        ((real_pow:real->num->real) (k:real) (n:num)))
                  (n:num)))
                  ((\(n:num).
                        (real_pow:real->num->real)
                        ((real_abs:real->real) (k:real))
                        (n:num))
                  (n:num)) [24]
              proof
                assume (n:num) >= 0 [25];
                (real_le:real->real->bool) ((real_of_num:num->real)1)
                ((real_of_num:num->real)((a:num) * (n:num) + (b:num))) [26]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [REAL_OF_NUM_LE; ARITH_RULE (parse_term "~(b = 0) ==> 1 <= a + b")]),5,4,3,11,13,15,22,21,25;
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((real_abs:real->real)
                ((real_pow:real->num->real) (k:real) (n:num))) /\
                (real_le:real->real->bool) ((real_of_num:num->real)1)
                ((real_of_num:num->real)((a:num) * (n:num) + (b:num))) [27]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_POS]),5,4,3,11,13,15,22,21,25,26;
                (real_le:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_abs:real->real)
                 ((real_pow:real->num->real) (k:real) (n:num)))
                ((real_of_num:num->real)1))
                ((real_mul:real->real->real)
                 ((real_abs:real->real)
                 ((real_pow:real->num->real) (k:real) (n:num)))
                ((real_of_num:num->real)((a:num) * (n:num) + (b:num)))) [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),5,4,3,11,13,15,22,21,25,27;
                (real_le:real->real->bool)
                ((real_abs:real->real)
                ((real_pow:real->num->real) (k:real) (n:num)))
                ((real_mul:real->real->real)
                 ((real_abs:real->real)
                 ((real_pow:real->num->real) (k:real) (n:num)))
                ((real_of_num:num->real)((a:num) * (n:num) + (b:num)))) [29]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID]),5,4,3,11,13,15,22,21,25,28;
                (real_le:real->real->bool)
                ((real_div:real->real->real)
                 ((real_abs:real->real)
                 ((real_pow:real->num->real) (k:real) (n:num)))
                ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                ((real_abs:real->real)
                ((real_pow:real->num->real) (k:real) (n:num))) [30]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_LE_LDIV_EQ;
  REAL_OF_NUM_LT;
  ARITH_RULE (parse_term "~(b = 0) ==> 0 < a + b")]),5,4,3,11,13,15,22,21,25,29;
                (real_le:real->real->bool)
                ((real_abs:real->real)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (k:real) (n:num))
                ((real_inv:real->real)
                ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))))
                ((real_pow:real->num->real)
                 ((real_abs:real->real) (k:real))
                (n:num)) [31]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM real_div; REAL_ABS_DIV; GSYM REAL_ABS_POW; REAL_ABS_NUM]),5,4,3,11,13,15,22,21,25,30;
                (real_le:real->real->bool)
                ((real_abs:real->real)
                ((real_mul:real->real->real)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                ((real_pow:real->num->real) (k:real) (n:num))))
                ((real_pow:real->num->real)
                 ((real_abs:real->real) (k:real))
                (n:num)) [32]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),5,4,3,11,13,15,22,21,25,31;
              qed
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),5,4,3,11,13,15,22,21,25,32;
            qed
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC)),5,4,3,11,13,15,22,21,24;
            ?(N:num).
                !(n:num).
                    (n:num) >= (N:num)
                    ==> (real_le:real->real->bool)
                        ((real_abs:real->real)
                        ((\(n:num).
                              (real_mul:real->real->real)
                              ((real_inv:real->real)
                              ((real_of_num:num->real)
                              ((a:num) * (n:num) +
                               (b:num))))
                              ((real_pow:real->num->real) (k:real)
                              (n:num)))
                        (n:num)))
                        ((\(n:num).
                              (real_pow:real->num->real)
                              ((real_abs:real->real) (k:real))
                              (n:num))
                        (n:num)) [33]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "0"))),5,4,3,11,13,15,22,21,23;
            (\(n:num).
                 (real_pow:real->num->real)
                 ((real_abs:real->real) (k:real))
                 (n:num)) sums
            (real_inv:real->real)
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
            ((real_abs:real->real) (k:real))) [34]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [GP; REAL_ABS_ABS]),5,4,3,11,13,15,22,21;
            ?(s:real).
                (\(n:num).
                     (real_pow:real->num->real)
                     ((real_abs:real->real) (k:real))
                     (n:num)) sums
                (s:real) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "inv(&1 - abs k)")),5,4,3,11,13,15,22,21,34;
            (summable:(num->real)->bool)
            (\(n:num).
                 (real_pow:real->num->real)
                 ((real_abs:real->real) (k:real))
                 (n:num)) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [summable]),5,4,3,11,13,15,22,21,35;
            (?(N:num).
                 !(n:num).
                     (n:num) >= (N:num)
                     ==> (real_le:real->real->bool)
                         ((real_abs:real->real)
                         ((\(n:num).
                               (real_mul:real->real->real)
                               ((real_inv:real->real)
                               ((real_of_num:num->real)
                               ((a:num) * (n:num) +
                                (b:num))))
                               ((real_pow:real->num->real) (k:real)
                               (n:num)))
                         (n:num)))
                         ((\(n:num).
                               (real_pow:real->num->real)
                               ((real_abs:real->real) (k:real))
                               (n:num))
                         (n:num))) /\
            (summable:(num->real)->bool)
            (\(n:num).
                 (real_pow:real->num->real)
                 ((real_abs:real->real) (k:real))
                 (n:num)) [37]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC)),5,4,3,11,13,15,22,21,33,36;
            ?(g:num->real).
                (?(N:num).
                     !(n:num).
                         (n:num) >= (N:num)
                         ==> (real_le:real->real->bool)
                             ((real_abs:real->real)
                             ((\(n:num).
                                   (real_mul:real->real->real)
                                   ((real_inv:real->real)
                                   ((real_of_num:num->real)
                                   ((a:num) * (n:num) +
                                    (b:num))))
                                   ((real_pow:real->num->real) (k:real)
                                   (n:num)))
                             (n:num)))
                             ((g:num->real) (n:num))) /\
                (summable:(num->real)->bool) (g:num->real) [38]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\n. abs(k) pow n"))),5,4,3,11,13,15,22,21,37;
            (summable:(num->real)->bool)
            (\(n:num).
                 (real_mul:real->real->real)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                 ((real_pow:real->num->real) (k:real) (n:num))) [39]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SER_COMPAR),5,4,3,11,13,15,22,21,38;
            (summable:(num->real)->bool)
            (\(n:num).
                 (real_mul:real->real->real)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                 ((real_pow:real->num->real) (k:real) (n:num))) /\
            (real_lt:real->real->bool)
            ((real_abs:real->real)
            ((real_pow:real->num->real) (x:real) (a:num)))
            ((real_abs:real->real) (k:real)) [40]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,11,13,15,22,21,39;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,11,13,15,22,21,40;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "abs(x pow a) < abs(k) /\\ abs(k) < &1")
  STRIP_ASSUME_TAC),5,4,3,11,13,15,19,20;
        (summable:(num->real)->bool)
        (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
             ((real_pow:real->num->real)
              ((real_div:real->real->real)
               ((real_add:real->real->real)
                ((real_abs:real->real)
                ((real_pow:real->num->real) (x:real) (a:num)))
               ((real_of_num:num->real)1))
              ((real_of_num:num->real)2))
             (n:num))) /\
        (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_pow:real->num->real) (x:real) (a:num)))
        ((real_abs:real->real)
        ((real_div:real->real->real)
         ((real_add:real->real->real)
          ((real_abs:real->real)
          ((real_pow:real->num->real) (x:real) (a:num)))
         ((real_of_num:num->real)1))
        ((real_of_num:num->real)2))) [41]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "k = (abs(x pow a) + &1) / &2")),5,4,3,11,13,14;
        ?(K:real).
            (summable:(num->real)->bool)
            (\(n:num).
                 (real_mul:real->real->real)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                 ((real_pow:real->num->real) (K:real) (n:num))) /\
            (real_lt:real->real->bool)
            ((real_abs:real->real)
            ((real_pow:real->num->real) (x:real) (a:num)))
            ((real_abs:real->real) (K:real)) [42]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(abs(x pow a) + &1) / &2")),5,4,3,11,13,41;
        ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_mul:real->real->real)
                   ((real_inv:real->real)
                   ((real_of_num:num->real)
                   ((a:num) * (n:num) +
                    (b:num))))
                   ((real_pow:real->num->real) (x:real) (n:num)))) diffl
         (suminf:(num->real)->real)
         (\(n:num).
              (real_mul:real->real->real)
              ((diffs:(num->real)->num->real)
               (\(n:num).
                    (real_inv:real->real)
                    ((real_of_num:num->real)
                    ((a:num) * (n:num) +
                     (b:num))))
              (n:num))
              ((real_pow:real->num->real)
               ((real_pow:real->num->real) (x:real) (a:num))
              (n:num))))
        ((real_pow:real->num->real) (x:real) (a:num)) [43]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TERMDIFF_STRONG),5,4,3,11,13,42;
        !(n:num).
            (n:num) >= 0
            ==> (real_le:real->real->bool)
                ((real_abs:real->real)
                ((\(n:num).
                      (real_mul:real->real->real)
                      ((real_div:real->real->real)
                       ((real_of_num:num->real)
                       ((SUC:num->num) (n:num)))
                      ((real_of_num:num->real)
                      ((a:num) * (SUC:num->num) (n:num) +
                       (b:num))))
                      ((real_pow:real->num->real)
                       ((real_pow:real->num->real) (x:real) (a:num))
                      (n:num)))
                (n:num)))
                ((\(n:num).
                      (real_pow:real->num->real)
                      ((real_abs:real->real)
                      ((real_pow:real->num->real) (x:real) (a:num)))
                      (n:num))
                (n:num)) [44]
        proof
          let n be num;
          (n:num) >= 0
          ==> (real_le:real->real->bool)
              ((real_abs:real->real)
              ((\(n:num).
                    (real_mul:real->real->real)
                    ((real_div:real->real->real)
                     ((real_of_num:num->real)((SUC:num->num) (n:num)))
                    ((real_of_num:num->real)
                    ((a:num) * (SUC:num->num) (n:num) +
                     (b:num))))
                    ((real_pow:real->num->real)
                     ((real_pow:real->num->real) (x:real) (a:num))
                    (n:num)))
              (n:num)))
              ((\(n:num).
                    (real_pow:real->num->real)
                    ((real_abs:real->real)
                    ((real_pow:real->num->real) (x:real) (a:num)))
                    (n:num))
              (n:num)) [45]
          proof
            assume (n:num) >= 0 [46];
            1 * (SUC:num->num) (n:num) <=
            (a:num) * (SUC:num->num) (n:num) [47]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [LE_MULT_RCANCEL; ARITH_RULE (parse_term "1 <= n <=> ~(n = 0)")]),5,4,3,11,13,46;
            (SUC:num->num) (n:num) <=
            (a:num) * (SUC:num->num) (n:num) + (b:num) [48]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "1 * n <= b ==> n <= b + c"))),5,4,3,11,13,46,47;
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_div:real->real->real)
             ((real_of_num:num->real)((SUC:num->num) (n:num)))
            ((real_of_num:num->real)((a:num) * (SUC:num->num) (n:num) +
                                     (b:num)))))
            ((real_of_num:num->real)1) [49] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_OF_NUM_LE;
  REAL_OF_NUM_LT;
  REAL_ABS_DIV;
  REAL_ABS_NUM;
  ARITH_RULE (parse_term "~(b = 0) ==> 0 < a + b /\\ 1 <= a + b");
  REAL_MUL_LID;
  REAL_LE_LDIV_EQ]),5,4,3,11,13,46,48;
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_div:real->real->real)
             ((real_of_num:num->real)((SUC:num->num) (n:num)))
            ((real_of_num:num->real)((a:num) * (SUC:num->num) (n:num) +
                                     (b:num)))))
            ((real_of_num:num->real)1) /\
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((real_abs:real->real)
            ((real_pow:real->num->real)
             ((real_pow:real->num->real) (x:real) (a:num))
            (n:num))) [50]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_POS]),5,4,3,11,13,46,49;
            (real_le:real->real->bool)
            ((real_mul:real->real->real)
             ((real_abs:real->real)
             ((real_div:real->real->real)
              ((real_of_num:num->real)((SUC:num->num) (n:num)))
             ((real_of_num:num->real)((a:num) * (SUC:num->num) (n:num) +
                                      (b:num)))))
            ((real_abs:real->real)
            ((real_pow:real->num->real)
             ((real_pow:real->num->real) (x:real) (a:num))
            (n:num))))
            ((real_mul:real->real->real) ((real_of_num:num->real)1)
            ((real_abs:real->real)
            ((real_pow:real->num->real)
             ((real_pow:real->num->real) (x:real) (a:num))
            (n:num)))) [51]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_RMUL),5,4,3,11,13,46,50;
            (real_le:real->real->bool)
            ((real_mul:real->real->real)
             ((real_abs:real->real)
             ((real_div:real->real->real)
              ((real_of_num:num->real)((SUC:num->num) (n:num)))
             ((real_of_num:num->real)((a:num) * (SUC:num->num) (n:num) +
                                      (b:num)))))
            ((real_abs:real->real)
            ((real_pow:real->num->real)
             ((real_pow:real->num->real) (x:real) (a:num))
            (n:num))))
            ((real_abs:real->real)
            ((real_pow:real->num->real)
             ((real_pow:real->num->real) (x:real) (a:num))
            (n:num))) [52]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID]),5,4,3,11,13,46,51;
            (real_le:real->real->bool)
            ((real_mul:real->real->real)
             ((real_abs:real->real)
             ((real_div:real->real->real)
              ((real_of_num:num->real)((SUC:num->num) (n:num)))
             ((real_of_num:num->real)((a:num) * (SUC:num->num) (n:num) +
                                      (b:num)))))
            ((real_abs:real->real)
            ((real_pow:real->num->real)
             ((real_pow:real->num->real) (x:real) (a:num))
            (n:num))))
            ((real_pow:real->num->real)
             ((real_abs:real->real)
             ((real_pow:real->num->real) (x:real) (a:num)))
            (n:num)) [53]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_ABS_POW]),5,4,3,11,13,46,52;
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_mul:real->real->real)
             ((real_div:real->real->real)
              ((real_of_num:num->real)((SUC:num->num) (n:num)))
             ((real_of_num:num->real)((a:num) * (SUC:num->num) (n:num) +
                                      (b:num))))
            ((real_pow:real->num->real)
             ((real_pow:real->num->real) (x:real) (a:num))
            (n:num))))
            ((real_pow:real->num->real)
             ((real_abs:real->real)
             ((real_pow:real->num->real) (x:real) (a:num)))
            (n:num)) [54]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ABS_MUL]),5,4,3,11,13,46,53;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),5,4,3,11,13,46,54;
        qed
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC)),5,4,3,11,13,45;
        ?(N:num).
            !(n:num).
                (n:num) >= (N:num)
                ==> (real_le:real->real->bool)
                    ((real_abs:real->real)
                    ((\(n:num).
                          (real_mul:real->real->real)
                          ((real_div:real->real->real)
                           ((real_of_num:num->real)
                           ((SUC:num->num)
                           (n:num)))
                          ((real_of_num:num->real)
                          ((a:num) * (SUC:num->num) (n:num) +
                           (b:num))))
                          ((real_pow:real->num->real)
                           ((real_pow:real->num->real) (x:real)
                           (a:num))
                          (n:num)))
                    (n:num)))
                    ((\(n:num).
                          (real_pow:real->num->real)
                          ((real_abs:real->real)
                          ((real_pow:real->num->real) (x:real) (a:num)))
                          (n:num))
                    (n:num)) [55]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "0"))),5,4,3,11,13,44;
        (\(n:num).
             (real_pow:real->num->real)
             ((real_abs:real->real)
             ((real_pow:real->num->real) (x:real) (a:num)))
             (n:num)) sums
        (real_inv:real->real)
        ((real_sub:real->real->real) ((real_of_num:num->real)1)
        ((real_abs:real->real)
        ((real_pow:real->num->real) (x:real) (a:num)))) [56]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [GP; REAL_ABS_ABS]),5,4,3,11,13;
        ?(s:real).
            (\(n:num).
                 (real_pow:real->num->real)
                 ((real_abs:real->real)
                 ((real_pow:real->num->real) (x:real) (a:num)))
                 (n:num)) sums
            (s:real) [57]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "inv(&1 - abs(x pow a))")),5,4,3,11,13,56;
        (summable:(num->real)->bool)
        (\(n:num).
             (real_pow:real->num->real)
             ((real_abs:real->real)
             ((real_pow:real->num->real) (x:real) (a:num)))
             (n:num)) [58]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [summable]),5,4,3,11,13,57;
        (?(N:num).
             !(n:num).
                 (n:num) >= (N:num)
                 ==> (real_le:real->real->bool)
                     ((real_abs:real->real)
                     ((\(n:num).
                           (real_mul:real->real->real)
                           ((real_div:real->real->real)
                            ((real_of_num:num->real)
                            ((SUC:num->num)
                            (n:num)))
                           ((real_of_num:num->real)
                           ((a:num) * (SUC:num->num) (n:num) +
                            (b:num))))
                           ((real_pow:real->num->real)
                            ((real_pow:real->num->real) (x:real)
                            (a:num))
                           (n:num)))
                     (n:num)))
                     ((\(n:num).
                           (real_pow:real->num->real)
                           ((real_abs:real->real)
                           ((real_pow:real->num->real) (x:real)
                           (a:num)))
                           (n:num))
                     (n:num))) /\
        (summable:(num->real)->bool)
        (\(n:num).
             (real_pow:real->num->real)
             ((real_abs:real->real)
             ((real_pow:real->num->real) (x:real) (a:num)))
             (n:num)) [59]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC)),5,4,3,11,13,55,58;
        ?(g:num->real).
            (?(N:num).
                 !(n:num).
                     (n:num) >= (N:num)
                     ==> (real_le:real->real->bool)
                         ((real_abs:real->real)
                         ((\(n:num).
                               (real_mul:real->real->real)
                               ((real_div:real->real->real)
                                ((real_of_num:num->real)
                                ((SUC:num->num)
                                (n:num)))
                               ((real_of_num:num->real)
                               ((a:num) * (SUC:num->num) (n:num) +
                                (b:num))))
                               ((real_pow:real->num->real)
                                ((real_pow:real->num->real) (x:real)
                                (a:num))
                               (n:num)))
                         (n:num)))
                         ((g:num->real) (n:num))) /\
            (summable:(num->real)->bool) (g:num->real) [60]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\n. abs(x pow a) pow n"))),5,4,3,11,13,59;
        (summable:(num->real)->bool)
        (\(n:num).
             (real_mul:real->real->real)
             ((real_div:real->real->real)
              ((real_of_num:num->real)((SUC:num->num) (n:num)))
             ((real_of_num:num->real)((a:num) * (SUC:num->num) (n:num) +
                                      (b:num))))
             ((real_pow:real->num->real)
              ((real_pow:real->num->real) (x:real) (a:num))
             (n:num))) [61]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SER_COMPAR),5,4,3,11,13,60;
        (summable:(num->real)->bool)
        (\(n:num).
             (real_mul:real->real->real)
             ((real_div:real->real->real)
              ((real_of_num:num->real)((SUC:num->num) (n:num)))
             ((real_of_num:num->real)((a:num) * (SUC:num->num) (n:num) +
                                      (b:num))))
             ((real_pow:real->num->real)
              ((real_pow:real->num->real) (x:real) (a:num))
             ((SUC:num->num) (n:num) - 1))) [62]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUC_SUB1]),5,4,3,11,13,61;
        (summable:(num->real)->bool)
        (\(n:num).
             (real_mul:real->real->real)
             ((real_div:real->real->real)
              ((real_of_num:num->real)((SUC:num->num) (n:num)))
             ((real_of_num:num->real)((a:num) * (SUC:num->num) (n:num) +
                                      (b:num))))
             ((real_pow:real->num->real)
              ((real_pow:real->num->real) (x:real) (a:num))
             ((SUC:num->num) (n:num) - 1)))
        ==> ((\(x:real).
                  (real_mul:real->real->real)
                  ((suminf:(num->real)->real)
                  (\(n:num).
                       (real_mul:real->real->real)
                       ((real_inv:real->real)
                       ((real_of_num:num->real)
                       ((a:num) * (n:num) +
                        (b:num))))
                       ((real_pow:real->num->real)
                        ((real_pow:real->num->real) (x:real) (a:num))
                       (n:num))))
                  ((real_pow:real->num->real) (x:real) (b:num))) diffl
             (real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_mul:real->real->real)
               ((suminf:(num->real)->real)
               (\(n:num).
                    (real_mul:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)((SUC:num->num) (n:num)))
                    ((real_inv:real->real)
                    ((real_of_num:num->real)
                    ((a:num) * (SUC:num->num) (n:num) +
                     (b:num)))))
                    ((real_pow:real->num->real)
                     ((real_pow:real->num->real) (x:real) (a:num))
                    (n:num))))
              ((real_mul:real->real->real)
               ((real_of_num:num->real)(a:num))
              ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
             ((real_pow:real->num->real) (x:real) (b:num)))
             ((real_mul:real->real->real)
              ((real_mul:real->real->real)
               ((real_of_num:num->real)(b:num))
              ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
             ((suminf:(num->real)->real)
             (\(n:num).
                  (real_mul:real->real->real)
                  ((real_inv:real->real)
                  ((real_of_num:num->real)
                  ((a:num) * (n:num) + (b:num))))
                  ((real_pow:real->num->real)
                   ((real_pow:real->num->real) (x:real) (a:num))
                  (n:num))))))
            (x:real)
        ==> ((\(x:real).
                  (suminf:(num->real)->real)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (x:real)
                       ((a:num) * (n:num) + (b:num)))
                       ((real_of_num:num->real)
                       ((a:num) * (n:num) +
                        (b:num))))) diffl
             (real_div:real->real->real)
             ((real_pow:real->num->real) (x:real) ((b:num) - 1))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             ((real_pow:real->num->real) (x:real) (a:num))))
            (x:real) [63]
        proof
          assume (summable:(num->real)->bool)
                 (\(n:num).
                      (real_mul:real->real->real)
                      ((real_div:real->real->real)
                       ((real_of_num:num->real)((SUC:num->num) (n:num)))
                      ((real_of_num:num->real)((a:num) *
                                               (SUC:num->num) (n:num) +
                                               (b:num))))
                      ((real_pow:real->num->real)
                       ((real_pow:real->num->real) (x:real) (a:num))
                      ((SUC:num->num) (n:num) - 1))) [64];
          !(n:num).
              (n:num) >= 0
              ==> (real_le:real->real->bool)
                  ((real_abs:real->real)
                  ((\(n:num).
                        (real_mul:real->real->real)
                        ((real_inv:real->real)
                        ((real_of_num:num->real)
                        ((a:num) * (n:num) +
                         (b:num))))
                        ((real_pow:real->num->real)
                         ((real_pow:real->num->real) (x:real) (a:num))
                        (n:num)))
                  (n:num)))
                  ((\(n:num).
                        (real_pow:real->num->real)
                        ((real_abs:real->real)
                        ((real_pow:real->num->real) (x:real) (a:num)))
                        (n:num))
                  (n:num)) [65]
          proof
            let n be num;
            (n:num) >= 0
            ==> (real_le:real->real->bool)
                ((real_abs:real->real)
                ((\(n:num).
                      (real_mul:real->real->real)
                      ((real_inv:real->real)
                      ((real_of_num:num->real)
                      ((a:num) * (n:num) +
                       (b:num))))
                      ((real_pow:real->num->real)
                       ((real_pow:real->num->real) (x:real) (a:num))
                      (n:num)))
                (n:num)))
                ((\(n:num).
                      (real_pow:real->num->real)
                      ((real_abs:real->real)
                      ((real_pow:real->num->real) (x:real) (a:num)))
                      (n:num))
                (n:num)) [66]
            proof
              assume (n:num) >= 0 [67];
              (real_le:real->real->bool)
              ((real_inv:real->real)
              ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
              ((real_of_num:num->real)1) [68] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [REAL_INV_LE_1;
  REAL_OF_NUM_LE;
  ARITH_RULE (parse_term "~(b = 0) ==> 1 <= a + b")]),5,4,3,11,13,64,67;
              (real_le:real->real->bool)
              ((real_abs:real->real)
              ((real_inv:real->real)
              ((real_of_num:num->real)((a:num) * (n:num) + (b:num)))))
              ((real_of_num:num->real)1) [69]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_INV; REAL_ABS_NUM]),5,4,3,11,13,64,67,68;
              (real_le:real->real->bool)
              ((real_abs:real->real)
              ((real_inv:real->real)
              ((real_of_num:num->real)((a:num) * (n:num) + (b:num)))))
              ((real_of_num:num->real)1) /\
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_abs:real->real)
              ((real_pow:real->num->real)
               ((real_pow:real->num->real) (x:real) (a:num))
              (n:num))) [70]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_POS]),5,4,3,11,13,64,67,69;
              (real_le:real->real->bool)
              ((real_mul:real->real->real)
               ((real_abs:real->real)
               ((real_inv:real->real)
               ((real_of_num:num->real)((a:num) * (n:num) + (b:num)))))
              ((real_abs:real->real)
              ((real_pow:real->num->real)
               ((real_pow:real->num->real) (x:real) (a:num))
              (n:num))))
              ((real_mul:real->real->real) ((real_of_num:num->real)1)
              ((real_abs:real->real)
              ((real_pow:real->num->real)
               ((real_pow:real->num->real) (x:real) (a:num))
              (n:num)))) [71]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_RMUL),5,4,3,11,13,64,67,70;
              (real_le:real->real->bool)
              ((real_mul:real->real->real)
               ((real_abs:real->real)
               ((real_inv:real->real)
               ((real_of_num:num->real)((a:num) * (n:num) + (b:num)))))
              ((real_abs:real->real)
              ((real_pow:real->num->real)
               ((real_pow:real->num->real) (x:real) (a:num))
              (n:num))))
              ((real_abs:real->real)
              ((real_pow:real->num->real)
               ((real_pow:real->num->real) (x:real) (a:num))
              (n:num))) [72]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID]),5,4,3,11,13,64,67,71;
            qed
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_MUL; GSYM REAL_ABS_POW; REAL_ABS_NUM])),5,4,3,11,13,64,67,72;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC)),5,4,3,11,13,64,66;
          ?(N:num).
              !(n:num).
                  (n:num) >= (N:num)
                  ==> (real_le:real->real->bool)
                      ((real_abs:real->real)
                      ((\(n:num).
                            (real_mul:real->real->real)
                            ((real_inv:real->real)
                            ((real_of_num:num->real)
                            ((a:num) * (n:num) +
                             (b:num))))
                            ((real_pow:real->num->real)
                             ((real_pow:real->num->real) (x:real)
                             (a:num))
                            (n:num)))
                      (n:num)))
                      ((\(n:num).
                            (real_pow:real->num->real)
                            ((real_abs:real->real)
                            ((real_pow:real->num->real) (x:real)
                            (a:num)))
                            (n:num))
                      (n:num)) [73]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "0"))),5,4,3,11,13,64,65;
          (?(N:num).
               !(n:num).
                   (n:num) >= (N:num)
                   ==> (real_le:real->real->bool)
                       ((real_abs:real->real)
                       ((\(n:num).
                             (real_mul:real->real->real)
                             ((real_inv:real->real)
                             ((real_of_num:num->real)
                             ((a:num) * (n:num) +
                              (b:num))))
                             ((real_pow:real->num->real)
                              ((real_pow:real->num->real) (x:real)
                              (a:num))
                             (n:num)))
                       (n:num)))
                       ((\(n:num).
                             (real_pow:real->num->real)
                             ((real_abs:real->real)
                             ((real_pow:real->num->real) (x:real)
                             (a:num)))
                             (n:num))
                       (n:num))) /\
          (summable:(num->real)->bool)
          (\(n:num).
               (real_pow:real->num->real)
               ((real_abs:real->real)
               ((real_pow:real->num->real) (x:real) (a:num)))
               (n:num)) [74]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC)),5,4,3,11,13,64,73,58;
          ?(g:num->real).
              (?(N:num).
                   !(n:num).
                       (n:num) >= (N:num)
                       ==> (real_le:real->real->bool)
                           ((real_abs:real->real)
                           ((\(n:num).
                                 (real_mul:real->real->real)
                                 ((real_inv:real->real)
                                 ((real_of_num:num->real)
                                 ((a:num) * (n:num) +
                                  (b:num))))
                                 ((real_pow:real->num->real)
                                  ((real_pow:real->num->real) (x:real)
                                  (a:num))
                                 (n:num)))
                           (n:num)))
                           ((g:num->real) (n:num))) /\
              (summable:(num->real)->bool) (g:num->real) [75]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\n. abs(x pow a) pow n"))),5,4,3,11,13,64,74;
          (summable:(num->real)->bool)
          (\(n:num).
               (real_mul:real->real->real)
               ((real_inv:real->real)
               ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
               ((real_pow:real->num->real)
                ((real_pow:real->num->real) (x:real) (a:num))
               (n:num))) [76]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SER_COMPAR),5,4,3,11,13,64,75;
          (summable:(num->real)->bool)
          (\(n:num).
               (real_mul:real->real->real)
               ((real_inv:real->real)
               ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
               ((real_pow:real->num->real)
                ((real_pow:real->num->real) (x:real) (a:num))
               (n:num)))
          ==> (summable:(num->real)->bool)
              (\(n:num).
                   (real_mul:real->real->real)
                   ((real_inv:real->real)
                   ((real_of_num:num->real)
                   ((a:num) * (n:num) +
                    (b:num))))
                   ((real_pow:real->num->real)
                    ((real_pow:real->num->real) (x:real) (a:num))
                   (n:num)))
          ==> (\(n:num).
                   (real_mul:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)(a:num))
                   ((real_mul:real->real->real)
                    ((real_pow:real->num->real) (x:real) ((a:num) - 1))
                   ((real_pow:real->num->real) (x:real) (b:num))))
                   ((\(n:num).
                         (real_mul:real->real->real)
                         ((real_div:real->real->real)
                          ((real_of_num:num->real)(n:num))
                         ((real_of_num:num->real)
                         ((a:num) * (n:num) +
                          (b:num))))
                         ((real_pow:real->num->real)
                          ((real_pow:real->num->real) (x:real) (a:num))
                         ((n:num) - 1)))
                   (n:num))) sums
              (real_mul:real->real->real)
              ((real_mul:real->real->real)
               ((real_of_num:num->real)(a:num))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) ((a:num) - 1))
              ((real_pow:real->num->real) (x:real) (b:num))))
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_mul:real->real->real)
                   ((real_div:real->real->real)
                    ((real_of_num:num->real)((n:num) + 1))
                   ((real_of_num:num->real)
                   ((a:num) * ((n:num) + 1) +
                    (b:num))))
                   ((real_pow:real->num->real)
                    ((real_pow:real->num->real) (x:real) (a:num))
                   (n:num))))
          ==> ((\(x:real).
                    (real_mul:real->real->real)
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_mul:real->real->real)
                         ((real_inv:real->real)
                         ((real_of_num:num->real)
                         ((a:num) * (n:num) +
                          (b:num))))
                         ((real_pow:real->num->real)
                          ((real_pow:real->num->real) (x:real) (a:num))
                         (n:num))))
                    ((real_pow:real->num->real) (x:real) (b:num))) diffl
               (real_add:real->real->real)
               ((real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_mul:real->real->real)
                      ((real_div:real->real->real)
                       ((real_of_num:num->real)((n:num) + 1))
                      ((real_of_num:num->real)
                      ((a:num) * ((n:num) + 1) +
                       (b:num))))
                      ((real_pow:real->num->real)
                       ((real_pow:real->num->real) (x:real) (a:num))
                      (n:num))))
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(a:num))
                ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
               ((real_pow:real->num->real) (x:real) (b:num)))
               ((real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(b:num))
                ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
               ((suminf:(num->real)->real)
               (\(n:num).
                    (real_mul:real->real->real)
                    ((real_inv:real->real)
                    ((real_of_num:num->real)
                    ((a:num) * (n:num) +
                     (b:num))))
                    ((real_pow:real->num->real)
                     ((real_pow:real->num->real) (x:real) (a:num))
                    (n:num))))))
              (x:real)
          ==> ((\(x:real).
                    (suminf:(num->real)->real)
                    (\(n:num).
                         (real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         ((a:num) * (n:num) + (b:num)))
                         ((real_of_num:num->real)
                         ((a:num) * (n:num) +
                          (b:num))))) diffl
               (real_div:real->real->real)
               ((real_pow:real->num->real) (x:real) ((b:num) - 1))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) (x:real) (a:num))))
              (x:real) [77]
          proof
            assume (summable:(num->real)->bool)
                   (\(n:num).
                        (real_mul:real->real->real)
                        ((real_inv:real->real)
                        ((real_of_num:num->real)((a:num) * (n:num) +
                                                 (b:num))))
                        ((real_pow:real->num->real)
                         ((real_pow:real->num->real) (x:real) (a:num))
                        (n:num))) [78];
            !(n:num).
                (real_add:real->real->real)
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(a:num))
                 ((real_mul:real->real->real)
                  ((real_pow:real->num->real) (x:real) ((a:num) - 1))
                 ((real_pow:real->num->real) (x:real) (b:num))))
                ((real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                ((real_pow:real->num->real)
                 ((real_pow:real->num->real) (x:real) (a:num))
                ((n:num) - 1))))
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(b:num))
                 ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
                ((real_mul:real->real->real)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                ((real_pow:real->num->real)
                 ((real_pow:real->num->real) (x:real) (a:num))
                (n:num)))) =
                (real_pow:real->num->real) (x:real)
                ((a:num) * (n:num) + (b:num) - 1) [79]
            proof
              let n be num;
              (n:num) = 0
              ==> (real_add:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)(a:num))
                   ((real_mul:real->real->real)
                    ((real_pow:real->num->real) (x:real) ((a:num) - 1))
                   ((real_pow:real->num->real) (x:real) (b:num))))
                  ((real_mul:real->real->real)
                   ((real_div:real->real->real)
                    ((real_of_num:num->real)(n:num))
                   ((real_of_num:num->real)((a:num) * (n:num) +
                                            (b:num))))
                  ((real_pow:real->num->real)
                   ((real_pow:real->num->real) (x:real) (a:num))
                  ((n:num) - 1))))
                  ((real_mul:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)(b:num))
                   ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
                  ((real_mul:real->real->real)
                   ((real_inv:real->real)
                   ((real_of_num:num->real)((a:num) * (n:num) +
                                            (b:num))))
                  ((real_pow:real->num->real)
                   ((real_pow:real->num->real) (x:real) (a:num))
                  (n:num)))) =
                  (real_pow:real->num->real) (x:real)
                  ((a:num) * (n:num) + (b:num) - 1) [80]
              proof
                assume (n:num) = 0 [81];
                (real_mul:real->real->real)
                ((real_of_num:num->real)(b:num))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) ((b:num) - 1))
                ((real_inv:real->real)
                ((real_of_num:num->real)(b:num)))) =
                (real_pow:real->num->real) (x:real) ((b:num) - 1) [82]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [GSYM real_div; REAL_DIV_LMUL; REAL_OF_NUM_EQ]),5,4,3,11,13,64,78,81;
                (real_add:real->real->real) ((real_of_num:num->real)0)
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(b:num))
                 ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
                ((real_mul:real->real->real)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)(b:num)))
                ((real_of_num:num->real)1))) =
                (real_pow:real->num->real) (x:real) ((b:num) - 1) [83]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ADD_LID; GSYM REAL_MUL_ASSOC; REAL_MUL_RID]),5,4,3,11,13,64,78,81,82;
                (real_add:real->real->real)
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(a:num))
                 ((real_mul:real->real->real)
                  ((real_pow:real->num->real) (x:real) ((a:num) - 1))
                 ((real_pow:real->num->real) (x:real) (b:num))))
                ((real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)0)
                 ((real_of_num:num->real)(b:num)))
                ((real_of_num:num->real)1)))
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(b:num))
                 ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
                ((real_mul:real->real->real)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)(b:num)))
                ((real_of_num:num->real)1))) =
                (real_pow:real->num->real) (x:real) ((b:num) - 1) [84]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; REAL_MUL_LZERO; REAL_MUL_RZERO]),5,4,3,11,13,64,78,81,83;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SUB_0; real_pow; MULT_CLAUSES; ADD_CLAUSES]),5,4,3,11,13,64,78,81,84;
              ~((n:num) = 0)
              ==> (real_add:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)(a:num))
                   ((real_mul:real->real->real)
                    ((real_pow:real->num->real) (x:real) ((a:num) - 1))
                   ((real_pow:real->num->real) (x:real) (b:num))))
                  ((real_mul:real->real->real)
                   ((real_div:real->real->real)
                    ((real_of_num:num->real)(n:num))
                   ((real_of_num:num->real)((a:num) * (n:num) +
                                            (b:num))))
                  ((real_pow:real->num->real)
                   ((real_pow:real->num->real) (x:real) (a:num))
                  ((n:num) - 1))))
                  ((real_mul:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)(b:num))
                   ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
                  ((real_mul:real->real->real)
                   ((real_inv:real->real)
                   ((real_of_num:num->real)((a:num) * (n:num) +
                                            (b:num))))
                  ((real_pow:real->num->real)
                   ((real_pow:real->num->real) (x:real) (a:num))
                  (n:num)))) =
                  (real_pow:real->num->real) (x:real)
                  ((a:num) * (n:num) + (b:num) - 1) [85]
              proof
                assume ~((n:num) = 0) [86];
                ~((n:num) = 0)
                ==> (n:num) = (SUC:num->num) ((n:num) - 1) [87]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),5,4,3,11,13,64,78;
                (n:num) = (SUC:num->num) ((n:num) - 1) [88]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(n = 0)")),5,4,3,11,13,64,78,86,87;
                (real_pow:real->num->real)
                ((real_pow:real->num->real) (x:real) (a:num))
                (n:num) =
                (real_pow:real->num->real)
                ((real_pow:real->num->real) (x:real) (a:num))
                ((SUC:num->num) ((n:num) - 1)) [89]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,3,11,13,64,78,86,88;
                (real_pow:real->num->real)
                ((real_pow:real->num->real) (x:real) (a:num))
                (n:num) =
                (real_mul:real->real->real)
                ((real_pow:real->num->real) (x:real) (a:num))
                ((real_pow:real->num->real)
                 ((real_pow:real->num->real) (x:real) (a:num))
                ((n:num) - 1)) [90]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM (CONJUNCT2 real_pow)]),5,4,3,11,13,64,78,86,89;
                ~((a:num) = 0)
                ==> (a:num) = (SUC:num->num) ((a:num) - 1) [91]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),4,3,11,13,64,78,86;
                (a:num) = (SUC:num->num) ((a:num) - 1) [92]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(a = 0)")),5,4,3,11,13,64,78,86,91;
                (real_pow:real->num->real) (x:real) (a:num) =
                (real_pow:real->num->real) (x:real)
                ((SUC:num->num) ((a:num) - 1)) [93]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,3,11,13,64,78,86,92;
                (real_pow:real->num->real) (x:real) (a:num) =
                (real_mul:real->real->real) (x:real)
                ((real_pow:real->num->real) (x:real) ((a:num) - 1)) [94]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM (CONJUNCT2 real_pow)]),5,4,3,11,13,64,78,86,93;
                ~((b:num) = 0)
                ==> (b:num) = (SUC:num->num) ((b:num) - 1) [95]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),5,3,11,13,64,78,86;
                (b:num) = (SUC:num->num) ((b:num) - 1) [96]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(b = 0)")),5,4,3,11,13,64,78,86,95;
                (real_pow:real->num->real) (x:real) (b:num) =
                (real_pow:real->num->real) (x:real)
                ((SUC:num->num) ((b:num) - 1)) [97]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,3,11,13,64,78,86,96;
                (real_pow:real->num->real) (x:real) (b:num) =
                (real_mul:real->real->real) (x:real)
                ((real_pow:real->num->real) (x:real) ((b:num) - 1)) [98]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM (CONJUNCT2 real_pow)]),5,4,3,11,13,64,78,86,97;
                (real_mul:real->real->real) (x:real)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) ((a:num) - 1))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real)
                 ((a:num) * ((n:num) - 1)))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) ((b:num) - 1))
                ((real_div:real->real->real)
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num)))
                ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))))) =
                (real_mul:real->real->real) (x:real)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) ((a:num) - 1))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real)
                 ((a:num) * ((n:num) - 1)))
                ((real_pow:real->num->real) (x:real) ((b:num) - 1)))) [99]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [REAL_DIV_REFL;
  REAL_MUL_RID;
  REAL_OF_NUM_EQ;
  ARITH_RULE (parse_term "~(b = 0) ==> ~(a + b = 0)")]),5,4,3,11,13,64,78,86;
                (real_mul:real->real->real) (x:real)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) ((a:num) - 1))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real)
                 ((a:num) * ((n:num) - 1)))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) ((b:num) - 1))
                ((real_mul:real->real->real)
                 ((real_add:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)(a:num))
                  ((real_of_num:num->real)(n:num)))
                 ((real_of_num:num->real)(b:num)))
                ((real_inv:real->real)
                ((real_of_num:num->real)((a:num) * (n:num) + (b:num)))))))) =
                (real_mul:real->real->real) (x:real)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) ((a:num) - 1))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real)
                 ((a:num) * ((n:num) - 1)))
                ((real_pow:real->num->real) (x:real) ((b:num) - 1)))) [100]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM real_div; REAL_OF_NUM_MUL; REAL_OF_NUM_ADD]),5,4,3,11,13,64,78,86,99;
                (real_add:real->real->real)
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(a:num))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) ((a:num) - 1))
                ((real_mul:real->real->real) (x:real)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) ((b:num) - 1))
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(n:num))
                ((real_mul:real->real->real)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                ((real_pow:real->num->real) (x:real)
                ((a:num) * ((n:num) - 1)))))))))
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(b:num))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) ((b:num) - 1))
                ((real_mul:real->real->real)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                ((real_mul:real->real->real) (x:real)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) ((a:num) - 1))
                ((real_pow:real->num->real) (x:real)
                ((a:num) * ((n:num) - 1)))))))) =
                (real_mul:real->real->real) (x:real)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) ((a:num) - 1))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real)
                 ((a:num) * ((n:num) - 1)))
                ((real_pow:real->num->real) (x:real) ((b:num) - 1)))) [101]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "a * xa1 * x * xb1 * n * i * xan1 + b * xb1 * i * x * xa1 * xan1 =\n      x * xa1 * xan1 * xb1 * (a * n + b) * i")]),5,4,3,11,13,64,78,86,100;
                (real_add:real->real->real)
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(a:num))
                 ((real_mul:real->real->real)
                  ((real_pow:real->num->real) (x:real) ((a:num) - 1))
                 ((real_mul:real->real->real) (x:real)
                 ((real_pow:real->num->real) (x:real) ((b:num) - 1)))))
                ((real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                ((real_pow:real->num->real) (x:real)
                ((a:num) * ((n:num) - 1)))))
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(b:num))
                 ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
                ((real_mul:real->real->real)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real) (x:real)
                 ((real_pow:real->num->real) (x:real) ((a:num) - 1)))
                ((real_pow:real->num->real) (x:real)
                ((a:num) * ((n:num) - 1)))))) =
                (real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real) (x:real)
                 ((real_pow:real->num->real) (x:real) ((a:num) - 1)))
                ((real_pow:real->num->real) (x:real)
                ((a:num) * ((n:num) - 1))))
                ((real_pow:real->num->real) (x:real) ((b:num) - 1)) [102]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; GSYM REAL_MUL_ASSOC]),5,4,3,11,13,64,78,86,101;
                (real_add:real->real->real)
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(a:num))
                 ((real_mul:real->real->real)
                  ((real_pow:real->num->real) (x:real) ((a:num) - 1))
                 ((real_pow:real->num->real) (x:real) (b:num))))
                ((real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                ((real_pow:real->num->real) (x:real)
                ((a:num) * ((n:num) - 1)))))
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(b:num))
                 ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
                ((real_mul:real->real->real)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real) (x:real)
                 ((real_pow:real->num->real) (x:real) ((a:num) - 1)))
                ((real_pow:real->num->real) (x:real)
                ((a:num) * ((n:num) - 1)))))) =
                (real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real) (x:real)
                 ((real_pow:real->num->real) (x:real) ((a:num) - 1)))
                ((real_pow:real->num->real) (x:real)
                ((a:num) * ((n:num) - 1))))
                ((real_pow:real->num->real) (x:real) ((b:num) - 1)) [103]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "x pow b = x * x pow (b - 1)") SUBST1_TAC),5,4,3,11,13,64,78,86,98,102;
                (real_add:real->real->real)
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(a:num))
                 ((real_mul:real->real->real)
                  ((real_pow:real->num->real) (x:real) ((a:num) - 1))
                 ((real_pow:real->num->real) (x:real) (b:num))))
                ((real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                ((real_pow:real->num->real) (x:real)
                ((a:num) * ((n:num) - 1)))))
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(b:num))
                 ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
                ((real_mul:real->real->real)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) (a:num))
                ((real_pow:real->num->real) (x:real)
                ((a:num) * ((n:num) - 1)))))) =
                (real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) (a:num))
                ((real_pow:real->num->real) (x:real)
                ((a:num) * ((n:num) - 1))))
                ((real_pow:real->num->real) (x:real) ((b:num) - 1)) [104]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "x pow a = x * x pow (a - 1)") SUBST1_TAC),5,4,3,11,13,64,78,86,94,103;
                (real_add:real->real->real)
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(a:num))
                 ((real_mul:real->real->real)
                  ((real_pow:real->num->real) (x:real) ((a:num) - 1))
                 ((real_pow:real->num->real) (x:real) (b:num))))
                ((real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                ((real_pow:real->num->real)
                 ((real_pow:real->num->real) (x:real) (a:num))
                ((n:num) - 1))))
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(b:num))
                 ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
                ((real_mul:real->real->real)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) (a:num))
                ((real_pow:real->num->real)
                 ((real_pow:real->num->real) (x:real) (a:num))
                ((n:num) - 1))))) =
                (real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) (a:num))
                ((real_pow:real->num->real)
                 ((real_pow:real->num->real) (x:real) (a:num))
                ((n:num) - 1)))
                ((real_pow:real->num->real) (x:real) ((b:num) - 1)) [105]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POW_POW]),5,4,3,11,13,64,78,86,104;
                (real_add:real->real->real)
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(a:num))
                 ((real_mul:real->real->real)
                  ((real_pow:real->num->real) (x:real) ((a:num) - 1))
                 ((real_pow:real->num->real) (x:real) (b:num))))
                ((real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                ((real_pow:real->num->real)
                 ((real_pow:real->num->real) (x:real) (a:num))
                ((n:num) - 1))))
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(b:num))
                 ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
                ((real_mul:real->real->real)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                ((real_pow:real->num->real)
                 ((real_pow:real->num->real) (x:real) (a:num))
                (n:num)))) =
                (real_mul:real->real->real)
                ((real_pow:real->num->real)
                 ((real_pow:real->num->real) (x:real) (a:num))
                (n:num))
                ((real_pow:real->num->real) (x:real) ((b:num) - 1)) [106] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(x pow a) pow n = x pow a * (x pow a) pow (n - 1)")
  SUBST1_TAC),5,4,3,11,13,64,78,86,90,105;
                (real_add:real->real->real)
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(a:num))
                 ((real_mul:real->real->real)
                  ((real_pow:real->num->real) (x:real) ((a:num) - 1))
                 ((real_pow:real->num->real) (x:real) (b:num))))
                ((real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                ((real_pow:real->num->real)
                 ((real_pow:real->num->real) (x:real) (a:num))
                ((n:num) - 1))))
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(b:num))
                 ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
                ((real_mul:real->real->real)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                ((real_pow:real->num->real)
                 ((real_pow:real->num->real) (x:real) (a:num))
                (n:num)))) =
                (real_pow:real->num->real) (x:real)
                ((a:num) * (n:num) + (b:num) - 1) [107]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POW_ADD; GSYM REAL_POW_POW]),5,4,3,11,13,64,78,86,106;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,11,13,64,78,86,107;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n = 0")),5,4,3,11,13,64,78,80,85;
            (\(n:num).
                 (real_pow:real->num->real) (x:real)
                 ((a:num) * (n:num))) sums
            (real_inv:real->real)
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
            ((real_pow:real->num->real) (x:real) (a:num))) [108]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [GSYM REAL_POW_POW; GP]),5,4,3,11,13,64,78;
            (\(n:num).
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) ((b:num) - 1))
                 ((real_pow:real->num->real) (x:real)
                 ((a:num) * (n:num)))) sums
            (real_mul:real->real->real)
            ((real_pow:real->num->real) (x:real) ((b:num) - 1))
            ((real_inv:real->real)
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
            ((real_pow:real->num->real) (x:real) (a:num)))) [109]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SER_CMUL),5,4,3,11,13,64,78,108;
            (\(n:num).
                 (real_pow:real->num->real) (x:real)
                 ((b:num) - 1 + (a:num) * (n:num))) sums
            (real_div:real->real->real)
            ((real_pow:real->num->real) (x:real) ((b:num) - 1))
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
            ((real_pow:real->num->real) (x:real) (a:num))) [110]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POW_ADD; real_div]),5,4,3,11,13,64,78,109;
            (\(n:num).
                 (real_pow:real->num->real) (x:real)
                 ((a:num) * (n:num) + (b:num) - 1)) sums
            (real_div:real->real->real)
            ((real_pow:real->num->real) (x:real) ((b:num) - 1))
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
            ((real_pow:real->num->real) (x:real) (a:num))) [111]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),5,4,3,11,13,64,78,110;
            (real_div:real->real->real)
            ((real_pow:real->num->real) (x:real) ((b:num) - 1))
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
            ((real_pow:real->num->real) (x:real) (a:num))) =
            (suminf:(num->real)->real)
            (\(n:num).
                 (real_pow:real->num->real) (x:real)
                 ((a:num) * (n:num) + (b:num) - 1)) [112]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_UNIQ),5,4,3,11,13,64,78,111;
            !(e:real).
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (e:real)
                ==> (?(d:real).
                         (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         (d:real) /\
                         (!(x':real).
                              (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((real_abs:real->real)
                              ((real_sub:real->real->real) (x':real)
                              ((real_of_num:num->real)0))) /\
                              (real_lt:real->real->bool)
                              ((real_abs:real->real)
                              ((real_sub:real->real->real) (x':real)
                              ((real_of_num:num->real)0)))
                              (d:real)
                              ==> (real_lt:real->real->bool)
                                  ((real_abs:real->real)
                                  ((real_sub:real->real->real)
                                   ((real_sub:real->real->real)
                                    ((real_div:real->real->real)
                                     ((real_sub:real->real->real)
                                      ((suminf:(num->real)->real)
                                      (\(n:num).
                                           (real_div:real->real->real)
                                           ((real_pow:real->num->real)
                                            (
                                            (real_add:real->real->real)
                                            (x:real)
                                            (x':real))
                                           ((a:num) * (n:num) +
                                            (b:num)))
                                           ((real_of_num:num->real)
                                           ((a:num) * (n:num) +
                                            (b:num)))))
                                     ((suminf:(num->real)->real)
                                     (\(n:num).
                                          (real_div:real->real->real)
                                          ((real_pow:real->num->real)
                                           (x:real)
                                          ((a:num) * (n:num) + (b:num)))
                                          ((real_of_num:num->real)
                                          ((a:num) * (n:num) +
                                           (b:num))))))
                                    (x':real))
                                   ((real_div:real->real->real)
                                    ((real_sub:real->real->real)
                                     ((real_mul:real->real->real)
                                      ((real_pow:real->num->real)
                                       ((real_add:real->real->real)
                                        (x:real)
                                       (x':real))
                                      (b:num))
                                     ((suminf:(num->real)->real)
                                     (\(n:num).
                                          (real_mul:real->real->real)
                                          ((real_inv:real->real)
                                          ((real_of_num:num->real)
                                          ((a:num) * (n:num) +
                                           (b:num))))
                                          ((real_pow:real->num->real)
                                           ((real_pow:real->num->real)
                                            (
                                            (real_add:real->real->real)
                                            (x:real)
                                            (x':real))
                                           (a:num))
                                          (n:num)))))
                                    ((real_mul:real->real->real)
                                     ((real_pow:real->num->real)
                                      (x:real)
                                     (b:num))
                                    ((suminf:(num->real)->real)
                                    (\(n:num).
                                         (real_mul:real->real->real)
                                         ((real_inv:real->real)
                                         ((real_of_num:num->real)
                                         ((a:num) * (n:num) +
                                          (b:num))))
                                         ((real_pow:real->num->real)
                                          ((real_pow:real->num->real)
                                           (x:real)
                                          (a:num))
                                         (n:num))))))
                                   (x':real)))
                                  ((real_of_num:num->real)0)))
                                  (e:real))) [113]
            proof
              let e be real;
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (e:real)
              ==> (?(d:real).
                       (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       (d:real) /\
                       (!(x':real).
                            (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real) (x':real)
                            ((real_of_num:num->real)0))) /\
                            (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real) (x':real)
                            ((real_of_num:num->real)0)))
                            (d:real)
                            ==> (real_lt:real->real->bool)
                                ((real_abs:real->real)
                                ((real_sub:real->real->real)
                                 ((real_sub:real->real->real)
                                  ((real_div:real->real->real)
                                   ((real_sub:real->real->real)
                                    ((suminf:(num->real)->real)
                                    (\(n:num).
                                         (real_div:real->real->real)
                                         ((real_pow:real->num->real)
                                          ((real_add:real->real->real)
                                           (x:real)
                                          (x':real))
                                         ((a:num) * (n:num) + (b:num)))
                                         ((real_of_num:num->real)
                                         ((a:num) * (n:num) +
                                          (b:num)))))
                                   ((suminf:(num->real)->real)
                                   (\(n:num).
                                        (real_div:real->real->real)
                                        ((real_pow:real->num->real)
                                         (x:real)
                                        ((a:num) * (n:num) + (b:num)))
                                        ((real_of_num:num->real)
                                        ((a:num) * (n:num) +
                                         (b:num))))))
                                  (x':real))
                                 ((real_div:real->real->real)
                                  ((real_sub:real->real->real)
                                   ((real_mul:real->real->real)
                                    ((real_pow:real->num->real)
                                     ((real_add:real->real->real)
                                      (x:real)
                                     (x':real))
                                    (b:num))
                                   ((suminf:(num->real)->real)
                                   (\(n:num).
                                        (real_mul:real->real->real)
                                        ((real_inv:real->real)
                                        ((real_of_num:num->real)
                                        ((a:num) * (n:num) +
                                         (b:num))))
                                        ((real_pow:real->num->real)
                                         ((real_pow:real->num->real)
                                          ((real_add:real->real->real)
                                           (x:real)
                                          (x':real))
                                         (a:num))
                                        (n:num)))))
                                  ((real_mul:real->real->real)
                                   ((real_pow:real->num->real) (x:real)
                                   (b:num))
                                  ((suminf:(num->real)->real)
                                  (\(n:num).
                                       (real_mul:real->real->real)
                                       ((real_inv:real->real)
                                       ((real_of_num:num->real)
                                       ((a:num) * (n:num) +
                                        (b:num))))
                                       ((real_pow:real->num->real)
                                        ((real_pow:real->num->real)
                                         (x:real)
                                        (a:num))
                                       (n:num))))))
                                 (x':real)))
                                ((real_of_num:num->real)0)))
                                (e:real))) [114]
              proof
                assume (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       (e:real) [115];
                !(h:real).
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_abs:real->real) (h:real)) /\
                    (real_lt:real->real->bool)
                    ((real_abs:real->real) (h:real))
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    ((real_abs:real->real) (x:real)))
                    ==> (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real)
                         ((real_div:real->real->real)
                          ((real_sub:real->real->real)
                           ((suminf:(num->real)->real)
                           (\(n:num).
                                (real_div:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_add:real->real->real) (x:real)
                                 (h:real))
                                ((a:num) * (n:num) + (b:num)))
                                ((real_of_num:num->real)
                                ((a:num) * (n:num) +
                                 (b:num)))))
                          ((suminf:(num->real)->real)
                          (\(n:num).
                               (real_div:real->real->real)
                               ((real_pow:real->num->real) (x:real)
                               ((a:num) * (n:num) + (b:num)))
                               ((real_of_num:num->real)
                               ((a:num) * (n:num) +
                                (b:num))))))
                         (h:real))
                        ((real_div:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_mul:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_add:real->real->real) (x:real)
                            (h:real))
                           (b:num))
                          ((suminf:(num->real)->real)
                          (\(n:num).
                               (real_mul:real->real->real)
                               ((real_inv:real->real)
                               ((real_of_num:num->real)
                               ((a:num) * (n:num) +
                                (b:num))))
                               ((real_pow:real->num->real)
                                ((real_pow:real->num->real)
                                 ((real_add:real->real->real) (x:real)
                                 (h:real))
                                (a:num))
                               (n:num)))))
                         ((real_mul:real->real->real)
                          ((real_pow:real->num->real) (x:real) (b:num))
                         ((suminf:(num->real)->real)
                         (\(n:num).
                              (real_mul:real->real->real)
                              ((real_inv:real->real)
                              ((real_of_num:num->real)
                              ((a:num) * (n:num) +
                               (b:num))))
                              ((real_pow:real->num->real)
                               ((real_pow:real->num->real) (x:real)
                               (a:num))
                              (n:num))))))
                        (h:real))))
                        (e:real) [116]
                proof
                  let h be real;
                  (real_lt:real->real->bool)
                  ((real_abs:real->real) (h:real))
                  ((real_sub:real->real->real)
                   ((real_of_num:num->real)1)
                  ((real_abs:real->real) (x:real)))
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_abs:real->real) (h:real))
                  ==> (real_lt:real->real->bool)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real)
                       ((real_div:real->real->real)
                        ((real_sub:real->real->real)
                         ((suminf:(num->real)->real)
                         (\(n:num).
                              (real_div:real->real->real)
                              ((real_pow:real->num->real)
                               ((real_add:real->real->real) (x:real)
                               (h:real))
                              ((a:num) * (n:num) + (b:num)))
                              ((real_of_num:num->real)
                              ((a:num) * (n:num) +
                               (b:num)))))
                        ((suminf:(num->real)->real)
                        (\(n:num).
                             (real_div:real->real->real)
                             ((real_pow:real->num->real) (x:real)
                             ((a:num) * (n:num) + (b:num)))
                             ((real_of_num:num->real)
                             ((a:num) * (n:num) +
                              (b:num))))))
                       (h:real))
                      ((real_div:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_mul:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_add:real->real->real) (x:real)
                          (h:real))
                         (b:num))
                        ((suminf:(num->real)->real)
                        (\(n:num).
                             (real_mul:real->real->real)
                             ((real_inv:real->real)
                             ((real_of_num:num->real)
                             ((a:num) * (n:num) +
                              (b:num))))
                             ((real_pow:real->num->real)
                              ((real_pow:real->num->real)
                               ((real_add:real->real->real) (x:real)
                               (h:real))
                              (a:num))
                             (n:num)))))
                       ((real_mul:real->real->real)
                        ((real_pow:real->num->real) (x:real) (b:num))
                       ((suminf:(num->real)->real)
                       (\(n:num).
                            (real_mul:real->real->real)
                            ((real_inv:real->real)
                            ((real_of_num:num->real)
                            ((a:num) * (n:num) +
                             (b:num))))
                            ((real_pow:real->num->real)
                             ((real_pow:real->num->real) (x:real)
                             (a:num))
                            (n:num))))))
                      (h:real))))
                      (e:real) [117]
                  proof
                    assume (real_lt:real->real->bool)
                           ((real_abs:real->real) (h:real))
                           ((real_sub:real->real->real)
                            ((real_of_num:num->real)1)
                           ((real_abs:real->real) (x:real))) [118];
                    assume (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((real_abs:real->real) (h:real)) [119];
                    (real_lt:real->real->bool)
                    ((real_abs:real->real) (h:real))
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    ((real_abs:real->real) (x:real)))
                    ==> (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_add:real->real->real) (x:real) (h:real)))
                        ((real_of_num:num->real)1) [120]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,3,11,13,64,78,115,119;
                    (real_lt:real->real->bool)
                    ((real_abs:real->real)
                    ((real_add:real->real->real) (x:real) (h:real)))
                    ((real_of_num:num->real)1) [121]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "abs(h) < &1 - abs(x)")),5,4,3,11,13,64,78,115,119,118,120;
                    (real_lt:real->real->bool)
                    ((real_abs:real->real)
                    ((real_add:real->real->real) (x:real) (h:real)))
                    ((real_of_num:num->real)1)
                    ==> (real_sub:real->real->real)
                        ((suminf:(num->real)->real)
                        (\(n:num).
                             (real_div:real->real->real)
                             ((real_pow:real->num->real)
                              ((real_add:real->real->real) (x:real)
                              (h:real))
                             ((a:num) * (n:num) + (b:num)))
                             ((real_of_num:num->real)
                             ((a:num) * (n:num) +
                              (b:num)))))
                        ((suminf:(num->real)->real)
                        (\(n:num).
                             (real_div:real->real->real)
                             ((real_pow:real->num->real) (x:real)
                             ((a:num) * (n:num) + (b:num)))
                             ((real_of_num:num->real)
                             ((a:num) * (n:num) +
                              (b:num))))) =
                        (real_sub:real->real->real)
                        ((real_mul:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_add:real->real->real) (x:real)
                          (h:real))
                         (b:num))
                        ((suminf:(num->real)->real)
                        (\(n:num).
                             (real_mul:real->real->real)
                             ((real_inv:real->real)
                             ((real_of_num:num->real)
                             ((a:num) * (n:num) +
                              (b:num))))
                             ((real_pow:real->num->real)
                              ((real_pow:real->num->real)
                               ((real_add:real->real->real) (x:real)
                               (h:real))
                              (a:num))
                             (n:num)))))
                        ((real_mul:real->real->real)
                         ((real_pow:real->num->real) (x:real) (b:num))
                        ((suminf:(num->real)->real)
                        (\(n:num).
                             (real_mul:real->real->real)
                             ((real_inv:real->real)
                             ((real_of_num:num->real)
                             ((a:num) * (n:num) +
                              (b:num))))
                             ((real_pow:real->num->real)
                              ((real_pow:real->num->real) (x:real)
                              (a:num))
                             (n:num))))) [122]
                    proof
                      assume (real_lt:real->real->bool)
                             ((real_abs:real->real)
                             ((real_add:real->real->real) (x:real)
                             (h:real)))
                             ((real_of_num:num->real)1) [123];
                      !(z:real).
                          (real_lt:real->real->bool)
                          ((real_abs:real->real) (z:real))
                          ((real_of_num:num->real)1)
                          ==> (suminf:(num->real)->real)
                              (\(n:num).
                                   (real_div:real->real->real)
                                   ((real_pow:real->num->real) (z:real)
                                   ((a:num) * (n:num) + (b:num)))
                                   ((real_of_num:num->real)
                                   ((a:num) * (n:num) +
                                    (b:num)))) =
                              (real_mul:real->real->real)
                              ((real_pow:real->num->real) (z:real)
                              (b:num))
                              ((suminf:(num->real)->real)
                              (\(n:num).
                                   (real_mul:real->real->real)
                                   ((real_inv:real->real)
                                   ((real_of_num:num->real)
                                   ((a:num) * (n:num) +
                                    (b:num))))
                                   ((real_pow:real->num->real)
                                    ((real_pow:real->num->real)
                                     (z:real)
                                    (a:num))
                                   (n:num)))) [124]
                      proof
                        let z be real;
                        (real_lt:real->real->bool)
                        ((real_abs:real->real) (z:real))
                        ((real_of_num:num->real)1)
                        ==> (suminf:(num->real)->real)
                            (\(n:num).
                                 (real_div:real->real->real)
                                 ((real_pow:real->num->real) (z:real)
                                 ((a:num) * (n:num) + (b:num)))
                                 ((real_of_num:num->real)
                                 ((a:num) * (n:num) +
                                  (b:num)))) =
                            (real_mul:real->real->real)
                            ((real_pow:real->num->real) (z:real)
                            (b:num))
                            ((suminf:(num->real)->real)
                            (\(n:num).
                                 (real_mul:real->real->real)
                                 ((real_inv:real->real)
                                 ((real_of_num:num->real)
                                 ((a:num) * (n:num) +
                                  (b:num))))
                                 ((real_pow:real->num->real)
                                  ((real_pow:real->num->real) (z:real)
                                  (a:num))
                                 (n:num)))) [125]
                        proof
                          assume (real_lt:real->real->bool)
                                 ((real_abs:real->real) (z:real))
                                 ((real_of_num:num->real)1) [126];
                          !(n:num).
                              (n:num) >= 0
                              ==> (real_le:real->real->bool)
                                  ((real_abs:real->real)
                                  ((\(n:num).
                                        (real_mul:real->real->real)
                                        ((real_inv:real->real)
                                        ((real_of_num:num->real)
                                        ((a:num) * (n:num) +
                                         (b:num))))
                                        ((real_pow:real->num->real)
                                         ((real_pow:real->num->real)
                                          (z:real)
                                         (a:num))
                                        (n:num)))
                                  (n:num)))
                                  ((\(n:num).
                                        (real_pow:real->num->real)
                                        ((real_abs:real->real)
                                        ((real_pow:real->num->real)
                                         (z:real)
                                        (a:num)))
                                        (n:num))
                                  (n:num)) [127]
                          proof
                            let n be num;
                            (n:num) >= 0
                            ==> (real_le:real->real->bool)
                                ((real_abs:real->real)
                                ((\(n:num).
                                      (real_mul:real->real->real)
                                      ((real_inv:real->real)
                                      ((real_of_num:num->real)
                                      ((a:num) * (n:num) +
                                       (b:num))))
                                      ((real_pow:real->num->real)
                                       ((real_pow:real->num->real)
                                        (z:real)
                                       (a:num))
                                      (n:num)))
                                (n:num)))
                                ((\(n:num).
                                      (real_pow:real->num->real)
                                      ((real_abs:real->real)
                                      ((real_pow:real->num->real)
                                       (z:real)
                                      (a:num)))
                                      (n:num))
                                (n:num)) [128]
                            proof
                              assume (n:num) >= 0 [129];
                              (real_le:real->real->bool)
                              ((real_inv:real->real)
                              ((real_of_num:num->real)((a:num) *
                                                       (n:num) +
                                                       (b:num))))
                              ((real_of_num:num->real)1) [130]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [REAL_INV_LE_1;
  REAL_OF_NUM_LE;
  ARITH_RULE (parse_term "~(b = 0) ==> 1 <= a + b")]),5,4,3,11,13,64,78,115,119,118,123,126,129;
                              (real_le:real->real->bool)
                              ((real_abs:real->real)
                              ((real_inv:real->real)
                              ((real_of_num:num->real)((a:num) *
                                                       (n:num) +
                                                       (b:num)))))
                              ((real_of_num:num->real)1) [131]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_INV; REAL_ABS_NUM]),5,4,3,11,13,64,78,115,119,118,123,126,129,130;
                              (real_le:real->real->bool)
                              ((real_abs:real->real)
                              ((real_inv:real->real)
                              ((real_of_num:num->real)((a:num) *
                                                       (n:num) +
                                                       (b:num)))))
                              ((real_of_num:num->real)1) /\
                              (real_le:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((real_abs:real->real)
                              ((real_pow:real->num->real)
                               ((real_pow:real->num->real) (z:real)
                               (a:num))
                              (n:num))) [132]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_POS]),5,4,3,11,13,64,78,115,119,118,123,126,129,131;
                              (real_le:real->real->bool)
                              ((real_mul:real->real->real)
                               ((real_abs:real->real)
                               ((real_inv:real->real)
                               ((real_of_num:num->real)((a:num) *
                                                        (n:num) +
                                                        (b:num)))))
                              ((real_abs:real->real)
                              ((real_pow:real->num->real)
                               ((real_pow:real->num->real) (z:real)
                               (a:num))
                              (n:num))))
                              ((real_mul:real->real->real)
                               ((real_of_num:num->real)1)
                              ((real_abs:real->real)
                              ((real_pow:real->num->real)
                               ((real_pow:real->num->real) (z:real)
                               (a:num))
                              (n:num)))) [133]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_RMUL),5,4,3,11,13,64,78,115,119,118,123,126,129,132;
                              (real_le:real->real->bool)
                              ((real_mul:real->real->real)
                               ((real_abs:real->real)
                               ((real_inv:real->real)
                               ((real_of_num:num->real)((a:num) *
                                                        (n:num) +
                                                        (b:num)))))
                              ((real_abs:real->real)
                              ((real_pow:real->num->real)
                               ((real_pow:real->num->real) (z:real)
                               (a:num))
                              (n:num))))
                              ((real_abs:real->real)
                              ((real_pow:real->num->real)
                               ((real_pow:real->num->real) (z:real)
                               (a:num))
                              (n:num))) [134]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID]),5,4,3,11,13,64,78,115,119,118,123,126,129,133;
                            qed
                              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_MUL; GSYM REAL_ABS_POW; REAL_ABS_NUM])),5,4,3,11,13,64,78,115,119,118,123,126,129,134;
                          qed
                            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC)),5,4,3,11,13,64,78,115,119,118,123,126,128;
                          ?(N:num).
                              !(n:num).
                                  (n:num) >= (N:num)
                                  ==> (real_le:real->real->bool)
                                      ((real_abs:real->real)
                                      ((\(n:num).
                                            (real_mul:real->real->real)
                                            ((real_inv:real->real)
                                            ((real_of_num:num->real)
                                            ((a:num) * (n:num) +
                                             (b:num))))
                                            ((real_pow:real->num->real)
                                             ((real_pow:real->num->real)
                                              (z:real)
                                             (a:num))
                                            (n:num)))
                                      (n:num)))
                                      ((\(n:num).
                                            (real_pow:real->num->real)
                                            ((real_abs:real->real)
                                            ((real_pow:real->num->real)
                                             (z:real)
                                            (a:num)))
                                            (n:num))
                                      (n:num)) [135]
                            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "0"))),5,4,3,11,13,64,78,115,119,118,123,126,127;
                          ~((a:num) = 0) /\
                          (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((real_abs:real->real) (z:real)) /\
                          (real_lt:real->real->bool)
                          ((real_abs:real->real) (z:real))
                          ((real_of_num:num->real)1) [136]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_ABS_POS]),5,4,3,11,13,64,78,115,119,118,123,126;
                          (real_lt:real->real->bool)
                          ((real_pow:real->num->real)
                           ((real_abs:real->real) (z:real))
                          (a:num))
                          ((real_pow:real->num->real)
                           ((real_of_num:num->real)1)
                          (a:num)) [137]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_LT2),5,4,3,11,13,64,78,115,119,118,123,126,136;
                          (real_lt:real->real->bool)
                          ((real_pow:real->num->real)
                           ((real_abs:real->real) (z:real))
                          (a:num))
                          ((real_of_num:num->real)1) [138]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBST1_TAC (SYM (SPEC (parse_term "a:num") REAL_POW_ONE))),5,4,3,11,13,64,78,115,119,118,123,126,137;
                          (real_lt:real->real->bool)
                          ((real_abs:real->real)
                          ((real_abs:real->real)
                          ((real_pow:real->num->real) (z:real) (a:num))))
                          ((real_of_num:num->real)1) [139]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_ABS; REAL_ABS_POW]),5,4,3,11,13,64,78,115,119,118,123,126,138;
                          (\(n:num).
                               (real_pow:real->num->real)
                               ((real_abs:real->real)
                               ((real_pow:real->num->real) (z:real)
                               (a:num)))
                               (n:num)) sums
                          (real_inv:real->real)
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)1)
                          ((real_abs:real->real)
                          ((real_pow:real->num->real) (z:real) (a:num)))) [140]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC GP),5,4,3,11,13,64,78,115,119,118,123,126,139;
                          ?(s:real).
                              (\(n:num).
                                   (real_pow:real->num->real)
                                   ((real_abs:real->real)
                                   ((real_pow:real->num->real) (z:real)
                                   (a:num)))
                                   (n:num)) sums
                              (s:real) [141]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "inv(&1 - abs(z pow a))")),5,4,3,11,13,64,78,115,119,118,123,126,140;
                          (summable:(num->real)->bool)
                          (\(n:num).
                               (real_pow:real->num->real)
                               ((real_abs:real->real)
                               ((real_pow:real->num->real) (z:real)
                               (a:num)))
                               (n:num)) [142]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [summable]),5,4,3,11,13,64,78,115,119,118,123,126,141;
                          (?(N:num).
                               !(n:num).
                                   (n:num) >= (N:num)
                                   ==> (real_le:real->real->bool)
                                       ((real_abs:real->real)
                                       ((\(n:num).
                                             (real_mul:real->real->real)
                                             ((real_inv:real->real)
                                             ((real_of_num:num->real)
                                             ((a:num) * (n:num) +
                                              (b:num))))
                                             ((real_pow:real->num->real)
                                              ((real_pow:real->num->real)
                                               (z:real)
                                              (a:num))
                                             (n:num)))
                                       (n:num)))
                                       ((\(n:num).
                                             (real_pow:real->num->real)
                                             ((real_abs:real->real)
                                             ((real_pow:real->num->real)
                                              (z:real)
                                             (a:num)))
                                             (n:num))
                                       (n:num))) /\
                          (summable:(num->real)->bool)
                          (\(n:num).
                               (real_pow:real->num->real)
                               ((real_abs:real->real)
                               ((real_pow:real->num->real) (z:real)
                               (a:num)))
                               (n:num)) [143]
                            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC)),5,4,3,11,13,64,78,115,119,118,123,126,135,142;
                          ?(g:num->real).
                              (?(N:num).
                                   !(n:num).
                                       (n:num) >= (N:num)
                                       ==> (real_le:real->real->bool)
                                           ((real_abs:real->real)
                                           ((\(n:num).
                                                 (real_mul:real->real->real)
                                                 ((real_inv:real->real)
                                                 ((real_of_num:num->real)
                                                 ((a:num) * (n:num) +
                                                  (b:num))))
                                                 ((real_pow:real->num->real)
                                                  ((real_pow:real->num->real)
                                                   (z:real)
                                                  (a:num))
                                                 (n:num)))
                                           (n:num)))
                                           ((g:num->real) (n:num))) /\
                              (summable:(num->real)->bool)
                              (g:num->real) [144]
                            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\n. abs(z pow a) pow n"))),5,4,3,11,13,64,78,115,119,118,123,126,143;
                          (summable:(num->real)->bool)
                          (\(n:num).
                               (real_mul:real->real->real)
                               ((real_inv:real->real)
                               ((real_of_num:num->real)((a:num) *
                                                        (n:num) +
                                                        (b:num))))
                               ((real_pow:real->num->real)
                                ((real_pow:real->num->real) (z:real)
                                (a:num))
                               (n:num))) [145]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SER_COMPAR),5,4,3,11,13,64,78,115,119,118,123,126,144;
                          (summable:(num->real)->bool)
                          (\(n:num).
                               (real_mul:real->real->real)
                               ((real_inv:real->real)
                               ((real_of_num:num->real)((b:num) +
                                                        (a:num) *
                                                        (n:num))))
                               ((real_pow:real->num->real)
                                ((real_pow:real->num->real) (z:real)
                                (a:num))
                               (n:num))) [146]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),5,4,3,11,13,64,78,115,119,118,123,126,145;
                          (\(n:num).
                               (real_mul:real->real->real)
                               ((real_inv:real->real)
                               ((real_of_num:num->real)((b:num) +
                                                        (a:num) *
                                                        (n:num))))
                               ((real_pow:real->num->real)
                                ((real_pow:real->num->real) (z:real)
                                (a:num))
                               (n:num))) sums
                          (suminf:(num->real)->real)
                          (\(n:num).
                               (real_mul:real->real->real)
                               ((real_inv:real->real)
                               ((real_of_num:num->real)((b:num) +
                                                        (a:num) *
                                                        (n:num))))
                               ((real_pow:real->num->real)
                                ((real_pow:real->num->real) (z:real)
                                (a:num))
                               (n:num))) [147]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUMMABLE_SUM),5,4,3,11,13,64,78,115,119,118,123,126,146;
                          (\(n:num).
                               (real_mul:real->real->real)
                               ((real_inv:real->real)
                               ((real_of_num:num->real)((b:num) +
                                                        (a:num) *
                                                        (n:num))))
                               ((real_pow:real->num->real) (z:real)
                               ((a:num) * (n:num)))) sums
                          (suminf:(num->real)->real)
                          (\(n:num).
                               (real_mul:real->real->real)
                               ((real_inv:real->real)
                               ((real_of_num:num->real)((b:num) +
                                                        (a:num) *
                                                        (n:num))))
                               ((real_pow:real->num->real)
                                ((real_pow:real->num->real) (z:real)
                                (a:num))
                               (n:num))) [148]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_POW_POW]),5,4,3,11,13,64,78,115,119,118,123,126,147;
                          (\(n:num).
                               (real_mul:real->real->real)
                               ((real_pow:real->num->real) (z:real)
                               ((a:num) * (n:num)))
                               ((real_inv:real->real)
                               ((real_of_num:num->real)((b:num) +
                                                        (a:num) *
                                                        (n:num))))) sums
                          (suminf:(num->real)->real)
                          (\(n:num).
                               (real_mul:real->real->real)
                               ((real_inv:real->real)
                               ((real_of_num:num->real)((b:num) +
                                                        (a:num) *
                                                        (n:num))))
                               ((real_pow:real->num->real)
                                ((real_pow:real->num->real) (z:real)
                                (a:num))
                               (n:num))) [149]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [REAL_MUL_SYM]),5,4,3,11,13,64,78,115,119,118,123,126,148;
                          (\(n:num).
                               (real_mul:real->real->real)
                               ((real_pow:real->num->real) (z:real)
                               (b:num))
                               ((real_mul:real->real->real)
                                ((real_pow:real->num->real) (z:real)
                                ((a:num) * (n:num)))
                               ((real_inv:real->real)
                               ((real_of_num:num->real)((b:num) +
                                                        (a:num) *
                                                        (n:num)))))) sums
                          (real_mul:real->real->real)
                          ((real_pow:real->num->real) (z:real) (b:num))
                          ((suminf:(num->real)->real)
                          (\(n:num).
                               (real_mul:real->real->real)
                               ((real_inv:real->real)
                               ((real_of_num:num->real)((b:num) +
                                                        (a:num) *
                                                        (n:num))))
                               ((real_pow:real->num->real)
                                ((real_pow:real->num->real) (z:real)
                                (a:num))
                               (n:num)))) [150]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SER_CMUL),5,4,3,11,13,64,78,115,119,118,123,126,149;
                          (\(n:num).
                               (real_div:real->real->real)
                               ((real_pow:real->num->real) (z:real)
                               ((b:num) + (a:num) * (n:num)))
                               ((real_of_num:num->real)((b:num) +
                                                        (a:num) *
                                                        (n:num)))) sums
                          (real_mul:real->real->real)
                          ((real_pow:real->num->real) (z:real) (b:num))
                          ((suminf:(num->real)->real)
                          (\(n:num).
                               (real_mul:real->real->real)
                               ((real_inv:real->real)
                               ((real_of_num:num->real)((b:num) +
                                                        (a:num) *
                                                        (n:num))))
                               ((real_pow:real->num->real)
                                ((real_pow:real->num->real) (z:real)
                                (a:num))
                               (n:num)))) [151]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POW_ADD; real_div; GSYM REAL_MUL_ASSOC]),5,4,3,11,13,64,78,115,119,118,123,126,150;
                          (\(n:num).
                               (real_div:real->real->real)
                               ((real_pow:real->num->real) (z:real)
                               ((a:num) * (n:num) + (b:num)))
                               ((real_of_num:num->real)((a:num) *
                                                        (n:num) +
                                                        (b:num)))) sums
                          (real_mul:real->real->real)
                          ((real_pow:real->num->real) (z:real) (b:num))
                          ((suminf:(num->real)->real)
                          (\(n:num).
                               (real_mul:real->real->real)
                               ((real_inv:real->real)
                               ((real_of_num:num->real)((a:num) *
                                                        (n:num) +
                                                        (b:num))))
                               ((real_pow:real->num->real)
                                ((real_pow:real->num->real) (z:real)
                                (a:num))
                               (n:num)))) [152]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),5,4,3,11,13,64,78,115,119,118,123,126,151;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (GSYM SUM_UNIQ)),5,4,3,11,13,64,78,115,119,118,123,126,152;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,3,11,13,64,78,115,119,118,123,125;
                      (real_sub:real->real->real)
                      ((suminf:(num->real)->real)
                      (\(n:num).
                           (real_div:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_add:real->real->real) (x:real)
                            (h:real))
                           ((a:num) * (n:num) + (b:num)))
                           ((real_of_num:num->real)((a:num) * (n:num) +
                                                    (b:num)))))
                      ((suminf:(num->real)->real)
                      (\(n:num).
                           (real_div:real->real->real)
                           ((real_pow:real->num->real) (x:real)
                           ((a:num) * (n:num) + (b:num)))
                           ((real_of_num:num->real)((a:num) * (n:num) +
                                                    (b:num))))) =
                      (real_sub:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_add:real->real->real) (x:real) (h:real))
                       (b:num))
                      ((suminf:(num->real)->real)
                      (\(n:num).
                           (real_mul:real->real->real)
                           ((real_inv:real->real)
                           ((real_of_num:num->real)((a:num) * (n:num) +
                                                    (b:num))))
                           ((real_pow:real->num->real)
                            ((real_pow:real->num->real)
                             ((real_add:real->real->real) (x:real)
                             (h:real))
                            (a:num))
                           (n:num)))))
                      ((real_mul:real->real->real)
                       ((real_pow:real->num->real) (x:real) (b:num))
                      ((suminf:(num->real)->real)
                      (\(n:num).
                           (real_mul:real->real->real)
                           ((real_inv:real->real)
                           ((real_of_num:num->real)((a:num) * (n:num) +
                                                    (b:num))))
                           ((real_pow:real->num->real)
                            ((real_pow:real->num->real) (x:real)
                            (a:num))
                           (n:num))))) [153] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "!z. abs(z) < &1\n        ==> (suminf (\\n. z pow (a * n + b) / &(a * n + b)) =\n             z pow b * suminf (\\n. inv (&(a * n + b)) * z pow a pow n))")
  (fun th -> ASM_SIMP_TAC [th])),5,4,3,11,13,64,78,115,119,118,123,124;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,11,13,64,78,115,119,118,123,153;
                    (real_sub:real->real->real)
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_div:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_add:real->real->real) (x:real)
                          (h:real))
                         ((a:num) * (n:num) + (b:num)))
                         ((real_of_num:num->real)((a:num) * (n:num) +
                                                  (b:num)))))
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         ((a:num) * (n:num) + (b:num)))
                         ((real_of_num:num->real)((a:num) * (n:num) +
                                                  (b:num))))) =
                    (real_sub:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_add:real->real->real) (x:real) (h:real))
                     (b:num))
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_mul:real->real->real)
                         ((real_inv:real->real)
                         ((real_of_num:num->real)((a:num) * (n:num) +
                                                  (b:num))))
                         ((real_pow:real->num->real)
                          ((real_pow:real->num->real)
                           ((real_add:real->real->real) (x:real)
                           (h:real))
                          (a:num))
                         (n:num)))))
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real) (x:real) (b:num))
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_mul:real->real->real)
                         ((real_inv:real->real)
                         ((real_of_num:num->real)((a:num) * (n:num) +
                                                  (b:num))))
                         ((real_pow:real->num->real)
                          ((real_pow:real->num->real) (x:real) (a:num))
                         (n:num))))) [154]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "abs(x + h) < &1") ASSUME_TAC),5,4,3,11,13,64,78,115,119,118,121,122;
                    (real_div:real->real->real)
                    ((real_sub:real->real->real)
                     ((suminf:(num->real)->real)
                     (\(n:num).
                          (real_div:real->real->real)
                          ((real_pow:real->num->real)
                           ((real_add:real->real->real) (x:real)
                           (h:real))
                          ((a:num) * (n:num) + (b:num)))
                          ((real_of_num:num->real)((a:num) * (n:num) +
                                                   (b:num)))))
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         ((a:num) * (n:num) + (b:num)))
                         ((real_of_num:num->real)((a:num) * (n:num) +
                                                  (b:num)))))) =
                    (real_div:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_add:real->real->real) (x:real) (h:real))
                      (b:num))
                     ((suminf:(num->real)->real)
                     (\(n:num).
                          (real_mul:real->real->real)
                          ((real_inv:real->real)
                          ((real_of_num:num->real)((a:num) * (n:num) +
                                                   (b:num))))
                          ((real_pow:real->num->real)
                           ((real_pow:real->num->real)
                            ((real_add:real->real->real) (x:real)
                            (h:real))
                           (a:num))
                          (n:num)))))
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real) (x:real) (b:num))
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_mul:real->real->real)
                         ((real_inv:real->real)
                         ((real_of_num:num->real)((a:num) * (n:num) +
                                                  (b:num))))
                         ((real_pow:real->num->real)
                          ((real_pow:real->num->real) (x:real) (a:num))
                         (n:num)))))) [155]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,3,11,13,64,78,115,119,118,154;
                    (real_div:real->real->real)
                    ((real_sub:real->real->real)
                     ((suminf:(num->real)->real)
                     (\(n:num).
                          (real_div:real->real->real)
                          ((real_pow:real->num->real)
                           ((real_add:real->real->real) (x:real)
                           (h:real))
                          ((a:num) * (n:num) + (b:num)))
                          ((real_of_num:num->real)((a:num) * (n:num) +
                                                   (b:num)))))
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         ((a:num) * (n:num) + (b:num)))
                         ((real_of_num:num->real)((a:num) * (n:num) +
                                                  (b:num))))))
                    (h:real) =
                    (real_div:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_add:real->real->real) (x:real) (h:real))
                      (b:num))
                     ((suminf:(num->real)->real)
                     (\(n:num).
                          (real_mul:real->real->real)
                          ((real_inv:real->real)
                          ((real_of_num:num->real)((a:num) * (n:num) +
                                                   (b:num))))
                          ((real_pow:real->num->real)
                           ((real_pow:real->num->real)
                            ((real_add:real->real->real) (x:real)
                            (h:real))
                           (a:num))
                          (n:num)))))
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real) (x:real) (b:num))
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_mul:real->real->real)
                         ((real_inv:real->real)
                         ((real_of_num:num->real)((a:num) * (n:num) +
                                                  (b:num))))
                         ((real_pow:real->num->real)
                          ((real_pow:real->num->real) (x:real) (a:num))
                         (n:num))))))
                    (h:real) [156]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_THM_TAC),5,4,3,11,13,64,78,115,119,118,155;
                    (real_div:real->real->real)
                    ((real_sub:real->real->real)
                     ((suminf:(num->real)->real)
                     (\(n:num).
                          (real_div:real->real->real)
                          ((real_pow:real->num->real)
                           ((real_add:real->real->real) (x:real)
                           (h:real))
                          ((a:num) * (n:num) + (b:num)))
                          ((real_of_num:num->real)((a:num) * (n:num) +
                                                   (b:num)))))
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         ((a:num) * (n:num) + (b:num)))
                         ((real_of_num:num->real)((a:num) * (n:num) +
                                                  (b:num))))))
                    (h:real) =
                    (real_div:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_add:real->real->real) (x:real) (h:real))
                      (b:num))
                     ((suminf:(num->real)->real)
                     (\(n:num).
                          (real_mul:real->real->real)
                          ((real_inv:real->real)
                          ((real_of_num:num->real)((a:num) * (n:num) +
                                                   (b:num))))
                          ((real_pow:real->num->real)
                           ((real_pow:real->num->real)
                            ((real_add:real->real->real) (x:real)
                            (h:real))
                           (a:num))
                          (n:num)))))
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real) (x:real) (b:num))
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_mul:real->real->real)
                         ((real_inv:real->real)
                         ((real_of_num:num->real)((a:num) * (n:num) +
                                                  (b:num))))
                         ((real_pow:real->num->real)
                          ((real_pow:real->num->real) (x:real) (a:num))
                         (n:num))))))
                    (h:real) /\
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    (e:real) [157]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,11,13,64,78,115,119,118,156;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "(a = a') /\\ &0 < b ==> abs(a - a') < b"))),5,4,3,11,13,64,78,115,119,118,157;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,11,13,64,78,115,117;
                !(x':real).
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_abs:real->real) (x':real)) /\
                    (real_lt:real->real->bool)
                    ((real_abs:real->real) (x':real))
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    ((real_abs:real->real) (x:real)))
                    ==> (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real)
                         ((real_div:real->real->real)
                          ((real_sub:real->real->real)
                           ((suminf:(num->real)->real)
                           (\(n:num).
                                (real_div:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_add:real->real->real) (x:real)
                                 (x':real))
                                ((a:num) * (n:num) + (b:num)))
                                ((real_of_num:num->real)
                                ((a:num) * (n:num) +
                                 (b:num)))))
                          ((suminf:(num->real)->real)
                          (\(n:num).
                               (real_div:real->real->real)
                               ((real_pow:real->num->real) (x:real)
                               ((a:num) * (n:num) + (b:num)))
                               ((real_of_num:num->real)
                               ((a:num) * (n:num) +
                                (b:num))))))
                         (x':real))
                        ((real_div:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_mul:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_add:real->real->real) (x:real)
                            (x':real))
                           (b:num))
                          ((suminf:(num->real)->real)
                          (\(n:num).
                               (real_mul:real->real->real)
                               ((real_inv:real->real)
                               ((real_of_num:num->real)
                               ((a:num) * (n:num) +
                                (b:num))))
                               ((real_pow:real->num->real)
                                ((real_pow:real->num->real)
                                 ((real_add:real->real->real) (x:real)
                                 (x':real))
                                (a:num))
                               (n:num)))))
                         ((real_mul:real->real->real)
                          ((real_pow:real->num->real) (x:real) (b:num))
                         ((suminf:(num->real)->real)
                         (\(n:num).
                              (real_mul:real->real->real)
                              ((real_inv:real->real)
                              ((real_of_num:num->real)
                              ((a:num) * (n:num) +
                               (b:num))))
                              ((real_pow:real->num->real)
                               ((real_pow:real->num->real) (x:real)
                               (a:num))
                              (n:num))))))
                        (x':real))))
                        (e:real) [158]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "h:real")),5,4,3,11,13,64,78,115,116;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                ((real_abs:real->real) (x:real))) /\
                (!(x':real).
                     (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real) (x':real)
                     ((real_of_num:num->real)0))) /\
                     (real_lt:real->real->bool)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real) (x':real)
                     ((real_of_num:num->real)0)))
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_abs:real->real) (x:real)))
                     ==> (real_lt:real->real->bool)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_div:real->real->real)
                            ((real_sub:real->real->real)
                             ((suminf:(num->real)->real)
                             (\(n:num).
                                  (real_div:real->real->real)
                                  ((real_pow:real->num->real)
                                   ((real_add:real->real->real)
                                    (x:real)
                                   (x':real))
                                  ((a:num) * (n:num) + (b:num)))
                                  ((real_of_num:num->real)
                                  ((a:num) * (n:num) +
                                   (b:num)))))
                            ((suminf:(num->real)->real)
                            (\(n:num).
                                 (real_div:real->real->real)
                                 ((real_pow:real->num->real) (x:real)
                                 ((a:num) * (n:num) + (b:num)))
                                 ((real_of_num:num->real)
                                 ((a:num) * (n:num) +
                                  (b:num))))))
                           (x':real))
                          ((real_div:real->real->real)
                           ((real_sub:real->real->real)
                            ((real_mul:real->real->real)
                             ((real_pow:real->num->real)
                              ((real_add:real->real->real) (x:real)
                              (x':real))
                             (b:num))
                            ((suminf:(num->real)->real)
                            (\(n:num).
                                 (real_mul:real->real->real)
                                 ((real_inv:real->real)
                                 ((real_of_num:num->real)
                                 ((a:num) * (n:num) +
                                  (b:num))))
                                 ((real_pow:real->num->real)
                                  ((real_pow:real->num->real)
                                   ((real_add:real->real->real)
                                    (x:real)
                                   (x':real))
                                  (a:num))
                                 (n:num)))))
                           ((real_mul:real->real->real)
                            ((real_pow:real->num->real) (x:real)
                            (b:num))
                           ((suminf:(num->real)->real)
                           (\(n:num).
                                (real_mul:real->real->real)
                                ((real_inv:real->real)
                                ((real_of_num:num->real)
                                ((a:num) * (n:num) +
                                 (b:num))))
                                ((real_pow:real->num->real)
                                 ((real_pow:real->num->real) (x:real)
                                 (a:num))
                                (n:num))))))
                          (x':real)))
                         ((real_of_num:num->real)0)))
                         (e:real)) [159]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_SUB_LT; REAL_SUB_RZERO]),5,4,3,11,13,64,78,115,158;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&1 - abs(x)")),5,4,3,11,13,64,78,115,159;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,3,11,13,64,78,114;
            ((\(x':real).
                  (real_sub:real->real->real)
                  ((\(h:real).
                        (real_div:real->real->real)
                        ((real_sub:real->real->real)
                         ((suminf:(num->real)->real)
                         (\(n:num).
                              (real_div:real->real->real)
                              ((real_pow:real->num->real)
                               ((real_add:real->real->real) (x:real)
                               (h:real))
                              ((a:num) * (n:num) + (b:num)))
                              ((real_of_num:num->real)
                              ((a:num) * (n:num) +
                               (b:num)))))
                        ((suminf:(num->real)->real)
                        (\(n:num).
                             (real_div:real->real->real)
                             ((real_pow:real->num->real) (x:real)
                             ((a:num) * (n:num) + (b:num)))
                             ((real_of_num:num->real)
                             ((a:num) * (n:num) +
                              (b:num))))))
                        (h:real))
                  (x':real))
                  ((\(h:real).
                        (real_div:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_pow:real->num->real)
                           ((real_add:real->real->real) (x:real)
                           (h:real))
                          (b:num))
                         ((suminf:(num->real)->real)
                         (\(n:num).
                              (real_mul:real->real->real)
                              ((real_inv:real->real)
                              ((real_of_num:num->real)
                              ((a:num) * (n:num) +
                               (b:num))))
                              ((real_pow:real->num->real)
                               ((real_pow:real->num->real)
                                ((real_add:real->real->real) (x:real)
                                (h:real))
                               (a:num))
                              (n:num)))))
                        ((real_mul:real->real->real)
                         ((real_pow:real->num->real) (x:real) (b:num))
                        ((suminf:(num->real)->real)
                        (\(n:num).
                             (real_mul:real->real->real)
                             ((real_inv:real->real)
                             ((real_of_num:num->real)
                             ((a:num) * (n:num) +
                              (b:num))))
                             ((real_pow:real->num->real)
                              ((real_pow:real->num->real) (x:real)
                              (a:num))
                             (n:num))))))
                        (h:real))
                  (x':real))) tends_real_real
             (real_of_num:num->real)0)
            ((real_of_num:num->real)0) [160]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LIM])),5,4,3,11,13,64,78,113;
            ((\(h:real).
                  (real_div:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_add:real->real->real) (x:real) (h:real))
                    (b:num))
                   ((suminf:(num->real)->real)
                   (\(n:num).
                        (real_mul:real->real->real)
                        ((real_inv:real->real)
                        ((real_of_num:num->real)
                        ((a:num) * (n:num) +
                         (b:num))))
                        ((real_pow:real->num->real)
                         ((real_pow:real->num->real)
                          ((real_add:real->real->real) (x:real)
                          (h:real))
                         (a:num))
                        (n:num)))))
                  ((real_mul:real->real->real)
                   ((real_pow:real->num->real) (x:real) (b:num))
                  ((suminf:(num->real)->real)
                  (\(n:num).
                       (real_mul:real->real->real)
                       ((real_inv:real->real)
                       ((real_of_num:num->real)
                       ((a:num) * (n:num) +
                        (b:num))))
                       ((real_pow:real->num->real)
                        ((real_pow:real->num->real) (x:real) (a:num))
                       (n:num))))))
                  (h:real)) tends_real_real
             (real_div:real->real->real)
             ((real_pow:real->num->real) (x:real) ((b:num) - 1))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             ((real_pow:real->num->real) (x:real) (a:num))))
            ((real_of_num:num->real)0)
            ==> ((\(h:real).
                      (real_div:real->real->real)
                      ((real_sub:real->real->real)
                       ((suminf:(num->real)->real)
                       (\(n:num).
                            (real_div:real->real->real)
                            ((real_pow:real->num->real)
                             ((real_add:real->real->real) (x:real)
                             (h:real))
                            ((a:num) * (n:num) + (b:num)))
                            ((real_of_num:num->real)
                            ((a:num) * (n:num) +
                             (b:num)))))
                      ((suminf:(num->real)->real)
                      (\(n:num).
                           (real_div:real->real->real)
                           ((real_pow:real->num->real) (x:real)
                           ((a:num) * (n:num) + (b:num)))
                           ((real_of_num:num->real)
                           ((a:num) * (n:num) +
                            (b:num))))))
                      (h:real)) tends_real_real
                 (real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real) ((b:num) - 1))
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_pow:real->num->real) (x:real) (a:num))))
                ((real_of_num:num->real)0) [161]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ONCE_REWRITE_RULE [IMP_CONJ] LIM_TRANSFORM)),5,4,3,11,13,64,78,160;
            ((\(x:real).
                  (real_mul:real->real->real)
                  ((real_pow:real->num->real) (x:real) (b:num))
                  ((suminf:(num->real)->real)
                  (\(n:num).
                       (real_mul:real->real->real)
                       ((real_inv:real->real)
                       ((real_of_num:num->real)
                       ((a:num) * (n:num) +
                        (b:num))))
                       ((real_pow:real->num->real)
                        ((real_pow:real->num->real) (x:real) (a:num))
                       (n:num))))) diffl
             (real_div:real->real->real)
             ((real_pow:real->num->real) (x:real) ((b:num) - 1))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             ((real_pow:real->num->real) (x:real) (a:num))))
            (x:real)
            ==> ((\(x:real).
                      (suminf:(num->real)->real)
                      (\(n:num).
                           (real_div:real->real->real)
                           ((real_pow:real->num->real) (x:real)
                           ((a:num) * (n:num) + (b:num)))
                           ((real_of_num:num->real)
                           ((a:num) * (n:num) +
                            (b:num))))) diffl
                 (real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real) ((b:num) - 1))
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_pow:real->num->real) (x:real) (a:num))))
                (x:real) [162]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [diffl]),5,4,3,11,13,64,78,161;
            (real_add:real->real->real)
            ((real_mul:real->real->real)
             ((real_of_num:num->real)(a:num))
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) (x:real) (b:num))
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) (x:real) ((a:num) - 1))
            ((suminf:(num->real)->real)
            (\(n:num).
                 (real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)((n:num) + 1))
                 ((real_of_num:num->real)((a:num) * ((n:num) + 1) +
                                          (b:num))))
                 ((real_pow:real->num->real)
                  ((real_pow:real->num->real) (x:real) (a:num))
                 (n:num)))))))
            ((real_mul:real->real->real)
             ((real_of_num:num->real)(b:num))
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) (x:real) ((b:num) - 1))
            ((suminf:(num->real)->real)
            (\(n:num).
                 (real_mul:real->real->real)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                 ((real_pow:real->num->real)
                  ((real_pow:real->num->real) (x:real) (a:num))
                 (n:num)))))) =
            (real_div:real->real->real)
            ((real_pow:real->num->real) (x:real) ((b:num) - 1))
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
            ((real_pow:real->num->real) (x:real) (a:num)))
            ==> ((\(x:real).
                      (real_mul:real->real->real)
                      ((real_pow:real->num->real) (x:real) (b:num))
                      ((suminf:(num->real)->real)
                      (\(n:num).
                           (real_mul:real->real->real)
                           ((real_inv:real->real)
                           ((real_of_num:num->real)
                           ((a:num) * (n:num) +
                            (b:num))))
                           ((real_pow:real->num->real)
                            ((real_pow:real->num->real) (x:real)
                            (a:num))
                           (n:num))))) diffl
                 (real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real) ((b:num) - 1))
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_pow:real->num->real) (x:real) (a:num))))
                (x:real)
            ==> ((\(x:real).
                      (suminf:(num->real)->real)
                      (\(n:num).
                           (real_div:real->real->real)
                           ((real_pow:real->num->real) (x:real)
                           ((a:num) * (n:num) + (b:num)))
                           ((real_of_num:num->real)
                           ((a:num) * (n:num) +
                            (b:num))))) diffl
                 (real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real) ((b:num) - 1))
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_pow:real->num->real) (x:real) (a:num))))
                (x:real) [163]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),5,4,3,11,13,64,78,162;
            (real_add:real->real->real)
            ((real_mul:real->real->real)
             ((real_mul:real->real->real)
              ((real_of_num:num->real)(a:num))
             ((real_mul:real->real->real)
              ((real_pow:real->num->real) (x:real) ((a:num) - 1))
             ((real_pow:real->num->real) (x:real) (b:num))))
            ((suminf:(num->real)->real)
            (\(n:num).
                 (real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)((n:num) + 1))
                 ((real_of_num:num->real)((a:num) * ((n:num) + 1) +
                                          (b:num))))
                 ((real_pow:real->num->real)
                  ((real_pow:real->num->real) (x:real) (a:num))
                 (n:num)))))
            ((real_mul:real->real->real)
             ((real_mul:real->real->real)
              ((real_of_num:num->real)(b:num))
             ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
            ((suminf:(num->real)->real)
            (\(n:num).
                 (real_mul:real->real->real)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                 ((real_pow:real->num->real)
                  ((real_pow:real->num->real) (x:real) (a:num))
                 (n:num))))) =
            (real_div:real->real->real)
            ((real_pow:real->num->real) (x:real) ((b:num) - 1))
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
            ((real_pow:real->num->real) (x:real) (a:num)))
            ==> ((\(x:real).
                      (real_mul:real->real->real)
                      ((suminf:(num->real)->real)
                      (\(n:num).
                           (real_mul:real->real->real)
                           ((real_inv:real->real)
                           ((real_of_num:num->real)
                           ((a:num) * (n:num) +
                            (b:num))))
                           ((real_pow:real->num->real)
                            ((real_pow:real->num->real) (x:real)
                            (a:num))
                           (n:num))))
                      ((real_pow:real->num->real) (x:real) (b:num))) diffl
                 (real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((suminf:(num->real)->real)
                   (\(n:num).
                        (real_mul:real->real->real)
                        ((real_div:real->real->real)
                         ((real_of_num:num->real)((n:num) + 1))
                        ((real_of_num:num->real)
                        ((a:num) * ((n:num) + 1) +
                         (b:num))))
                        ((real_pow:real->num->real)
                         ((real_pow:real->num->real) (x:real) (a:num))
                        (n:num))))
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)(a:num))
                  ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
                 ((real_pow:real->num->real) (x:real) (b:num)))
                 ((real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)(b:num))
                  ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_mul:real->real->real)
                      ((real_inv:real->real)
                      ((real_of_num:num->real)
                      ((a:num) * (n:num) +
                       (b:num))))
                      ((real_pow:real->num->real)
                       ((real_pow:real->num->real) (x:real) (a:num))
                      (n:num))))))
                (x:real)
            ==> ((\(x:real).
                      (suminf:(num->real)->real)
                      (\(n:num).
                           (real_div:real->real->real)
                           ((real_pow:real->num->real) (x:real)
                           ((a:num) * (n:num) + (b:num)))
                           ((real_of_num:num->real)
                           ((a:num) * (n:num) +
                            (b:num))))) diffl
                 (real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real) ((b:num) - 1))
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_pow:real->num->real) (x:real) (a:num))))
                (x:real) [164]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [REAL_MUL_AC]),5,4,3,11,13,64,78,163;
            (real_add:real->real->real)
            ((real_mul:real->real->real)
             ((real_mul:real->real->real)
              ((real_of_num:num->real)(a:num))
             ((real_mul:real->real->real)
              ((real_pow:real->num->real) (x:real) ((a:num) - 1))
             ((real_pow:real->num->real) (x:real) (b:num))))
            ((suminf:(num->real)->real)
            (\(n:num).
                 (real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)((n:num) + 1))
                 ((real_of_num:num->real)((a:num) * ((n:num) + 1) +
                                          (b:num))))
                 ((real_pow:real->num->real)
                  ((real_pow:real->num->real) (x:real) (a:num))
                 (n:num)))))
            ((real_mul:real->real->real)
             ((real_mul:real->real->real)
              ((real_of_num:num->real)(b:num))
             ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
            ((suminf:(num->real)->real)
            (\(n:num).
                 (real_mul:real->real->real)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                 ((real_pow:real->num->real)
                  ((real_pow:real->num->real) (x:real) (a:num))
                 (n:num))))) =
            (suminf:(num->real)->real)
            (\(n:num).
                 (real_pow:real->num->real) (x:real)
                 ((a:num) * (n:num) + (b:num) - 1))
            ==> ((\(x:real).
                      (real_mul:real->real->real)
                      ((suminf:(num->real)->real)
                      (\(n:num).
                           (real_mul:real->real->real)
                           ((real_inv:real->real)
                           ((real_of_num:num->real)
                           ((a:num) * (n:num) +
                            (b:num))))
                           ((real_pow:real->num->real)
                            ((real_pow:real->num->real) (x:real)
                            (a:num))
                           (n:num))))
                      ((real_pow:real->num->real) (x:real) (b:num))) diffl
                 (real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((suminf:(num->real)->real)
                   (\(n:num).
                        (real_mul:real->real->real)
                        ((real_div:real->real->real)
                         ((real_of_num:num->real)((n:num) + 1))
                        ((real_of_num:num->real)
                        ((a:num) * ((n:num) + 1) +
                         (b:num))))
                        ((real_pow:real->num->real)
                         ((real_pow:real->num->real) (x:real) (a:num))
                        (n:num))))
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)(a:num))
                  ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
                 ((real_pow:real->num->real) (x:real) (b:num)))
                 ((real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)(b:num))
                  ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_mul:real->real->real)
                      ((real_inv:real->real)
                      ((real_of_num:num->real)
                      ((a:num) * (n:num) +
                       (b:num))))
                      ((real_pow:real->num->real)
                       ((real_pow:real->num->real) (x:real) (a:num))
                      (n:num))))))
                (x:real)
            ==> ((\(x:real).
                      (suminf:(num->real)->real)
                      (\(n:num).
                           (real_div:real->real->real)
                           ((real_pow:real->num->real) (x:real)
                           ((a:num) * (n:num) + (b:num)))
                           ((real_of_num:num->real)
                           ((a:num) * (n:num) +
                            (b:num))))) diffl
                 (real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real) ((b:num) - 1))
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_pow:real->num->real) (x:real) (a:num))))
                (x:real) [165] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "x pow (b - 1) / (&1 - x pow a) = suminf (\\n. x pow (a * n + b - 1))")
  ((o) SUBST1_TAC SYM)),5,4,3,11,13,64,78,112,164;
            (\(n:num).
                 (real_pow:real->num->real) (x:real)
                 ((a:num) * (n:num) + (b:num) - 1)) sums
            (real_add:real->real->real)
            ((real_mul:real->real->real)
             ((real_mul:real->real->real)
              ((real_of_num:num->real)(a:num))
             ((real_mul:real->real->real)
              ((real_pow:real->num->real) (x:real) ((a:num) - 1))
             ((real_pow:real->num->real) (x:real) (b:num))))
            ((suminf:(num->real)->real)
            (\(n:num).
                 (real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)((n:num) + 1))
                 ((real_of_num:num->real)((a:num) * ((n:num) + 1) +
                                          (b:num))))
                 ((real_pow:real->num->real)
                  ((real_pow:real->num->real) (x:real) (a:num))
                 (n:num)))))
            ((real_mul:real->real->real)
             ((real_mul:real->real->real)
              ((real_of_num:num->real)(b:num))
             ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
            ((suminf:(num->real)->real)
            (\(n:num).
                 (real_mul:real->real->real)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                 ((real_pow:real->num->real)
                  ((real_pow:real->num->real) (x:real) (a:num))
                 (n:num)))))
            ==> ((\(x:real).
                      (real_mul:real->real->real)
                      ((suminf:(num->real)->real)
                      (\(n:num).
                           (real_mul:real->real->real)
                           ((real_inv:real->real)
                           ((real_of_num:num->real)
                           ((a:num) * (n:num) +
                            (b:num))))
                           ((real_pow:real->num->real)
                            ((real_pow:real->num->real) (x:real)
                            (a:num))
                           (n:num))))
                      ((real_pow:real->num->real) (x:real) (b:num))) diffl
                 (real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((suminf:(num->real)->real)
                   (\(n:num).
                        (real_mul:real->real->real)
                        ((real_div:real->real->real)
                         ((real_of_num:num->real)((n:num) + 1))
                        ((real_of_num:num->real)
                        ((a:num) * ((n:num) + 1) +
                         (b:num))))
                        ((real_pow:real->num->real)
                         ((real_pow:real->num->real) (x:real) (a:num))
                        (n:num))))
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)(a:num))
                  ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
                 ((real_pow:real->num->real) (x:real) (b:num)))
                 ((real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)(b:num))
                  ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_mul:real->real->real)
                      ((real_inv:real->real)
                      ((real_of_num:num->real)
                      ((a:num) * (n:num) +
                       (b:num))))
                      ((real_pow:real->num->real)
                       ((real_pow:real->num->real) (x:real) (a:num))
                      (n:num))))))
                (x:real)
            ==> ((\(x:real).
                      (suminf:(num->real)->real)
                      (\(n:num).
                           (real_div:real->real->real)
                           ((real_pow:real->num->real) (x:real)
                           ((a:num) * (n:num) + (b:num)))
                           ((real_of_num:num->real)
                           ((a:num) * (n:num) +
                            (b:num))))) diffl
                 (real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real) ((b:num) - 1))
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_pow:real->num->real) (x:real) (a:num))))
                (x:real) [166]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP SUM_UNIQ))),5,4,3,11,13,64,78,165;
            (\(n:num).
                 (real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)(a:num))
                  ((real_mul:real->real->real)
                   ((real_pow:real->num->real) (x:real) ((a:num) - 1))
                  ((real_pow:real->num->real) (x:real) (b:num))))
                 ((real_mul:real->real->real)
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)(n:num))
                  ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                 ((real_pow:real->num->real)
                  ((real_pow:real->num->real) (x:real) (a:num))
                 ((n:num) - 1))))
                 ((real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)(b:num))
                  ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
                 ((real_mul:real->real->real)
                  ((real_inv:real->real)
                  ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                 ((real_pow:real->num->real)
                  ((real_pow:real->num->real) (x:real) (a:num))
                 (n:num))))) sums
            (real_add:real->real->real)
            ((real_mul:real->real->real)
             ((real_mul:real->real->real)
              ((real_of_num:num->real)(a:num))
             ((real_mul:real->real->real)
              ((real_pow:real->num->real) (x:real) ((a:num) - 1))
             ((real_pow:real->num->real) (x:real) (b:num))))
            ((suminf:(num->real)->real)
            (\(n:num).
                 (real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)((n:num) + 1))
                 ((real_of_num:num->real)((a:num) * ((n:num) + 1) +
                                          (b:num))))
                 ((real_pow:real->num->real)
                  ((real_pow:real->num->real) (x:real) (a:num))
                 (n:num)))))
            ((real_mul:real->real->real)
             ((real_mul:real->real->real)
              ((real_of_num:num->real)(b:num))
             ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
            ((suminf:(num->real)->real)
            (\(n:num).
                 (real_mul:real->real->real)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                 ((real_pow:real->num->real)
                  ((real_pow:real->num->real) (x:real) (a:num))
                 (n:num)))))
            ==> ((\(x:real).
                      (real_mul:real->real->real)
                      ((suminf:(num->real)->real)
                      (\(n:num).
                           (real_mul:real->real->real)
                           ((real_inv:real->real)
                           ((real_of_num:num->real)
                           ((a:num) * (n:num) +
                            (b:num))))
                           ((real_pow:real->num->real)
                            ((real_pow:real->num->real) (x:real)
                            (a:num))
                           (n:num))))
                      ((real_pow:real->num->real) (x:real) (b:num))) diffl
                 (real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((suminf:(num->real)->real)
                   (\(n:num).
                        (real_mul:real->real->real)
                        ((real_div:real->real->real)
                         ((real_of_num:num->real)((n:num) + 1))
                        ((real_of_num:num->real)
                        ((a:num) * ((n:num) + 1) +
                         (b:num))))
                        ((real_pow:real->num->real)
                         ((real_pow:real->num->real) (x:real) (a:num))
                        (n:num))))
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)(a:num))
                  ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
                 ((real_pow:real->num->real) (x:real) (b:num)))
                 ((real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)(b:num))
                  ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_mul:real->real->real)
                      ((real_inv:real->real)
                      ((real_of_num:num->real)
                      ((a:num) * (n:num) +
                       (b:num))))
                      ((real_pow:real->num->real)
                       ((real_pow:real->num->real) (x:real) (a:num))
                      (n:num))))))
                (x:real)
            ==> ((\(x:real).
                      (suminf:(num->real)->real)
                      (\(n:num).
                           (real_div:real->real->real)
                           ((real_pow:real->num->real) (x:real)
                           ((a:num) * (n:num) + (b:num)))
                           ((real_of_num:num->real)
                           ((a:num) * (n:num) +
                            (b:num))))) diffl
                 (real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real) ((b:num) - 1))
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_pow:real->num->real) (x:real) (a:num))))
                (x:real) [167] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!n. (&a * x pow (a - 1) * x pow b) *\n        &n / &(a * n + b) * x pow a pow (n - 1) +\n        (&b * x pow (b - 1)) * inv(&(a * n + b)) * x pow a pow n =\n        x pow (a * n + b - 1)")
  (fun th -> REWRITE_TAC [th])),5,4,3,11,13,64,78,79,166;
            (\(n:num).
                 (real_add:real->real->real)
                 ((\(n:num).
                       (real_mul:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)(a:num))
                       ((real_mul:real->real->real)
                        ((real_pow:real->num->real) (x:real)
                        ((a:num) - 1))
                       ((real_pow:real->num->real) (x:real) (b:num))))
                       ((\(n:num).
                             (real_mul:real->real->real)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(n:num))
                             ((real_of_num:num->real)
                             ((a:num) * (n:num) +
                              (b:num))))
                             ((real_pow:real->num->real)
                              ((real_pow:real->num->real) (x:real)
                              (a:num))
                             ((n:num) - 1)))
                       (n:num)))
                 (n:num))
                 ((\(n:num).
                       (real_mul:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)(b:num))
                       ((real_pow:real->num->real) (x:real)
                       ((b:num) - 1)))
                       ((\(n:num).
                             (real_mul:real->real->real)
                             ((real_inv:real->real)
                             ((real_of_num:num->real)
                             ((a:num) * (n:num) +
                              (b:num))))
                             ((real_pow:real->num->real)
                              ((real_pow:real->num->real) (x:real)
                              (a:num))
                             (n:num)))
                       (n:num)))
                 (n:num))) sums
            (real_add:real->real->real)
            ((real_mul:real->real->real)
             ((real_mul:real->real->real)
              ((real_of_num:num->real)(a:num))
             ((real_mul:real->real->real)
              ((real_pow:real->num->real) (x:real) ((a:num) - 1))
             ((real_pow:real->num->real) (x:real) (b:num))))
            ((suminf:(num->real)->real)
            (\(n:num).
                 (real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)((n:num) + 1))
                 ((real_of_num:num->real)((a:num) * ((n:num) + 1) +
                                          (b:num))))
                 ((real_pow:real->num->real)
                  ((real_pow:real->num->real) (x:real) (a:num))
                 (n:num)))))
            ((real_mul:real->real->real)
             ((real_mul:real->real->real)
              ((real_of_num:num->real)(b:num))
             ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
            ((suminf:(num->real)->real)
            (\(n:num).
                 (real_mul:real->real->real)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                 ((real_pow:real->num->real)
                  ((real_pow:real->num->real) (x:real) (a:num))
                 (n:num)))))
            ==> ((\(x:real).
                      (real_mul:real->real->real)
                      ((suminf:(num->real)->real)
                      (\(n:num).
                           (real_mul:real->real->real)
                           ((real_inv:real->real)
                           ((real_of_num:num->real)
                           ((a:num) * (n:num) +
                            (b:num))))
                           ((real_pow:real->num->real)
                            ((real_pow:real->num->real) (x:real)
                            (a:num))
                           (n:num))))
                      ((real_pow:real->num->real) (x:real) (b:num))) diffl
                 (real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((suminf:(num->real)->real)
                   (\(n:num).
                        (real_mul:real->real->real)
                        ((real_div:real->real->real)
                         ((real_of_num:num->real)((n:num) + 1))
                        ((real_of_num:num->real)
                        ((a:num) * ((n:num) + 1) +
                         (b:num))))
                        ((real_pow:real->num->real)
                         ((real_pow:real->num->real) (x:real) (a:num))
                        (n:num))))
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)(a:num))
                  ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
                 ((real_pow:real->num->real) (x:real) (b:num)))
                 ((real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)(b:num))
                  ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_mul:real->real->real)
                      ((real_inv:real->real)
                      ((real_of_num:num->real)
                      ((a:num) * (n:num) +
                       (b:num))))
                      ((real_pow:real->num->real)
                       ((real_pow:real->num->real) (x:real) (a:num))
                      (n:num))))))
                (x:real)
            ==> ((\(x:real).
                      (suminf:(num->real)->real)
                      (\(n:num).
                           (real_div:real->real->real)
                           ((real_pow:real->num->real) (x:real)
                           ((a:num) * (n:num) + (b:num)))
                           ((real_of_num:num->real)
                           ((a:num) * (n:num) +
                            (b:num))))) diffl
                 (real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real) ((b:num) - 1))
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_pow:real->num->real) (x:real) (a:num))))
                (x:real) [168]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),5,4,3,11,13,64,78,167;
            (\(n:num).
                 (real_mul:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(a:num))
                 ((real_mul:real->real->real)
                  ((real_pow:real->num->real) (x:real) ((a:num) - 1))
                 ((real_pow:real->num->real) (x:real) (b:num))))
                 ((\(n:num).
                       (real_mul:real->real->real)
                       ((real_div:real->real->real)
                        ((real_of_num:num->real)(n:num))
                       ((real_of_num:num->real)
                       ((a:num) * (n:num) +
                        (b:num))))
                       ((real_pow:real->num->real)
                        ((real_pow:real->num->real) (x:real) (a:num))
                       ((n:num) - 1)))
                 (n:num))) sums
            (real_mul:real->real->real)
            ((real_mul:real->real->real)
             ((real_of_num:num->real)(a:num))
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) (x:real) ((a:num) - 1))
            ((real_pow:real->num->real) (x:real) (b:num))))
            ((suminf:(num->real)->real)
            (\(n:num).
                 (real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)((n:num) + 1))
                 ((real_of_num:num->real)((a:num) * ((n:num) + 1) +
                                          (b:num))))
                 ((real_pow:real->num->real)
                  ((real_pow:real->num->real) (x:real) (a:num))
                 (n:num)))) /\
            (\(n:num).
                 (real_mul:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(b:num))
                 ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
                 ((\(n:num).
                       (real_mul:real->real->real)
                       ((real_inv:real->real)
                       ((real_of_num:num->real)
                       ((a:num) * (n:num) +
                        (b:num))))
                       ((real_pow:real->num->real)
                        ((real_pow:real->num->real) (x:real) (a:num))
                       (n:num)))
                 (n:num))) sums
            (real_mul:real->real->real)
            ((real_mul:real->real->real)
             ((real_of_num:num->real)(b:num))
            ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
            ((suminf:(num->real)->real)
            (\(n:num).
                 (real_mul:real->real->real)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                 ((real_pow:real->num->real)
                  ((real_pow:real->num->real) (x:real) (a:num))
                 (n:num))))
            ==> ((\(x:real).
                      (real_mul:real->real->real)
                      ((suminf:(num->real)->real)
                      (\(n:num).
                           (real_mul:real->real->real)
                           ((real_inv:real->real)
                           ((real_of_num:num->real)
                           ((a:num) * (n:num) +
                            (b:num))))
                           ((real_pow:real->num->real)
                            ((real_pow:real->num->real) (x:real)
                            (a:num))
                           (n:num))))
                      ((real_pow:real->num->real) (x:real) (b:num))) diffl
                 (real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((suminf:(num->real)->real)
                   (\(n:num).
                        (real_mul:real->real->real)
                        ((real_div:real->real->real)
                         ((real_of_num:num->real)((n:num) + 1))
                        ((real_of_num:num->real)
                        ((a:num) * ((n:num) + 1) +
                         (b:num))))
                        ((real_pow:real->num->real)
                         ((real_pow:real->num->real) (x:real) (a:num))
                        (n:num))))
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)(a:num))
                  ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
                 ((real_pow:real->num->real) (x:real) (b:num)))
                 ((real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)(b:num))
                  ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_mul:real->real->real)
                      ((real_inv:real->real)
                      ((real_of_num:num->real)
                      ((a:num) * (n:num) +
                       (b:num))))
                      ((real_pow:real->num->real)
                       ((real_pow:real->num->real) (x:real) (a:num))
                      (n:num))))))
                (x:real)
            ==> ((\(x:real).
                      (suminf:(num->real)->real)
                      (\(n:num).
                           (real_div:real->real->real)
                           ((real_pow:real->num->real) (x:real)
                           ((a:num) * (n:num) + (b:num)))
                           ((real_of_num:num->real)
                           ((a:num) * (n:num) +
                            (b:num))))) diffl
                 (real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real) ((b:num) - 1))
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_pow:real->num->real) (x:real) (a:num))))
                (x:real) [169]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP SER_ADD)))),5,4,3,11,13,64,78,168;
            (\(n:num).
                 (real_mul:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(b:num))
                 ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
                 ((\(n:num).
                       (real_mul:real->real->real)
                       ((real_inv:real->real)
                       ((real_of_num:num->real)
                       ((a:num) * (n:num) +
                        (b:num))))
                       ((real_pow:real->num->real)
                        ((real_pow:real->num->real) (x:real) (a:num))
                       (n:num)))
                 (n:num))) sums
            (real_mul:real->real->real)
            ((real_mul:real->real->real)
             ((real_of_num:num->real)(b:num))
            ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
            ((suminf:(num->real)->real)
            (\(n:num).
                 (real_mul:real->real->real)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                 ((real_pow:real->num->real)
                  ((real_pow:real->num->real) (x:real) (a:num))
                 (n:num))))
            ==> (\(n:num).
                     (real_mul:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)(a:num))
                     ((real_mul:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      ((a:num) - 1))
                     ((real_pow:real->num->real) (x:real) (b:num))))
                     ((\(n:num).
                           (real_mul:real->real->real)
                           ((real_div:real->real->real)
                            ((real_of_num:num->real)(n:num))
                           ((real_of_num:num->real)
                           ((a:num) * (n:num) +
                            (b:num))))
                           ((real_pow:real->num->real)
                            ((real_pow:real->num->real) (x:real)
                            (a:num))
                           ((n:num) - 1)))
                     (n:num))) sums
                (real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(a:num))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) ((a:num) - 1))
                ((real_pow:real->num->real) (x:real) (b:num))))
                ((suminf:(num->real)->real)
                (\(n:num).
                     (real_mul:real->real->real)
                     ((real_div:real->real->real)
                      ((real_of_num:num->real)((n:num) + 1))
                     ((real_of_num:num->real)
                     ((a:num) * ((n:num) + 1) +
                      (b:num))))
                     ((real_pow:real->num->real)
                      ((real_pow:real->num->real) (x:real) (a:num))
                     (n:num))))
            ==> ((\(x:real).
                      (real_mul:real->real->real)
                      ((suminf:(num->real)->real)
                      (\(n:num).
                           (real_mul:real->real->real)
                           ((real_inv:real->real)
                           ((real_of_num:num->real)
                           ((a:num) * (n:num) +
                            (b:num))))
                           ((real_pow:real->num->real)
                            ((real_pow:real->num->real) (x:real)
                            (a:num))
                           (n:num))))
                      ((real_pow:real->num->real) (x:real) (b:num))) diffl
                 (real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((suminf:(num->real)->real)
                   (\(n:num).
                        (real_mul:real->real->real)
                        ((real_div:real->real->real)
                         ((real_of_num:num->real)((n:num) + 1))
                        ((real_of_num:num->real)
                        ((a:num) * ((n:num) + 1) +
                         (b:num))))
                        ((real_pow:real->num->real)
                         ((real_pow:real->num->real) (x:real) (a:num))
                        (n:num))))
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)(a:num))
                  ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
                 ((real_pow:real->num->real) (x:real) (b:num)))
                 ((real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)(b:num))
                  ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_mul:real->real->real)
                      ((real_inv:real->real)
                      ((real_of_num:num->real)
                      ((a:num) * (n:num) +
                       (b:num))))
                      ((real_pow:real->num->real)
                       ((real_pow:real->num->real) (x:real) (a:num))
                      (n:num))))))
                (x:real)
            ==> ((\(x:real).
                      (suminf:(num->real)->real)
                      (\(n:num).
                           (real_div:real->real->real)
                           ((real_pow:real->num->real) (x:real)
                           ((a:num) * (n:num) + (b:num)))
                           ((real_of_num:num->real)
                           ((a:num) * (n:num) +
                            (b:num))))) diffl
                 (real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real) ((b:num) - 1))
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_pow:real->num->real) (x:real) (a:num))))
                (x:real) [170]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "a ==> b ==> c <=> b /\\ a ==> c")])),5,4,3,11,13,64,78,169;
            (!(c:real).
                 (\(n:num).
                      (real_mul:real->real->real) (c:real)
                      ((\(n:num).
                            (real_mul:real->real->real)
                            ((real_inv:real->real)
                            ((real_of_num:num->real)
                            ((a:num) * (n:num) +
                             (b:num))))
                            ((real_pow:real->num->real)
                             ((real_pow:real->num->real) (x:real)
                             (a:num))
                            (n:num)))
                      (n:num))) sums
                 (real_mul:real->real->real) (c:real)
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_mul:real->real->real)
                      ((real_inv:real->real)
                      ((real_of_num:num->real)
                      ((a:num) * (n:num) +
                       (b:num))))
                      ((real_pow:real->num->real)
                       ((real_pow:real->num->real) (x:real) (a:num))
                      (n:num)))))
            ==> (\(n:num).
                     (real_mul:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)(a:num))
                     ((real_mul:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      ((a:num) - 1))
                     ((real_pow:real->num->real) (x:real) (b:num))))
                     ((\(n:num).
                           (real_mul:real->real->real)
                           ((real_div:real->real->real)
                            ((real_of_num:num->real)(n:num))
                           ((real_of_num:num->real)
                           ((a:num) * (n:num) +
                            (b:num))))
                           ((real_pow:real->num->real)
                            ((real_pow:real->num->real) (x:real)
                            (a:num))
                           ((n:num) - 1)))
                     (n:num))) sums
                (real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(a:num))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) ((a:num) - 1))
                ((real_pow:real->num->real) (x:real) (b:num))))
                ((suminf:(num->real)->real)
                (\(n:num).
                     (real_mul:real->real->real)
                     ((real_div:real->real->real)
                      ((real_of_num:num->real)((n:num) + 1))
                     ((real_of_num:num->real)
                     ((a:num) * ((n:num) + 1) +
                      (b:num))))
                     ((real_pow:real->num->real)
                      ((real_pow:real->num->real) (x:real) (a:num))
                     (n:num))))
            ==> ((\(x:real).
                      (real_mul:real->real->real)
                      ((suminf:(num->real)->real)
                      (\(n:num).
                           (real_mul:real->real->real)
                           ((real_inv:real->real)
                           ((real_of_num:num->real)
                           ((a:num) * (n:num) +
                            (b:num))))
                           ((real_pow:real->num->real)
                            ((real_pow:real->num->real) (x:real)
                            (a:num))
                           (n:num))))
                      ((real_pow:real->num->real) (x:real) (b:num))) diffl
                 (real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((suminf:(num->real)->real)
                   (\(n:num).
                        (real_mul:real->real->real)
                        ((real_div:real->real->real)
                         ((real_of_num:num->real)((n:num) + 1))
                        ((real_of_num:num->real)
                        ((a:num) * ((n:num) + 1) +
                         (b:num))))
                        ((real_pow:real->num->real)
                         ((real_pow:real->num->real) (x:real) (a:num))
                        (n:num))))
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)(a:num))
                  ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
                 ((real_pow:real->num->real) (x:real) (b:num)))
                 ((real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)(b:num))
                  ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_mul:real->real->real)
                      ((real_inv:real->real)
                      ((real_of_num:num->real)
                      ((a:num) * (n:num) +
                       (b:num))))
                      ((real_pow:real->num->real)
                       ((real_pow:real->num->real) (x:real) (a:num))
                      (n:num))))))
                (x:real)
            ==> ((\(x:real).
                      (suminf:(num->real)->real)
                      (\(n:num).
                           (real_div:real->real->real)
                           ((real_pow:real->num->real) (x:real)
                           ((a:num) * (n:num) + (b:num)))
                           ((real_of_num:num->real)
                           ((a:num) * (n:num) +
                            (b:num))))) diffl
                 (real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real) ((b:num) - 1))
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_pow:real->num->real) (x:real) (a:num))))
                (x:real) [171]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "&b * x pow (b - 1)"))))),5,4,3,11,13,64,78,170;
            (\(n:num).
                 (real_mul:real->real->real)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                 ((real_pow:real->num->real)
                  ((real_pow:real->num->real) (x:real) (a:num))
                 (n:num))) sums
            (suminf:(num->real)->real)
            (\(n:num).
                 (real_mul:real->real->real)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                 ((real_pow:real->num->real)
                  ((real_pow:real->num->real) (x:real) (a:num))
                 (n:num)))
            ==> (\(n:num).
                     (real_mul:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)(a:num))
                     ((real_mul:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      ((a:num) - 1))
                     ((real_pow:real->num->real) (x:real) (b:num))))
                     ((\(n:num).
                           (real_mul:real->real->real)
                           ((real_div:real->real->real)
                            ((real_of_num:num->real)(n:num))
                           ((real_of_num:num->real)
                           ((a:num) * (n:num) +
                            (b:num))))
                           ((real_pow:real->num->real)
                            ((real_pow:real->num->real) (x:real)
                            (a:num))
                           ((n:num) - 1)))
                     (n:num))) sums
                (real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(a:num))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) ((a:num) - 1))
                ((real_pow:real->num->real) (x:real) (b:num))))
                ((suminf:(num->real)->real)
                (\(n:num).
                     (real_mul:real->real->real)
                     ((real_div:real->real->real)
                      ((real_of_num:num->real)((n:num) + 1))
                     ((real_of_num:num->real)
                     ((a:num) * ((n:num) + 1) +
                      (b:num))))
                     ((real_pow:real->num->real)
                      ((real_pow:real->num->real) (x:real) (a:num))
                     (n:num))))
            ==> ((\(x:real).
                      (real_mul:real->real->real)
                      ((suminf:(num->real)->real)
                      (\(n:num).
                           (real_mul:real->real->real)
                           ((real_inv:real->real)
                           ((real_of_num:num->real)
                           ((a:num) * (n:num) +
                            (b:num))))
                           ((real_pow:real->num->real)
                            ((real_pow:real->num->real) (x:real)
                            (a:num))
                           (n:num))))
                      ((real_pow:real->num->real) (x:real) (b:num))) diffl
                 (real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((suminf:(num->real)->real)
                   (\(n:num).
                        (real_mul:real->real->real)
                        ((real_div:real->real->real)
                         ((real_of_num:num->real)((n:num) + 1))
                        ((real_of_num:num->real)
                        ((a:num) * ((n:num) + 1) +
                         (b:num))))
                        ((real_pow:real->num->real)
                         ((real_pow:real->num->real) (x:real) (a:num))
                        (n:num))))
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)(a:num))
                  ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
                 ((real_pow:real->num->real) (x:real) (b:num)))
                 ((real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)(b:num))
                  ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_mul:real->real->real)
                      ((real_inv:real->real)
                      ((real_of_num:num->real)
                      ((a:num) * (n:num) +
                       (b:num))))
                      ((real_pow:real->num->real)
                       ((real_pow:real->num->real) (x:real) (a:num))
                      (n:num))))))
                (x:real)
            ==> ((\(x:real).
                      (suminf:(num->real)->real)
                      (\(n:num).
                           (real_div:real->real->real)
                           ((real_pow:real->num->real) (x:real)
                           ((a:num) * (n:num) + (b:num)))
                           ((real_of_num:num->real)
                           ((a:num) * (n:num) +
                            (b:num))))) diffl
                 (real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real) ((b:num) - 1))
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_pow:real->num->real) (x:real) (a:num))))
                (x:real) [172]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP SER_CMUL)))),5,4,3,11,13,64,78,171;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP SUMMABLE_SUM)))),5,4,3,11,13,64,78,172;
          (summable:(num->real)->bool)
          (\(n:num).
               (real_mul:real->real->real)
               ((real_inv:real->real)
               ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
               ((real_pow:real->num->real)
                ((real_pow:real->num->real) (x:real) (a:num))
               (n:num)))
          ==> (\(n:num).
                   (real_mul:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)(a:num))
                   ((real_mul:real->real->real)
                    ((real_pow:real->num->real) (x:real) ((a:num) - 1))
                   ((real_pow:real->num->real) (x:real) (b:num))))
                   ((\(n:num).
                         (real_mul:real->real->real)
                         ((real_div:real->real->real)
                          ((real_of_num:num->real)(n:num))
                         ((real_of_num:num->real)
                         ((a:num) * (n:num) +
                          (b:num))))
                         ((real_pow:real->num->real)
                          ((real_pow:real->num->real) (x:real) (a:num))
                         ((n:num) - 1)))
                   (n:num))) sums
              (real_mul:real->real->real)
              ((real_mul:real->real->real)
               ((real_of_num:num->real)(a:num))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) ((a:num) - 1))
              ((real_pow:real->num->real) (x:real) (b:num))))
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_mul:real->real->real)
                   ((real_div:real->real->real)
                    ((real_of_num:num->real)((n:num) + 1))
                   ((real_of_num:num->real)
                   ((a:num) * ((n:num) + 1) +
                    (b:num))))
                   ((real_pow:real->num->real)
                    ((real_pow:real->num->real) (x:real) (a:num))
                   (n:num))))
          ==> ((\(x:real).
                    (real_mul:real->real->real)
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_mul:real->real->real)
                         ((real_inv:real->real)
                         ((real_of_num:num->real)
                         ((a:num) * (n:num) +
                          (b:num))))
                         ((real_pow:real->num->real)
                          ((real_pow:real->num->real) (x:real) (a:num))
                         (n:num))))
                    ((real_pow:real->num->real) (x:real) (b:num))) diffl
               (real_add:real->real->real)
               ((real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_mul:real->real->real)
                      ((real_div:real->real->real)
                       ((real_of_num:num->real)((n:num) + 1))
                      ((real_of_num:num->real)
                      ((a:num) * ((n:num) + 1) +
                       (b:num))))
                      ((real_pow:real->num->real)
                       ((real_pow:real->num->real) (x:real) (a:num))
                      (n:num))))
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(a:num))
                ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
               ((real_pow:real->num->real) (x:real) (b:num)))
               ((real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(b:num))
                ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
               ((suminf:(num->real)->real)
               (\(n:num).
                    (real_mul:real->real->real)
                    ((real_inv:real->real)
                    ((real_of_num:num->real)
                    ((a:num) * (n:num) +
                     (b:num))))
                    ((real_pow:real->num->real)
                     ((real_pow:real->num->real) (x:real) (a:num))
                    (n:num))))))
              (x:real)
          ==> ((\(x:real).
                    (suminf:(num->real)->real)
                    (\(n:num).
                         (real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         ((a:num) * (n:num) + (b:num)))
                         ((real_of_num:num->real)
                         ((a:num) * (n:num) +
                          (b:num))))) diffl
               (real_div:real->real->real)
               ((real_pow:real->num->real) (x:real) ((b:num) - 1))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) (x:real) (a:num))))
              (x:real) [173]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (ASSUME_TAC th) (MP_TAC th)))),5,4,3,11,13,64,77;
          (\(n:num).
               (real_mul:real->real->real)
               ((real_mul:real->real->real)
                ((real_of_num:num->real)(a:num))
               ((real_mul:real->real->real)
                ((real_pow:real->num->real) (x:real) ((a:num) - 1))
               ((real_pow:real->num->real) (x:real) (b:num))))
               ((\(n:num).
                     (real_mul:real->real->real)
                     ((real_div:real->real->real)
                      ((real_of_num:num->real)(n:num))
                     ((real_of_num:num->real)
                     ((a:num) * (n:num) +
                      (b:num))))
                     ((real_pow:real->num->real)
                      ((real_pow:real->num->real) (x:real) (a:num))
                     ((n:num) - 1)))
               (n:num))) sums
          (real_mul:real->real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)(a:num))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) (x:real) ((a:num) - 1))
          ((real_pow:real->num->real) (x:real) (b:num))))
          ((suminf:(num->real)->real)
          (\(n:num).
               (real_mul:real->real->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)((n:num) + 1))
               ((real_of_num:num->real)((a:num) * ((n:num) + 1) +
                                        (b:num))))
               ((real_pow:real->num->real)
                ((real_pow:real->num->real) (x:real) (a:num))
               (n:num))))
          ==> ((\(x:real).
                    (real_mul:real->real->real)
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_mul:real->real->real)
                         ((real_inv:real->real)
                         ((real_of_num:num->real)
                         ((a:num) * (n:num) +
                          (b:num))))
                         ((real_pow:real->num->real)
                          ((real_pow:real->num->real) (x:real) (a:num))
                         (n:num))))
                    ((real_pow:real->num->real) (x:real) (b:num))) diffl
               (real_add:real->real->real)
               ((real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_mul:real->real->real)
                      ((real_div:real->real->real)
                       ((real_of_num:num->real)((n:num) + 1))
                      ((real_of_num:num->real)
                      ((a:num) * ((n:num) + 1) +
                       (b:num))))
                      ((real_pow:real->num->real)
                       ((real_pow:real->num->real) (x:real) (a:num))
                      (n:num))))
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(a:num))
                ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
               ((real_pow:real->num->real) (x:real) (b:num)))
               ((real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(b:num))
                ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
               ((suminf:(num->real)->real)
               (\(n:num).
                    (real_mul:real->real->real)
                    ((real_inv:real->real)
                    ((real_of_num:num->real)
                    ((a:num) * (n:num) +
                     (b:num))))
                    ((real_pow:real->num->real)
                     ((real_pow:real->num->real) (x:real) (a:num))
                    (n:num))))))
              (x:real)
          ==> ((\(x:real).
                    (suminf:(num->real)->real)
                    (\(n:num).
                         (real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         ((a:num) * (n:num) + (b:num)))
                         ((real_of_num:num->real)
                         ((a:num) * (n:num) +
                          (b:num))))) diffl
               (real_div:real->real->real)
               ((real_pow:real->num->real) (x:real) ((b:num) - 1))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) (x:real) (a:num))))
              (x:real) [174] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "summable (\\n. inv(&(a * n + b)) * x pow a pow n)")
  MP_TAC)),5,4,3,11,13,64,76,173;
          (!(c:real).
               (\(n:num).
                    (real_mul:real->real->real) (c:real)
                    ((\(n:num).
                          (real_mul:real->real->real)
                          ((real_div:real->real->real)
                           ((real_of_num:num->real)(n:num))
                          ((real_of_num:num->real)
                          ((a:num) * (n:num) +
                           (b:num))))
                          ((real_pow:real->num->real)
                           ((real_pow:real->num->real) (x:real)
                           (a:num))
                          ((n:num) - 1)))
                    (n:num))) sums
               (real_mul:real->real->real) (c:real)
               ((suminf:(num->real)->real)
               (\(n:num).
                    (real_mul:real->real->real)
                    ((real_div:real->real->real)
                     ((real_of_num:num->real)((n:num) + 1))
                    ((real_of_num:num->real)
                    ((a:num) * ((n:num) + 1) +
                     (b:num))))
                    ((real_pow:real->num->real)
                     ((real_pow:real->num->real) (x:real) (a:num))
                    (n:num)))))
          ==> ((\(x:real).
                    (real_mul:real->real->real)
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_mul:real->real->real)
                         ((real_inv:real->real)
                         ((real_of_num:num->real)
                         ((a:num) * (n:num) +
                          (b:num))))
                         ((real_pow:real->num->real)
                          ((real_pow:real->num->real) (x:real) (a:num))
                         (n:num))))
                    ((real_pow:real->num->real) (x:real) (b:num))) diffl
               (real_add:real->real->real)
               ((real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_mul:real->real->real)
                      ((real_div:real->real->real)
                       ((real_of_num:num->real)((n:num) + 1))
                      ((real_of_num:num->real)
                      ((a:num) * ((n:num) + 1) +
                       (b:num))))
                      ((real_pow:real->num->real)
                       ((real_pow:real->num->real) (x:real) (a:num))
                      (n:num))))
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(a:num))
                ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
               ((real_pow:real->num->real) (x:real) (b:num)))
               ((real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(b:num))
                ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
               ((suminf:(num->real)->real)
               (\(n:num).
                    (real_mul:real->real->real)
                    ((real_inv:real->real)
                    ((real_of_num:num->real)
                    ((a:num) * (n:num) +
                     (b:num))))
                    ((real_pow:real->num->real)
                     ((real_pow:real->num->real) (x:real) (a:num))
                    (n:num))))))
              (x:real)
          ==> ((\(x:real).
                    (suminf:(num->real)->real)
                    (\(n:num).
                         (real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         ((a:num) * (n:num) + (b:num)))
                         ((real_of_num:num->real)
                         ((a:num) * (n:num) +
                          (b:num))))) diffl
               (real_div:real->real->real)
               ((real_pow:real->num->real) (x:real) ((b:num) - 1))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) (x:real) (a:num))))
              (x:real) [175]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "&a * x pow (a - 1) * x pow b"))))),5,4,3,11,13,64,174;
          (\(n:num).
               (real_mul:real->real->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(n:num))
               ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
               ((real_pow:real->num->real)
                ((real_pow:real->num->real) (x:real) (a:num))
               ((n:num) - 1))) sums
          (suminf:(num->real)->real)
          (\(n:num).
               (real_mul:real->real->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)((n:num) + 1))
               ((real_of_num:num->real)((a:num) * ((n:num) + 1) +
                                        (b:num))))
               ((real_pow:real->num->real)
                ((real_pow:real->num->real) (x:real) (a:num))
               (n:num)))
          ==> ((\(x:real).
                    (real_mul:real->real->real)
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_mul:real->real->real)
                         ((real_inv:real->real)
                         ((real_of_num:num->real)
                         ((a:num) * (n:num) +
                          (b:num))))
                         ((real_pow:real->num->real)
                          ((real_pow:real->num->real) (x:real) (a:num))
                         (n:num))))
                    ((real_pow:real->num->real) (x:real) (b:num))) diffl
               (real_add:real->real->real)
               ((real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_mul:real->real->real)
                      ((real_div:real->real->real)
                       ((real_of_num:num->real)((n:num) + 1))
                      ((real_of_num:num->real)
                      ((a:num) * ((n:num) + 1) +
                       (b:num))))
                      ((real_pow:real->num->real)
                       ((real_pow:real->num->real) (x:real) (a:num))
                      (n:num))))
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(a:num))
                ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
               ((real_pow:real->num->real) (x:real) (b:num)))
               ((real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(b:num))
                ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
               ((suminf:(num->real)->real)
               (\(n:num).
                    (real_mul:real->real->real)
                    ((real_inv:real->real)
                    ((real_of_num:num->real)
                    ((a:num) * (n:num) +
                     (b:num))))
                    ((real_pow:real->num->real)
                     ((real_pow:real->num->real) (x:real) (a:num))
                    (n:num))))))
              (x:real)
          ==> ((\(x:real).
                    (suminf:(num->real)->real)
                    (\(n:num).
                         (real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         ((a:num) * (n:num) + (b:num)))
                         ((real_of_num:num->real)
                         ((a:num) * (n:num) +
                          (b:num))))) diffl
               (real_div:real->real->real)
               ((real_pow:real->num->real) (x:real) ((b:num) - 1))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) (x:real) (a:num))))
              (x:real) [176]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP SER_CMUL))),5,4,3,11,13,64,175;
          (\(n:num).
               (real_mul:real->real->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(n:num))
               ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
               ((real_pow:real->num->real)
                ((real_pow:real->num->real) (x:real) (a:num))
               ((n:num) - 1))) sums
          (suminf:(num->real)->real)
          (\(n:num).
               (real_mul:real->real->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)((n:num) + 1))
               ((real_of_num:num->real)((a:num) * ((n:num) + 1) +
                                        (b:num))))
               ((real_pow:real->num->real)
                ((real_pow:real->num->real) (x:real) (a:num))
               (n:num)))
          ==> ((\(x:real).
                    (real_mul:real->real->real)
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_mul:real->real->real)
                         ((real_inv:real->real)
                         ((real_of_num:num->real)
                         ((a:num) * (n:num) +
                          (b:num))))
                         ((real_pow:real->num->real)
                          ((real_pow:real->num->real) (x:real) (a:num))
                         (n:num))))
                    ((real_pow:real->num->real) (x:real) (b:num))) diffl
               (real_add:real->real->real)
               ((real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_mul:real->real->real)
                      ((real_div:real->real->real)
                       ((real_of_num:num->real)
                       ((SUC:num->num) (n:num)))
                      ((real_of_num:num->real)
                      ((a:num) * (SUC:num->num) (n:num) +
                       (b:num))))
                      ((real_pow:real->num->real)
                       ((real_pow:real->num->real) (x:real) (a:num))
                      (n:num))))
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(a:num))
                ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
               ((real_pow:real->num->real) (x:real) (b:num)))
               ((real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(b:num))
                ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
               ((suminf:(num->real)->real)
               (\(n:num).
                    (real_mul:real->real->real)
                    ((real_inv:real->real)
                    ((real_of_num:num->real)
                    ((a:num) * (n:num) +
                     (b:num))))
                    ((real_pow:real->num->real)
                     ((real_pow:real->num->real) (x:real) (a:num))
                    (n:num))))))
              (x:real)
          ==> ((\(x:real).
                    (suminf:(num->real)->real)
                    (\(n:num).
                         (real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         ((a:num) * (n:num) + (b:num)))
                         ((real_of_num:num->real)
                         ((a:num) * (n:num) +
                          (b:num))))) diffl
               (real_div:real->real->real)
               ((real_pow:real->num->real) (x:real) ((b:num) - 1))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) (x:real) (a:num))))
              (x:real) [177]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD1]),5,4,3,11,13,64,176;
          (\(n:num).
               (real_mul:real->real->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(n:num))
               ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
               ((real_pow:real->num->real)
                ((real_pow:real->num->real) (x:real) (a:num))
               ((n:num) - 1))) sums
          (suminf:(num->real)->real)
          (\(n:num).
               (real_mul:real->real->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)((n:num) + 1))
               ((real_of_num:num->real)((a:num) * ((n:num) + 1) +
                                        (b:num))))
               ((real_pow:real->num->real)
                ((real_pow:real->num->real) (x:real) (a:num))
               (((n:num) + 1) - 1)))
          ==> ((\(x:real).
                    (real_mul:real->real->real)
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_mul:real->real->real)
                         ((real_inv:real->real)
                         ((real_of_num:num->real)
                         ((a:num) * (n:num) +
                          (b:num))))
                         ((real_pow:real->num->real)
                          ((real_pow:real->num->real) (x:real) (a:num))
                         (n:num))))
                    ((real_pow:real->num->real) (x:real) (b:num))) diffl
               (real_add:real->real->real)
               ((real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_mul:real->real->real)
                      ((real_div:real->real->real)
                       ((real_of_num:num->real)
                       ((SUC:num->num) (n:num)))
                      ((real_of_num:num->real)
                      ((a:num) * (SUC:num->num) (n:num) +
                       (b:num))))
                      ((real_pow:real->num->real)
                       ((real_pow:real->num->real) (x:real) (a:num))
                      (n:num))))
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(a:num))
                ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
               ((real_pow:real->num->real) (x:real) (b:num)))
               ((real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(b:num))
                ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
               ((suminf:(num->real)->real)
               (\(n:num).
                    (real_mul:real->real->real)
                    ((real_inv:real->real)
                    ((real_of_num:num->real)
                    ((a:num) * (n:num) +
                     (b:num))))
                    ((real_pow:real->num->real)
                     ((real_pow:real->num->real) (x:real) (a:num))
                    (n:num))))))
              (x:real)
          ==> ((\(x:real).
                    (suminf:(num->real)->real)
                    (\(n:num).
                         (real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         ((a:num) * (n:num) + (b:num)))
                         ((real_of_num:num->real)
                         ((a:num) * (n:num) +
                          (b:num))))) diffl
               (real_div:real->real->real)
               ((real_pow:real->num->real) (x:real) ((b:num) - 1))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) (x:real) (a:num))))
              (x:real) [178]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_SUB]),5,4,3,11,13,64,177;
          (\(_133028:num).
               (real_mul:real->real->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(_133028:num))
               ((real_of_num:num->real)((a:num) * (_133028:num) +
                                        (b:num))))
               ((real_pow:real->num->real)
                ((real_pow:real->num->real) (x:real) (a:num))
               ((_133028:num) - 1))) sums
          (suminf:(num->real)->real)
          (\(n:num).
               (real_mul:real->real->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)((n:num) + 1))
               ((real_of_num:num->real)((a:num) * ((n:num) + 1) +
                                        (b:num))))
               ((real_pow:real->num->real)
                ((real_pow:real->num->real) (x:real) (a:num))
               (((n:num) + 1) - 1)))
          ==> ((\(x:real).
                    (real_mul:real->real->real)
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_mul:real->real->real)
                         ((real_inv:real->real)
                         ((real_of_num:num->real)
                         ((a:num) * (n:num) +
                          (b:num))))
                         ((real_pow:real->num->real)
                          ((real_pow:real->num->real) (x:real) (a:num))
                         (n:num))))
                    ((real_pow:real->num->real) (x:real) (b:num))) diffl
               (real_add:real->real->real)
               ((real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_mul:real->real->real)
                      ((real_div:real->real->real)
                       ((real_of_num:num->real)
                       ((SUC:num->num) (n:num)))
                      ((real_of_num:num->real)
                      ((a:num) * (SUC:num->num) (n:num) +
                       (b:num))))
                      ((real_pow:real->num->real)
                       ((real_pow:real->num->real) (x:real) (a:num))
                      (n:num))))
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(a:num))
                ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
               ((real_pow:real->num->real) (x:real) (b:num)))
               ((real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(b:num))
                ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
               ((suminf:(num->real)->real)
               (\(n:num).
                    (real_mul:real->real->real)
                    ((real_inv:real->real)
                    ((real_of_num:num->real)
                    ((a:num) * (n:num) +
                     (b:num))))
                    ((real_pow:real->num->real)
                     ((real_pow:real->num->real) (x:real) (a:num))
                    (n:num))))))
              (x:real)
          ==> ((\(x:real).
                    (suminf:(num->real)->real)
                    (\(n:num).
                         (real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         ((a:num) * (n:num) + (b:num)))
                         ((real_of_num:num->real)
                         ((a:num) * (n:num) +
                          (b:num))))) diffl
               (real_div:real->real->real)
               ((real_pow:real->num->real) (x:real) ((b:num) - 1))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) (x:real) (a:num))))
              (x:real) [179]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (CONV_TAC (LAND_CONV (ONCE_DEPTH_CONV (ALPHA_CONV (parse_term "n:num"))))),5,4,3,11,13,64,178;
          (\(_133028:num).
               (real_mul:real->real->real)
               ((real_mul:real->real->real)
                ((real_of_num:num->real)(_133028:num))
               ((real_inv:real->real)
               ((real_of_num:num->real)((a:num) * (_133028:num) +
                                        (b:num)))))
               ((real_pow:real->num->real)
                ((real_pow:real->num->real) (x:real) (a:num))
               ((_133028:num) - 1))) sums
          (suminf:(num->real)->real)
          (\(n:num).
               (real_mul:real->real->real)
               ((real_mul:real->real->real)
                ((real_of_num:num->real)((n:num) + 1))
               ((real_inv:real->real)
               ((real_of_num:num->real)((a:num) * ((n:num) + 1) +
                                        (b:num)))))
               ((real_pow:real->num->real)
                ((real_pow:real->num->real) (x:real) (a:num))
               (((n:num) + 1) - 1)))
          ==> ((\(x:real).
                    (real_mul:real->real->real)
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_mul:real->real->real)
                         ((real_inv:real->real)
                         ((real_of_num:num->real)
                         ((a:num) * (n:num) +
                          (b:num))))
                         ((real_pow:real->num->real)
                          ((real_pow:real->num->real) (x:real) (a:num))
                         (n:num))))
                    ((real_pow:real->num->real) (x:real) (b:num))) diffl
               (real_add:real->real->real)
               ((real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_mul:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)
                       ((SUC:num->num) (n:num)))
                      ((real_inv:real->real)
                      ((real_of_num:num->real)
                      ((a:num) * (SUC:num->num) (n:num) +
                       (b:num)))))
                      ((real_pow:real->num->real)
                       ((real_pow:real->num->real) (x:real) (a:num))
                      (n:num))))
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(a:num))
                ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
               ((real_pow:real->num->real) (x:real) (b:num)))
               ((real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(b:num))
                ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
               ((suminf:(num->real)->real)
               (\(n:num).
                    (real_mul:real->real->real)
                    ((real_inv:real->real)
                    ((real_of_num:num->real)
                    ((a:num) * (n:num) +
                     (b:num))))
                    ((real_pow:real->num->real)
                     ((real_pow:real->num->real) (x:real) (a:num))
                    (n:num))))))
              (x:real)
          ==> ((\(x:real).
                    (suminf:(num->real)->real)
                    (\(n:num).
                         (real_mul:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         ((a:num) * (n:num) + (b:num)))
                         ((real_inv:real->real)
                         ((real_of_num:num->real)
                         ((a:num) * (n:num) +
                          (b:num)))))) diffl
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) ((b:num) - 1))
               ((real_inv:real->real)
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) (x:real) (a:num)))))
              (x:real) [180]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM real_div]),5,4,3,11,13,64,179;
          (\(_133028:num).
               (real_mul:real->real->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(_133028:num))
               ((real_of_num:num->real)((a:num) * (_133028:num) +
                                        (b:num))))
               ((real_pow:real->num->real)
                ((real_pow:real->num->real) (x:real) (a:num))
               ((_133028:num) - 1))) sums
          (real_add:real->real->real)
          ((real_mul:real->real->real)
           ((real_div:real->real->real) ((real_of_num:num->real)0)
           ((real_of_num:num->real)((a:num) * 0 + (b:num))))
          ((real_pow:real->num->real)
           ((real_pow:real->num->real) (x:real) (a:num))
          (0 - 1)))
          ((suminf:(num->real)->real)
          (\(n:num).
               (real_mul:real->real->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)((n:num) + 1))
               ((real_of_num:num->real)((a:num) * ((n:num) + 1) +
                                        (b:num))))
               ((real_pow:real->num->real)
                ((real_pow:real->num->real) (x:real) (a:num))
               (((n:num) + 1) - 1))))
          ==> ((\(x:real).
                    (real_mul:real->real->real)
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_mul:real->real->real)
                         ((real_inv:real->real)
                         ((real_of_num:num->real)
                         ((a:num) * (n:num) +
                          (b:num))))
                         ((real_pow:real->num->real)
                          ((real_pow:real->num->real) (x:real) (a:num))
                         (n:num))))
                    ((real_pow:real->num->real) (x:real) (b:num))) diffl
               (real_add:real->real->real)
               ((real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_mul:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)
                       ((SUC:num->num) (n:num)))
                      ((real_inv:real->real)
                      ((real_of_num:num->real)
                      ((a:num) * (SUC:num->num) (n:num) +
                       (b:num)))))
                      ((real_pow:real->num->real)
                       ((real_pow:real->num->real) (x:real) (a:num))
                      (n:num))))
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(a:num))
                ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
               ((real_pow:real->num->real) (x:real) (b:num)))
               ((real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(b:num))
                ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
               ((suminf:(num->real)->real)
               (\(n:num).
                    (real_mul:real->real->real)
                    ((real_inv:real->real)
                    ((real_of_num:num->real)
                    ((a:num) * (n:num) +
                     (b:num))))
                    ((real_pow:real->num->real)
                     ((real_pow:real->num->real) (x:real) (a:num))
                    (n:num))))))
              (x:real)
          ==> ((\(x:real).
                    (suminf:(num->real)->real)
                    (\(n:num).
                         (real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         ((a:num) * (n:num) + (b:num)))
                         ((real_of_num:num->real)
                         ((a:num) * (n:num) +
                          (b:num))))) diffl
               (real_div:real->real->real)
               ((real_pow:real->num->real) (x:real) ((b:num) - 1))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) (x:real) (a:num))))
              (x:real) [181]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_LID]),5,4,3,11,13,64,180;
          (\(_133028:num).
               (real_mul:real->real->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(_133028:num))
               ((real_of_num:num->real)((a:num) * (_133028:num) +
                                        (b:num))))
               ((real_pow:real->num->real)
                ((real_pow:real->num->real) (x:real) (a:num))
               ((_133028:num) - 1))) sums
          (real_add:real->real->real)
          ((psum:num#num->(num->real)->real) (0,1)
          (\(_133028:num).
               (real_mul:real->real->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(_133028:num))
               ((real_of_num:num->real)((a:num) * (_133028:num) +
                                        (b:num))))
               ((real_pow:real->num->real)
                ((real_pow:real->num->real) (x:real) (a:num))
               ((_133028:num) - 1))))
          ((suminf:(num->real)->real)
          (\(n:num).
               (real_mul:real->real->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)((n:num) + 1))
               ((real_of_num:num->real)((a:num) * ((n:num) + 1) +
                                        (b:num))))
               ((real_pow:real->num->real)
                ((real_pow:real->num->real) (x:real) (a:num))
               (((n:num) + 1) - 1))))
          ==> ((\(x:real).
                    (real_mul:real->real->real)
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_mul:real->real->real)
                         ((real_inv:real->real)
                         ((real_of_num:num->real)
                         ((a:num) * (n:num) +
                          (b:num))))
                         ((real_pow:real->num->real)
                          ((real_pow:real->num->real) (x:real) (a:num))
                         (n:num))))
                    ((real_pow:real->num->real) (x:real) (b:num))) diffl
               (real_add:real->real->real)
               ((real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_mul:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)
                       ((SUC:num->num) (n:num)))
                      ((real_inv:real->real)
                      ((real_of_num:num->real)
                      ((a:num) * (SUC:num->num) (n:num) +
                       (b:num)))))
                      ((real_pow:real->num->real)
                       ((real_pow:real->num->real) (x:real) (a:num))
                      (n:num))))
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(a:num))
                ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
               ((real_pow:real->num->real) (x:real) (b:num)))
               ((real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(b:num))
                ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
               ((suminf:(num->real)->real)
               (\(n:num).
                    (real_mul:real->real->real)
                    ((real_inv:real->real)
                    ((real_of_num:num->real)
                    ((a:num) * (n:num) +
                     (b:num))))
                    ((real_pow:real->num->real)
                     ((real_pow:real->num->real) (x:real) (a:num))
                    (n:num))))))
              (x:real)
          ==> ((\(x:real).
                    (suminf:(num->real)->real)
                    (\(n:num).
                         (real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         ((a:num) * (n:num) + (b:num)))
                         ((real_of_num:num->real)
                         ((a:num) * (n:num) +
                          (b:num))))) diffl
               (real_div:real->real->real)
               ((real_pow:real->num->real) (x:real) ((b:num) - 1))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) (x:real) (a:num))))
              (x:real) [182]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUM_1]),5,4,3,11,13,64,181;
          ((\(x:real).
                (real_mul:real->real->real)
                ((suminf:(num->real)->real)
                (\(n:num).
                     (real_mul:real->real->real)
                     ((real_inv:real->real)
                     ((real_of_num:num->real)
                     ((a:num) * (n:num) +
                      (b:num))))
                     ((real_pow:real->num->real)
                      ((real_pow:real->num->real) (x:real) (a:num))
                     (n:num))))
                ((real_pow:real->num->real) (x:real) (b:num))) diffl
           (real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_mul:real->real->real)
             ((suminf:(num->real)->real)
             (\(n:num).
                  (real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)((SUC:num->num) (n:num)))
                  ((real_inv:real->real)
                  ((real_of_num:num->real)((a:num) *
                                          (SUC:num->num) (n:num) +
                                          (b:num)))))
                  ((real_pow:real->num->real)
                   ((real_pow:real->num->real) (x:real) (a:num))
                  (n:num))))
            ((real_mul:real->real->real)
             ((real_of_num:num->real)(a:num))
            ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
           ((real_pow:real->num->real) (x:real) (b:num)))
           ((real_mul:real->real->real)
            ((real_mul:real->real->real)
             ((real_of_num:num->real)(b:num))
            ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
           ((suminf:(num->real)->real)
           (\(n:num).
                (real_mul:real->real->real)
                ((real_inv:real->real)
                ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
                ((real_pow:real->num->real)
                 ((real_pow:real->num->real) (x:real) (a:num))
                (n:num))))))
          (x:real)
          ==> ((\(x:real).
                    (suminf:(num->real)->real)
                    (\(n:num).
                         (real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         ((a:num) * (n:num) + (b:num)))
                         ((real_of_num:num->real)
                         ((a:num) * (n:num) +
                          (b:num))))) diffl
               (real_div:real->real->real)
               ((real_pow:real->num->real) (x:real) ((b:num) - 1))
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real) (x:real) (a:num))))
              (x:real) [183] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o)
     ((o) MP_TAC
        (MATCH_MP
           (SPECL [parse_term "f:num->real"; parse_term "1"] SER_OFFSET_REV)))
     (REWRITE_RULE [ADD1]))),5,4,3,11,13,64,182;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,11,13,64,183;
        ((\(x:real).
              (real_mul:real->real->real)
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_mul:real->real->real)
                   ((real_inv:real->real)
                   ((real_of_num:num->real)
                   ((a:num) * (n:num) +
                    (b:num))))
                   ((real_pow:real->num->real)
                    ((real_pow:real->num->real) (x:real) (a:num))
                   (n:num))))
              ((real_pow:real->num->real) (x:real) (b:num))) diffl
         (real_add:real->real->real)
         ((real_mul:real->real->real)
          ((real_mul:real->real->real)
           ((suminf:(num->real)->real)
           (\(n:num).
                (real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)((SUC:num->num) (n:num)))
                ((real_inv:real->real)
                ((real_of_num:num->real)((a:num) *
                                        (SUC:num->num) (n:num) +
                                        (b:num)))))
                ((real_pow:real->num->real)
                 ((real_pow:real->num->real) (x:real) (a:num))
                (n:num))))
          ((real_mul:real->real->real) ((real_of_num:num->real)(a:num))
          ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
         ((real_pow:real->num->real) (x:real) (b:num)))
         ((real_mul:real->real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)(b:num))
          ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
         ((suminf:(num->real)->real)
         (\(n:num).
              (real_mul:real->real->real)
              ((real_inv:real->real)
              ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))
              ((real_pow:real->num->real)
               ((real_pow:real->num->real) (x:real) (a:num))
              (n:num))))))
        (x:real)
        ==> ((\(x:real).
                  (suminf:(num->real)->real)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (x:real)
                       ((a:num) * (n:num) + (b:num)))
                       ((real_of_num:num->real)
                       ((a:num) * (n:num) +
                        (b:num))))) diffl
             (real_div:real->real->real)
             ((real_pow:real->num->real) (x:real) ((b:num) - 1))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             ((real_pow:real->num->real) (x:real) (a:num))))
            (x:real) [184] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "summable (\\n. &(SUC n) / &(a * SUC n + b) * (x pow a) pow (SUC n - 1))")
  ASSUME_TAC),5,4,3,11,13,62,63;
        ((\(x:real).
              (real_mul:real->real->real)
              ((\(x:real).
                    (suminf:(num->real)->real)
                    (\(n:num).
                         (real_mul:real->real->real)
                         ((real_inv:real->real)
                         ((real_of_num:num->real)
                         ((a:num) * (n:num) +
                          (b:num))))
                         ((real_pow:real->num->real)
                          ((real_pow:real->num->real) (x:real) (a:num))
                         (n:num))))
              (x:real))
              ((\(x:real). (real_pow:real->num->real) (x:real) (b:num))
              (x:real))) diffl
         (real_add:real->real->real)
         ((real_mul:real->real->real)
          ((real_mul:real->real->real)
           ((suminf:(num->real)->real)
           (\(n:num).
                (real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)((SUC:num->num) (n:num)))
                ((real_inv:real->real)
                ((real_of_num:num->real)((a:num) *
                                        (SUC:num->num) (n:num) +
                                        (b:num)))))
                ((real_pow:real->num->real)
                 ((real_pow:real->num->real) (x:real) (a:num))
                (n:num))))
          ((real_mul:real->real->real) ((real_of_num:num->real)(a:num))
          ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
         ((\(x:real). (real_pow:real->num->real) (x:real) (b:num))
         (x:real)))
         ((real_mul:real->real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)(b:num))
          ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
         ((\(x:real).
               (suminf:(num->real)->real)
               (\(n:num).
                    (real_mul:real->real->real)
                    ((real_inv:real->real)
                    ((real_of_num:num->real)
                    ((a:num) * (n:num) +
                     (b:num))))
                    ((real_pow:real->num->real)
                     ((real_pow:real->num->real) (x:real) (a:num))
                    (n:num))))
         (x:real))))
        (x:real)
        ==> ((\(x:real).
                  (suminf:(num->real)->real)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (x:real)
                       ((a:num) * (n:num) + (b:num)))
                       ((real_of_num:num->real)
                       ((a:num) * (n:num) +
                        (b:num))))) diffl
             (real_div:real->real->real)
             ((real_pow:real->num->real) (x:real) ((b:num) - 1))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             ((real_pow:real->num->real) (x:real) (a:num))))
            (x:real) [185]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),5,4,3,11,13,184;
        ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_mul:real->real->real)
                   ((real_inv:real->real)
                   ((real_of_num:num->real)
                   ((a:num) * (n:num) +
                    (b:num))))
                   ((real_pow:real->num->real)
                    ((real_pow:real->num->real) (x:real) (a:num))
                   (n:num)))) diffl
         (real_mul:real->real->real)
         ((suminf:(num->real)->real)
         (\(n:num).
              (real_mul:real->real->real)
              ((real_mul:real->real->real)
               ((real_of_num:num->real)((SUC:num->num) (n:num)))
              ((real_inv:real->real)
              ((real_of_num:num->real)((a:num) * (SUC:num->num) (n:num) +
                                       (b:num)))))
              ((real_pow:real->num->real)
               ((real_pow:real->num->real) (x:real) (a:num))
              (n:num))))
         ((real_mul:real->real->real) ((real_of_num:num->real)(a:num))
         ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
        (x:real) /\
        ((\(x:real). (real_pow:real->num->real) (x:real) (b:num)) diffl
         (real_mul:real->real->real) ((real_of_num:num->real)(b:num))
         ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
        (x:real)
        ==> ((\(x:real).
                  (suminf:(num->real)->real)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (x:real)
                       ((a:num) * (n:num) + (b:num)))
                       ((real_of_num:num->real)
                       ((a:num) * (n:num) +
                        (b:num))))) diffl
             (real_div:real->real->real)
             ((real_pow:real->num->real) (x:real) ((b:num) - 1))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             ((real_pow:real->num->real) (x:real) (a:num))))
            (x:real) [186]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIFF_MUL))),5,4,3,11,13,185;
        ((\(x:real). (real_pow:real->num->real) (x:real) (b:num)) diffl
         (real_mul:real->real->real) ((real_of_num:num->real)(b:num))
         ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
        (x:real)
        ==> ((\(x:real).
                  (suminf:(num->real)->real)
                  (\(n:num).
                       (real_mul:real->real->real)
                       ((real_inv:real->real)
                       ((real_of_num:num->real)
                       ((a:num) * (n:num) +
                        (b:num))))
                       ((real_pow:real->num->real)
                        ((real_pow:real->num->real) (x:real) (a:num))
                       (n:num)))) diffl
             (real_mul:real->real->real)
             ((suminf:(num->real)->real)
             (\(n:num).
                  (real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)((SUC:num->num) (n:num)))
                  ((real_inv:real->real)
                  ((real_of_num:num->real)
                  ((a:num) * (SUC:num->num) (n:num) +
                   (b:num)))))
                  ((real_pow:real->num->real)
                   ((real_pow:real->num->real) (x:real) (a:num))
                  (n:num))))
             ((real_mul:real->real->real)
              ((real_of_num:num->real)(a:num))
             ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
            (x:real)
        ==> ((\(x:real).
                  (suminf:(num->real)->real)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (x:real)
                       ((a:num) * (n:num) + (b:num)))
                       ((real_of_num:num->real)
                       ((a:num) * (n:num) +
                        (b:num))))) diffl
             (real_div:real->real->real)
             ((real_pow:real->num->real) (x:real) ((b:num) - 1))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             ((real_pow:real->num->real) (x:real) (a:num))))
            (x:real) [187]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "a ==> b ==> c <=> b /\\ a ==> c")]),5,4,3,11,13,186;
        ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_mul:real->real->real)
                   ((real_inv:real->real)
                   ((real_of_num:num->real)
                   ((a:num) * (n:num) +
                    (b:num))))
                   ((real_pow:real->num->real)
                    ((real_pow:real->num->real) (x:real) (a:num))
                   (n:num)))) diffl
         (real_mul:real->real->real)
         ((suminf:(num->real)->real)
         (\(n:num).
              (real_mul:real->real->real)
              ((real_mul:real->real->real)
               ((real_of_num:num->real)((SUC:num->num) (n:num)))
              ((real_inv:real->real)
              ((real_of_num:num->real)((a:num) * (SUC:num->num) (n:num) +
                                       (b:num)))))
              ((real_pow:real->num->real)
               ((real_pow:real->num->real) (x:real) (a:num))
              (n:num))))
         ((real_mul:real->real->real) ((real_of_num:num->real)(a:num))
         ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
        (x:real)
        ==> ((\(x:real).
                  (suminf:(num->real)->real)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (x:real)
                       ((a:num) * (n:num) + (b:num)))
                       ((real_of_num:num->real)
                       ((a:num) * (n:num) +
                        (b:num))))) diffl
             (real_div:real->real->real)
             ((real_pow:real->num->real) (x:real) ((b:num) - 1))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             ((real_pow:real->num->real) (x:real) (a:num))))
            (x:real) [188]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "b:num"; parse_term "x:real"] DIFF_POW)),5,4,3,11,13,187;
        ((\(x:real).
              (\(x:real).
                   (suminf:(num->real)->real)
                   (\(n:num).
                        (real_mul:real->real->real)
                        ((real_inv:real->real)
                        ((real_of_num:num->real)
                        ((a:num) * (n:num) +
                         (b:num))))
                        ((real_pow:real->num->real) (x:real) (n:num))))
              ((real_pow:real->num->real) (x:real) (a:num))) diffl
         (real_mul:real->real->real)
         ((suminf:(num->real)->real)
         (\(n:num).
              (real_mul:real->real->real)
              ((real_mul:real->real->real)
               ((real_of_num:num->real)((SUC:num->num) (n:num)))
              ((real_inv:real->real)
              ((real_of_num:num->real)((a:num) * (SUC:num->num) (n:num) +
                                       (b:num)))))
              ((real_pow:real->num->real)
               ((real_pow:real->num->real) (x:real) (a:num))
              (n:num))))
         ((real_mul:real->real->real) ((real_of_num:num->real)(a:num))
         ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
        (x:real)
        ==> ((\(x:real).
                  (suminf:(num->real)->real)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (x:real)
                       ((a:num) * (n:num) + (b:num)))
                       ((real_of_num:num->real)
                       ((a:num) * (n:num) +
                        (b:num))))) diffl
             (real_div:real->real->real)
             ((real_pow:real->num->real) (x:real) ((b:num) - 1))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             ((real_pow:real->num->real) (x:real) (a:num))))
            (x:real) [189]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),5,4,3,11,13,188;
        ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_mul:real->real->real)
                   ((real_inv:real->real)
                   ((real_of_num:num->real)
                   ((a:num) * (n:num) +
                    (b:num))))
                   ((real_pow:real->num->real) (x:real) (n:num)))) diffl
         (suminf:(num->real)->real)
         (\(n:num).
              (real_mul:real->real->real)
              ((real_mul:real->real->real)
               ((real_of_num:num->real)((SUC:num->num) (n:num)))
              ((real_inv:real->real)
              ((real_of_num:num->real)((a:num) * (SUC:num->num) (n:num) +
                                       (b:num)))))
              ((real_pow:real->num->real)
               ((real_pow:real->num->real) (x:real) (a:num))
              (n:num))))
        ((real_pow:real->num->real) (x:real) (a:num)) /\
        ((\(x:real). (real_pow:real->num->real) (x:real) (a:num)) diffl
         (real_mul:real->real->real) ((real_of_num:num->real)(a:num))
         ((real_pow:real->num->real) (x:real) ((a:num) - 1)))
        (x:real)
        ==> ((\(x:real).
                  (suminf:(num->real)->real)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (x:real)
                       ((a:num) * (n:num) + (b:num)))
                       ((real_of_num:num->real)
                       ((a:num) * (n:num) +
                        (b:num))))) diffl
             (real_div:real->real->real)
             ((real_pow:real->num->real) (x:real) ((b:num) - 1))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             ((real_pow:real->num->real) (x:real) (a:num))))
            (x:real) [190]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIFF_CHAIN))),5,4,3,11,13,189;
        ((\(x:real). (real_pow:real->num->real) (x:real) (a:num)) diffl
         (real_mul:real->real->real) ((real_of_num:num->real)(a:num))
         ((real_pow:real->num->real) (x:real) ((a:num) - 1)))
        (x:real)
        ==> ((\(x:real).
                  (suminf:(num->real)->real)
                  (\(n:num).
                       (real_mul:real->real->real)
                       ((real_inv:real->real)
                       ((real_of_num:num->real)
                       ((a:num) * (n:num) +
                        (b:num))))
                       ((real_pow:real->num->real) (x:real) (n:num)))) diffl
             (suminf:(num->real)->real)
             (\(n:num).
                  (real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)((SUC:num->num) (n:num)))
                  ((real_inv:real->real)
                  ((real_of_num:num->real)
                  ((a:num) * (SUC:num->num) (n:num) +
                   (b:num)))))
                  ((real_pow:real->num->real)
                   ((real_pow:real->num->real) (x:real) (a:num))
                  (n:num))))
            ((real_pow:real->num->real) (x:real) (a:num))
        ==> ((\(x:real).
                  (suminf:(num->real)->real)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (x:real)
                       ((a:num) * (n:num) + (b:num)))
                       ((real_of_num:num->real)
                       ((a:num) * (n:num) +
                        (b:num))))) diffl
             (real_div:real->real->real)
             ((real_pow:real->num->real) (x:real) ((b:num) - 1))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             ((real_pow:real->num->real) (x:real) (a:num))))
            (x:real) [191]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "a ==> b ==> c <=> b /\\ a ==> c")]),5,4,3,11,13,190;
        ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_mul:real->real->real)
                   ((real_inv:real->real)
                   ((real_of_num:num->real)
                   ((a:num) * (n:num) +
                    (b:num))))
                   ((real_pow:real->num->real) (x:real) (n:num)))) diffl
         (suminf:(num->real)->real)
         (\(n:num).
              (real_mul:real->real->real)
              ((real_mul:real->real->real)
               ((real_of_num:num->real)((SUC:num->num) (n:num)))
              ((real_inv:real->real)
              ((real_of_num:num->real)((a:num) * (SUC:num->num) (n:num) +
                                       (b:num)))))
              ((real_pow:real->num->real)
               ((real_pow:real->num->real) (x:real) (a:num))
              (n:num))))
        ((real_pow:real->num->real) (x:real) (a:num))
        ==> ((\(x:real).
                  (suminf:(num->real)->real)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (x:real)
                       ((a:num) * (n:num) + (b:num)))
                       ((real_of_num:num->real)
                       ((a:num) * (n:num) +
                        (b:num))))) diffl
             (real_div:real->real->real)
             ((real_pow:real->num->real) (x:real) ((b:num) - 1))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             ((real_pow:real->num->real) (x:real) (a:num))))
            (x:real) [192]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "a:num"; parse_term "x:real"] DIFF_POW)),5,4,3,11,13,191;
        ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_mul:real->real->real)
                   ((real_inv:real->real)
                   ((real_of_num:num->real)
                   ((a:num) * (n:num) +
                    (b:num))))
                   ((real_pow:real->num->real) (x:real) (n:num)))) diffl
         (suminf:(num->real)->real)
         (\(n:num).
              (real_mul:real->real->real)
              ((diffs:(num->real)->num->real)
               (\(n:num).
                    (real_inv:real->real)
                    ((real_of_num:num->real)
                    ((a:num) * (n:num) +
                     (b:num))))
              (n:num))
              ((real_pow:real->num->real)
               ((real_pow:real->num->real) (x:real) (a:num))
              (n:num))))
        ((real_pow:real->num->real) (x:real) (a:num))
        ==> ((\(x:real).
                  (suminf:(num->real)->real)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (x:real)
                       ((a:num) * (n:num) + (b:num)))
                       ((real_of_num:num->real)
                       ((a:num) * (n:num) +
                        (b:num))))) diffl
             (real_div:real->real->real)
             ((real_pow:real->num->real) (x:real) ((b:num) - 1))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             ((real_pow:real->num->real) (x:real) (a:num))))
            (x:real) [193]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [diffs]),5,4,3,11,13,192;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "((\\x. suminf (\\n. inv(&(a * n + b)) * x pow n)) diffl\n     (suminf (\\n. diffs (\\n. inv(&(a * n + b))) n * (x pow a) pow n)))(x pow a)")
  MP_TAC),5,4,3,11,13,43,193;
      ((real_lt:real->real->bool)
       ((real_abs:real->real)
       ((real_pow:real->num->real) (x:real) (a:num)))
       ((real_of_num:num->real)1)
       ==> (\(n:num).
                (real_pow:real->num->real)
                ((real_pow:real->num->real) (x:real) (a:num))
                (n:num)) sums
           (real_inv:real->real)
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
           ((real_pow:real->num->real) (x:real) (a:num))))
      ==> ((\(x:real).
                (suminf:(num->real)->real)
                (\(n:num).
                     (real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     ((a:num) * (n:num) + (b:num)))
                     ((real_of_num:num->real)
                     ((a:num) * (n:num) +
                      (b:num))))) diffl
           (real_div:real->real->real)
           ((real_pow:real->num->real) (x:real) ((b:num) - 1))
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
           ((real_pow:real->num->real) (x:real) (a:num))))
          (x:real) [194]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,11,12;
      ((\(x:real).
            (suminf:(num->real)->real)
            (\(n:num).
                 (real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real)
                 ((a:num) * (n:num) + (b:num)))
                 ((real_of_num:num->real)((a:num) * (n:num) + (b:num))))) diffl
       (real_div:real->real->real)
       ((real_pow:real->num->real) (x:real) ((b:num) - 1))
       ((real_sub:real->real->real) ((real_of_num:num->real)1)
       ((real_pow:real->num->real) (x:real) (a:num))))
      (x:real) [195]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "x pow a") GP)),5,4,3,11,194;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),5,4,3,11,195;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "abs(x pow a) < &1") ASSUME_TAC),5,4,3,9,10;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let POLYLOG_THM = Miz3_inline.prove
 (`(\n. inv(&16 pow n) * (&4 / &(8 * n + 1) -
                          &2 / &(8 * n + 4) -
                          &1 / &(8 * n + 5) -
                          &1 / &(8 * n + 6)))
   sums pi`,
  ("@binding:Examples/polylog.ml:427:4:POLYLOG_THM:0", {miz|(\(n:num).
     (real_mul:real->real->real)
     ((real_inv:real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)16) (n:num)))
     ((real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_div:real->real->real) ((real_of_num:num->real)4)
        ((real_of_num:num->real)(8 * (n:num) + 1)))
       ((real_div:real->real->real) ((real_of_num:num->real)2)
       ((real_of_num:num->real)(8 * (n:num) + 4))))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)(8 * (n:num) + 5))))
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)(8 * (n:num) + 6))))) sums
(pi:real) [1]
proof
  !(x:real).
      (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
      ((real_of_num:num->real)1)
      ==> ((\(x:real).
                (suminf:(num->real)->real)
                (\(n:num).
                     (real_sub:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)4)
                       ((real_mul:real->real->real)
                        ((sqrt:real->real) ((real_of_num:num->real)2))
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real) (x:real)
                        (8 * (n:num) + 1))
                       ((real_of_num:num->real)(8 * (n:num) + 1)))))
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)8)
                      ((real_div:real->real->real)
                       ((real_pow:real->num->real) (x:real)
                       (8 * (n:num) + 4))
                      ((real_of_num:num->real)(8 * (n:num) + 4)))))
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 5))
                     ((real_of_num:num->real)(8 * (n:num) + 5))))))
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)8)
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 6))
                     ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
           (real_div:real->real->real)
           ((real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_sub:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
             ((real_mul:real->real->real) ((real_of_num:num->real)8)
             ((real_pow:real->num->real) (x:real) 3)))
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((real_mul:real->real->real)
             ((sqrt:real->real) ((real_of_num:num->real)2))
            ((real_pow:real->num->real) (x:real) 4))))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 5)))
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
           ((real_pow:real->num->real) (x:real) 8)))
          (x:real) [2]
  proof
    let x be real;
    assume (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
           ((real_of_num:num->real)1) [3];
    !(e:real).
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
        ==> (?(d:real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (d:real) /\
                 (!(x':real).
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real) (x':real)
                      ((real_of_num:num->real)0))) /\
                      (real_lt:real->real->bool)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real) (x':real)
                      ((real_of_num:num->real)0)))
                      (d:real)
                      ==> (real_lt:real->real->bool)
                          ((real_abs:real->real)
                          ((real_sub:real->real->real)
                           ((real_sub:real->real->real)
                            ((real_div:real->real->real)
                             ((real_sub:real->real->real)
                              ((suminf:(num->real)->real)
                              (\(n:num).
                                   (real_sub:real->real->real)
                                   ((real_sub:real->real->real)
                                    ((real_sub:real->real->real)
                                     ((real_mul:real->real->real)
                                      ((real_mul:real->real->real)
                                       ((real_of_num:num->real)4)
                                      ((sqrt:real->real)
                                      ((real_of_num:num->real)2)))
                                     ((real_div:real->real->real)
                                      ((real_pow:real->num->real)
                                       ((real_add:real->real->real)
                                        (x:real)
                                       (x':real))
                                      (8 * (n:num) + 1))
                                     ((real_of_num:num->real)
                                     (8 * (n:num) +
                                      1))))
                                    ((real_mul:real->real->real)
                                     ((real_of_num:num->real)8)
                                    ((real_div:real->real->real)
                                     ((real_pow:real->num->real)
                                      ((real_add:real->real->real)
                                       (x:real)
                                      (x':real))
                                     (8 * (n:num) + 4))
                                    ((real_of_num:num->real)
                                    (8 * (n:num) +
                                     4)))))
                                   ((real_mul:real->real->real)
                                    ((real_mul:real->real->real)
                                     ((real_of_num:num->real)4)
                                    ((sqrt:real->real)
                                    ((real_of_num:num->real)2)))
                                   ((real_div:real->real->real)
                                    ((real_pow:real->num->real)
                                     ((real_add:real->real->real)
                                      (x:real)
                                     (x':real))
                                    (8 * (n:num) + 5))
                                   ((real_of_num:num->real)
                                   (8 * (n:num) +
                                    5)))))
                                   ((real_mul:real->real->real)
                                    ((real_of_num:num->real)8)
                                   ((real_div:real->real->real)
                                    ((real_pow:real->num->real)
                                     ((real_add:real->real->real)
                                      (x:real)
                                     (x':real))
                                    (8 * (n:num) + 6))
                                   ((real_of_num:num->real)
                                   (8 * (n:num) +
                                    6))))))
                             ((suminf:(num->real)->real)
                             (\(n:num).
                                  (real_sub:real->real->real)
                                  ((real_sub:real->real->real)
                                   ((real_sub:real->real->real)
                                    ((real_mul:real->real->real)
                                     ((real_mul:real->real->real)
                                      ((real_of_num:num->real)4)
                                     ((sqrt:real->real)
                                     ((real_of_num:num->real)2)))
                                    ((real_div:real->real->real)
                                     ((real_pow:real->num->real)
                                      (x:real)
                                     (8 * (n:num) + 1))
                                    ((real_of_num:num->real)
                                    (8 * (n:num) +
                                     1))))
                                   ((real_mul:real->real->real)
                                    ((real_of_num:num->real)8)
                                   ((real_div:real->real->real)
                                    ((real_pow:real->num->real)
                                     (x:real)
                                    (8 * (n:num) + 4))
                                   ((real_of_num:num->real)
                                   (8 * (n:num) +
                                    4)))))
                                  ((real_mul:real->real->real)
                                   ((real_mul:real->real->real)
                                    ((real_of_num:num->real)4)
                                   ((sqrt:real->real)
                                   ((real_of_num:num->real)2)))
                                  ((real_div:real->real->real)
                                   ((real_pow:real->num->real) (x:real)
                                   (8 * (n:num) + 5))
                                  ((real_of_num:num->real)
                                  (8 * (n:num) +
                                   5)))))
                                  ((real_mul:real->real->real)
                                   ((real_of_num:num->real)8)
                                  ((real_div:real->real->real)
                                   ((real_pow:real->num->real) (x:real)
                                   (8 * (n:num) + 6))
                                  ((real_of_num:num->real)
                                  (8 * (n:num) +
                                   6)))))))
                            (x':real))
                           ((real_div:real->real->real)
                            ((real_sub:real->real->real)
                             ((real_sub:real->real->real)
                              ((real_sub:real->real->real)
                               ((real_sub:real->real->real)
                                ((real_mul:real->real->real)
                                 ((real_mul:real->real->real)
                                  ((real_of_num:num->real)4)
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)2)))
                                ((suminf:(num->real)->real)
                                (\(n:num).
                                     (real_div:real->real->real)
                                     ((real_pow:real->num->real)
                                      ((real_add:real->real->real)
                                       (x:real)
                                      (x':real))
                                     (8 * (n:num) + 1))
                                     ((real_of_num:num->real)
                                     (8 * (n:num) +
                                      1)))))
                               ((real_mul:real->real->real)
                                ((real_of_num:num->real)8)
                               ((suminf:(num->real)->real)
                               (\(n:num).
                                    (real_div:real->real->real)
                                    ((real_pow:real->num->real)
                                     ((real_add:real->real->real)
                                      (x:real)
                                     (x':real))
                                    (8 * (n:num) + 4))
                                    ((real_of_num:num->real)
                                    (8 * (n:num) +
                                     4))))))
                              ((real_mul:real->real->real)
                               ((real_mul:real->real->real)
                                ((real_of_num:num->real)4)
                               ((sqrt:real->real)
                               ((real_of_num:num->real)2)))
                              ((suminf:(num->real)->real)
                              (\(n:num).
                                   (real_div:real->real->real)
                                   ((real_pow:real->num->real)
                                    ((real_add:real->real->real)
                                     (x:real)
                                    (x':real))
                                   (8 * (n:num) + 5))
                                   ((real_of_num:num->real)
                                   (8 * (n:num) +
                                    5))))))
                             ((real_mul:real->real->real)
                              ((real_of_num:num->real)8)
                             ((suminf:(num->real)->real)
                             (\(n:num).
                                  (real_div:real->real->real)
                                  ((real_pow:real->num->real)
                                   ((real_add:real->real->real)
                                    (x:real)
                                   (x':real))
                                  (8 * (n:num) + 6))
                                  ((real_of_num:num->real)
                                  (8 * (n:num) +
                                   6))))))
                            ((real_sub:real->real->real)
                             ((real_sub:real->real->real)
                              ((real_sub:real->real->real)
                               ((real_mul:real->real->real)
                                ((real_mul:real->real->real)
                                 ((real_of_num:num->real)4)
                                ((sqrt:real->real)
                                ((real_of_num:num->real)2)))
                               ((suminf:(num->real)->real)
                               (\(n:num).
                                    (real_div:real->real->real)
                                    ((real_pow:real->num->real)
                                     (x:real)
                                    (8 * (n:num) + 1))
                                    ((real_of_num:num->real)
                                    (8 * (n:num) +
                                     1)))))
                              ((real_mul:real->real->real)
                               ((real_of_num:num->real)8)
                              ((suminf:(num->real)->real)
                              (\(n:num).
                                   (real_div:real->real->real)
                                   ((real_pow:real->num->real) (x:real)
                                   (8 * (n:num) + 4))
                                   ((real_of_num:num->real)
                                   (8 * (n:num) +
                                    4))))))
                             ((real_mul:real->real->real)
                              ((real_mul:real->real->real)
                               ((real_of_num:num->real)4)
                              ((sqrt:real->real)
                              ((real_of_num:num->real)2)))
                             ((suminf:(num->real)->real)
                             (\(n:num).
                                  (real_div:real->real->real)
                                  ((real_pow:real->num->real) (x:real)
                                  (8 * (n:num) + 5))
                                  ((real_of_num:num->real)
                                  (8 * (n:num) +
                                   5))))))
                            ((real_mul:real->real->real)
                             ((real_of_num:num->real)8)
                            ((suminf:(num->real)->real)
                            (\(n:num).
                                 (real_div:real->real->real)
                                 ((real_pow:real->num->real) (x:real)
                                 (8 * (n:num) + 6))
                                 ((real_of_num:num->real)
                                 (8 * (n:num) +
                                  6)))))))
                           (x':real)))
                          ((real_of_num:num->real)0)))
                          (e:real))) [4]
    proof
      let e be real;
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
      ==> (?(d:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (d:real) /\
               (!(x':real).
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (x':real)
                    ((real_of_num:num->real)0))) /\
                    (real_lt:real->real->bool)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (x':real)
                    ((real_of_num:num->real)0)))
                    (d:real)
                    ==> (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_div:real->real->real)
                           ((real_sub:real->real->real)
                            ((suminf:(num->real)->real)
                            (\(n:num).
                                 (real_sub:real->real->real)
                                 ((real_sub:real->real->real)
                                  ((real_sub:real->real->real)
                                   ((real_mul:real->real->real)
                                    ((real_mul:real->real->real)
                                     ((real_of_num:num->real)4)
                                    ((sqrt:real->real)
                                    ((real_of_num:num->real)2)))
                                   ((real_div:real->real->real)
                                    ((real_pow:real->num->real)
                                     ((real_add:real->real->real)
                                      (x:real)
                                     (x':real))
                                    (8 * (n:num) + 1))
                                   ((real_of_num:num->real)
                                   (8 * (n:num) +
                                    1))))
                                  ((real_mul:real->real->real)
                                   ((real_of_num:num->real)8)
                                  ((real_div:real->real->real)
                                   ((real_pow:real->num->real)
                                    ((real_add:real->real->real)
                                     (x:real)
                                    (x':real))
                                   (8 * (n:num) + 4))
                                  ((real_of_num:num->real)
                                  (8 * (n:num) +
                                   4)))))
                                 ((real_mul:real->real->real)
                                  ((real_mul:real->real->real)
                                   ((real_of_num:num->real)4)
                                  ((sqrt:real->real)
                                  ((real_of_num:num->real)2)))
                                 ((real_div:real->real->real)
                                  ((real_pow:real->num->real)
                                   ((real_add:real->real->real)
                                    (x:real)
                                   (x':real))
                                  (8 * (n:num) + 5))
                                 ((real_of_num:num->real)
                                 (8 * (n:num) +
                                  5)))))
                                 ((real_mul:real->real->real)
                                  ((real_of_num:num->real)8)
                                 ((real_div:real->real->real)
                                  ((real_pow:real->num->real)
                                   ((real_add:real->real->real)
                                    (x:real)
                                   (x':real))
                                  (8 * (n:num) + 6))
                                 ((real_of_num:num->real)
                                 (8 * (n:num) +
                                  6))))))
                           ((suminf:(num->real)->real)
                           (\(n:num).
                                (real_sub:real->real->real)
                                ((real_sub:real->real->real)
                                 ((real_sub:real->real->real)
                                  ((real_mul:real->real->real)
                                   ((real_mul:real->real->real)
                                    ((real_of_num:num->real)4)
                                   ((sqrt:real->real)
                                   ((real_of_num:num->real)2)))
                                  ((real_div:real->real->real)
                                   ((real_pow:real->num->real) (x:real)
                                   (8 * (n:num) + 1))
                                  ((real_of_num:num->real)
                                  (8 * (n:num) +
                                   1))))
                                 ((real_mul:real->real->real)
                                  ((real_of_num:num->real)8)
                                 ((real_div:real->real->real)
                                  ((real_pow:real->num->real) (x:real)
                                  (8 * (n:num) + 4))
                                 ((real_of_num:num->real)
                                 (8 * (n:num) +
                                  4)))))
                                ((real_mul:real->real->real)
                                 ((real_mul:real->real->real)
                                  ((real_of_num:num->real)4)
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)2)))
                                ((real_div:real->real->real)
                                 ((real_pow:real->num->real) (x:real)
                                 (8 * (n:num) + 5))
                                ((real_of_num:num->real)
                                (8 * (n:num) +
                                 5)))))
                                ((real_mul:real->real->real)
                                 ((real_of_num:num->real)8)
                                ((real_div:real->real->real)
                                 ((real_pow:real->num->real) (x:real)
                                 (8 * (n:num) + 6))
                                ((real_of_num:num->real)
                                (8 * (n:num) +
                                 6)))))))
                          (x':real))
                         ((real_div:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_sub:real->real->real)
                            ((real_sub:real->real->real)
                             ((real_sub:real->real->real)
                              ((real_mul:real->real->real)
                               ((real_mul:real->real->real)
                                ((real_of_num:num->real)4)
                               ((sqrt:real->real)
                               ((real_of_num:num->real)2)))
                              ((suminf:(num->real)->real)
                              (\(n:num).
                                   (real_div:real->real->real)
                                   ((real_pow:real->num->real)
                                    ((real_add:real->real->real)
                                     (x:real)
                                    (x':real))
                                   (8 * (n:num) + 1))
                                   ((real_of_num:num->real)
                                   (8 * (n:num) +
                                    1)))))
                             ((real_mul:real->real->real)
                              ((real_of_num:num->real)8)
                             ((suminf:(num->real)->real)
                             (\(n:num).
                                  (real_div:real->real->real)
                                  ((real_pow:real->num->real)
                                   ((real_add:real->real->real)
                                    (x:real)
                                   (x':real))
                                  (8 * (n:num) + 4))
                                  ((real_of_num:num->real)
                                  (8 * (n:num) +
                                   4))))))
                            ((real_mul:real->real->real)
                             ((real_mul:real->real->real)
                              ((real_of_num:num->real)4)
                             ((sqrt:real->real)
                             ((real_of_num:num->real)2)))
                            ((suminf:(num->real)->real)
                            (\(n:num).
                                 (real_div:real->real->real)
                                 ((real_pow:real->num->real)
                                  ((real_add:real->real->real) (x:real)
                                  (x':real))
                                 (8 * (n:num) + 5))
                                 ((real_of_num:num->real)
                                 (8 * (n:num) +
                                  5))))))
                           ((real_mul:real->real->real)
                            ((real_of_num:num->real)8)
                           ((suminf:(num->real)->real)
                           (\(n:num).
                                (real_div:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_add:real->real->real) (x:real)
                                 (x':real))
                                (8 * (n:num) + 6))
                                ((real_of_num:num->real)
                                (8 * (n:num) +
                                 6))))))
                          ((real_sub:real->real->real)
                           ((real_sub:real->real->real)
                            ((real_sub:real->real->real)
                             ((real_mul:real->real->real)
                              ((real_mul:real->real->real)
                               ((real_of_num:num->real)4)
                              ((sqrt:real->real)
                              ((real_of_num:num->real)2)))
                             ((suminf:(num->real)->real)
                             (\(n:num).
                                  (real_div:real->real->real)
                                  ((real_pow:real->num->real) (x:real)
                                  (8 * (n:num) + 1))
                                  ((real_of_num:num->real)
                                  (8 * (n:num) +
                                   1)))))
                            ((real_mul:real->real->real)
                             ((real_of_num:num->real)8)
                            ((suminf:(num->real)->real)
                            (\(n:num).
                                 (real_div:real->real->real)
                                 ((real_pow:real->num->real) (x:real)
                                 (8 * (n:num) + 4))
                                 ((real_of_num:num->real)
                                 (8 * (n:num) +
                                  4))))))
                           ((real_mul:real->real->real)
                            ((real_mul:real->real->real)
                             ((real_of_num:num->real)4)
                            ((sqrt:real->real)
                            ((real_of_num:num->real)2)))
                           ((suminf:(num->real)->real)
                           (\(n:num).
                                (real_div:real->real->real)
                                ((real_pow:real->num->real) (x:real)
                                (8 * (n:num) + 5))
                                ((real_of_num:num->real)
                                (8 * (n:num) +
                                 5))))))
                          ((real_mul:real->real->real)
                           ((real_of_num:num->real)8)
                          ((suminf:(num->real)->real)
                          (\(n:num).
                               (real_div:real->real->real)
                               ((real_pow:real->num->real) (x:real)
                               (8 * (n:num) + 6))
                               ((real_of_num:num->real)
                               (8 * (n:num) +
                                6)))))))
                         (x':real)))
                        ((real_of_num:num->real)0)))
                        (e:real))) [5]
      proof
        assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (e:real) [6];
        !(h:real).
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_abs:real->real) (h:real)) /\
            (real_lt:real->real->bool) ((real_abs:real->real) (h:real))
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
            ((real_abs:real->real) (x:real)))
            ==> (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((real_div:real->real->real)
                  ((real_sub:real->real->real)
                   ((suminf:(num->real)->real)
                   (\(n:num).
                        (real_sub:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_mul:real->real->real)
                           ((real_mul:real->real->real)
                            ((real_of_num:num->real)4)
                           ((sqrt:real->real)
                           ((real_of_num:num->real)2)))
                          ((real_div:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_add:real->real->real) (x:real)
                            (h:real))
                           (8 * (n:num) + 1))
                          ((real_of_num:num->real)(8 * (n:num) + 1))))
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)8)
                         ((real_div:real->real->real)
                          ((real_pow:real->num->real)
                           ((real_add:real->real->real) (x:real)
                           (h:real))
                          (8 * (n:num) + 4))
                         ((real_of_num:num->real)(8 * (n:num) + 4)))))
                        ((real_mul:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)4)
                         ((sqrt:real->real) ((real_of_num:num->real)2)))
                        ((real_div:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_add:real->real->real) (x:real)
                          (h:real))
                         (8 * (n:num) + 5))
                        ((real_of_num:num->real)(8 * (n:num) + 5)))))
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)8)
                        ((real_div:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_add:real->real->real) (x:real)
                          (h:real))
                         (8 * (n:num) + 6))
                        ((real_of_num:num->real)(8 * (n:num) + 6))))))
                  ((suminf:(num->real)->real)
                  (\(n:num).
                       (real_sub:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_mul:real->real->real)
                           ((real_of_num:num->real)4)
                          ((sqrt:real->real)
                          ((real_of_num:num->real)2)))
                         ((real_div:real->real->real)
                          ((real_pow:real->num->real) (x:real)
                          (8 * (n:num) + 1))
                         ((real_of_num:num->real)(8 * (n:num) + 1))))
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)8)
                        ((real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         (8 * (n:num) + 4))
                        ((real_of_num:num->real)(8 * (n:num) + 4)))))
                       ((real_mul:real->real->real)
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)4)
                        ((sqrt:real->real) ((real_of_num:num->real)2)))
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real) (x:real)
                        (8 * (n:num) + 5))
                       ((real_of_num:num->real)(8 * (n:num) + 5)))))
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)8)
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real) (x:real)
                        (8 * (n:num) + 6))
                       ((real_of_num:num->real)(8 * (n:num) + 6)))))))
                 (h:real))
                ((real_div:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)4)
                      ((sqrt:real->real) ((real_of_num:num->real)2)))
                     ((suminf:(num->real)->real)
                     (\(n:num).
                          (real_div:real->real->real)
                          ((real_pow:real->num->real)
                           ((real_add:real->real->real) (x:real)
                           (h:real))
                          (8 * (n:num) + 1))
                          ((real_of_num:num->real)(8 * (n:num) + 1)))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_div:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_add:real->real->real) (x:real)
                          (h:real))
                         (8 * (n:num) + 4))
                         ((real_of_num:num->real)(8 * (n:num) + 4))))))
                   ((real_mul:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)4)
                    ((sqrt:real->real) ((real_of_num:num->real)2)))
                   ((suminf:(num->real)->real)
                   (\(n:num).
                        (real_div:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_add:real->real->real) (x:real)
                         (h:real))
                        (8 * (n:num) + 5))
                        ((real_of_num:num->real)(8 * (n:num) + 5))))))
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)8)
                  ((suminf:(num->real)->real)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_add:real->real->real) (x:real) (h:real))
                       (8 * (n:num) + 6))
                       ((real_of_num:num->real)(8 * (n:num) + 6))))))
                 ((real_sub:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((sqrt:real->real) ((real_of_num:num->real)2)))
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         (8 * (n:num) + 1))
                         ((real_of_num:num->real)(8 * (n:num) + 1)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((suminf:(num->real)->real)
                   (\(n:num).
                        (real_div:real->real->real)
                        ((real_pow:real->num->real) (x:real)
                        (8 * (n:num) + 4))
                        ((real_of_num:num->real)(8 * (n:num) + 4))))))
                  ((real_mul:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((sqrt:real->real) ((real_of_num:num->real)2)))
                  ((suminf:(num->real)->real)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (x:real)
                       (8 * (n:num) + 5))
                       ((real_of_num:num->real)(8 * (n:num) + 5))))))
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)8)
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 6))
                      ((real_of_num:num->real)(8 * (n:num) + 6)))))))
                (h:real))))
                (e:real) [7]
        proof
          let h be real;
          (real_lt:real->real->bool) ((real_abs:real->real) (h:real))
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_abs:real->real) (x:real)))
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_abs:real->real) (h:real))
          ==> (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real)
               ((real_div:real->real->real)
                ((real_sub:real->real->real)
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_sub:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_mul:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)4)
                         ((sqrt:real->real) ((real_of_num:num->real)2)))
                        ((real_div:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_add:real->real->real) (x:real)
                          (h:real))
                         (8 * (n:num) + 1))
                        ((real_of_num:num->real)(8 * (n:num) + 1))))
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)8)
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_add:real->real->real) (x:real)
                         (h:real))
                        (8 * (n:num) + 4))
                       ((real_of_num:num->real)(8 * (n:num) + 4)))))
                      ((real_mul:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)4)
                       ((sqrt:real->real) ((real_of_num:num->real)2)))
                      ((real_div:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_add:real->real->real) (x:real) (h:real))
                       (8 * (n:num) + 5))
                      ((real_of_num:num->real)(8 * (n:num) + 5)))))
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)8)
                      ((real_div:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_add:real->real->real) (x:real) (h:real))
                       (8 * (n:num) + 6))
                      ((real_of_num:num->real)(8 * (n:num) + 6))))))
                ((suminf:(num->real)->real)
                (\(n:num).
                     (real_sub:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)4)
                        ((sqrt:real->real) ((real_of_num:num->real)2)))
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real) (x:real)
                        (8 * (n:num) + 1))
                       ((real_of_num:num->real)(8 * (n:num) + 1))))
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)8)
                      ((real_div:real->real->real)
                       ((real_pow:real->num->real) (x:real)
                       (8 * (n:num) + 4))
                      ((real_of_num:num->real)(8 * (n:num) + 4)))))
                     ((real_mul:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)4)
                      ((sqrt:real->real) ((real_of_num:num->real)2)))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 5))
                     ((real_of_num:num->real)(8 * (n:num) + 5)))))
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)8)
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 6))
                     ((real_of_num:num->real)(8 * (n:num) + 6)))))))
               (h:real))
              ((real_div:real->real->real)
               ((real_sub:real->real->real)
                ((real_sub:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)4)
                    ((sqrt:real->real) ((real_of_num:num->real)2)))
                   ((suminf:(num->real)->real)
                   (\(n:num).
                        (real_div:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_add:real->real->real) (x:real)
                         (h:real))
                        (8 * (n:num) + 1))
                        ((real_of_num:num->real)(8 * (n:num) + 1)))))
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)8)
                  ((suminf:(num->real)->real)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_add:real->real->real) (x:real) (h:real))
                       (8 * (n:num) + 4))
                       ((real_of_num:num->real)(8 * (n:num) + 4))))))
                 ((real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)4)
                  ((sqrt:real->real) ((real_of_num:num->real)2)))
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_div:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_add:real->real->real) (x:real) (h:real))
                      (8 * (n:num) + 5))
                      ((real_of_num:num->real)(8 * (n:num) + 5))))))
                ((real_mul:real->real->real) ((real_of_num:num->real)8)
                ((suminf:(num->real)->real)
                (\(n:num).
                     (real_div:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_add:real->real->real) (x:real) (h:real))
                     (8 * (n:num) + 6))
                     ((real_of_num:num->real)(8 * (n:num) + 6))))))
               ((real_sub:real->real->real)
                ((real_sub:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((sqrt:real->real) ((real_of_num:num->real)2)))
                  ((suminf:(num->real)->real)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (x:real)
                       (8 * (n:num) + 1))
                       ((real_of_num:num->real)(8 * (n:num) + 1)))))
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)8)
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 4))
                      ((real_of_num:num->real)(8 * (n:num) + 4))))))
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)4)
                 ((sqrt:real->real) ((real_of_num:num->real)2)))
                ((suminf:(num->real)->real)
                (\(n:num).
                     (real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 5))
                     ((real_of_num:num->real)(8 * (n:num) + 5))))))
               ((real_mul:real->real->real) ((real_of_num:num->real)8)
               ((suminf:(num->real)->real)
               (\(n:num).
                    (real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                    ((real_of_num:num->real)(8 * (n:num) + 6)))))))
              (h:real))))
              (e:real) [8]
          proof
            assume (real_lt:real->real->bool)
                   ((real_abs:real->real) (h:real))
                   ((real_sub:real->real->real)
                    ((real_of_num:num->real)1)
                   ((real_abs:real->real) (x:real))) [9];
            assume (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_abs:real->real) (h:real)) [10];
            (real_lt:real->real->bool) ((real_abs:real->real) (h:real))
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
            ((real_abs:real->real) (x:real)))
            ==> (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((real_add:real->real->real) (x:real) (h:real)))
                ((real_of_num:num->real)1) [11]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),3,6,10;
            (real_lt:real->real->bool)
            ((real_abs:real->real)
            ((real_add:real->real->real) (x:real) (h:real)))
            ((real_of_num:num->real)1) [12]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "abs(h) < &1 - abs(x)")),3,6,10,9,11;
            (real_lt:real->real->bool)
            ((real_abs:real->real)
            ((real_add:real->real->real) (x:real) (h:real)))
            ((real_of_num:num->real)1)
            ==> (real_sub:real->real->real)
                ((suminf:(num->real)->real)
                (\(n:num).
                     (real_sub:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)4)
                        ((sqrt:real->real) ((real_of_num:num->real)2)))
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_add:real->real->real) (x:real)
                         (h:real))
                        (8 * (n:num) + 1))
                       ((real_of_num:num->real)(8 * (n:num) + 1))))
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)8)
                      ((real_div:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_add:real->real->real) (x:real) (h:real))
                       (8 * (n:num) + 4))
                      ((real_of_num:num->real)(8 * (n:num) + 4)))))
                     ((real_mul:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)4)
                      ((sqrt:real->real) ((real_of_num:num->real)2)))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_add:real->real->real) (x:real) (h:real))
                      (8 * (n:num) + 5))
                     ((real_of_num:num->real)(8 * (n:num) + 5)))))
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)8)
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_add:real->real->real) (x:real) (h:real))
                      (8 * (n:num) + 6))
                     ((real_of_num:num->real)(8 * (n:num) + 6))))))
                ((suminf:(num->real)->real)
                (\(n:num).
                     (real_sub:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)4)
                        ((sqrt:real->real) ((real_of_num:num->real)2)))
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real) (x:real)
                        (8 * (n:num) + 1))
                       ((real_of_num:num->real)(8 * (n:num) + 1))))
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)8)
                      ((real_div:real->real->real)
                       ((real_pow:real->num->real) (x:real)
                       (8 * (n:num) + 4))
                      ((real_of_num:num->real)(8 * (n:num) + 4)))))
                     ((real_mul:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)4)
                      ((sqrt:real->real) ((real_of_num:num->real)2)))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 5))
                     ((real_of_num:num->real)(8 * (n:num) + 5)))))
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)8)
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 6))
                     ((real_of_num:num->real)(8 * (n:num) + 6)))))) =
                (real_sub:real->real->real)
                ((real_sub:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)4)
                    ((sqrt:real->real) ((real_of_num:num->real)2)))
                   ((suminf:(num->real)->real)
                   (\(n:num).
                        (real_div:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_add:real->real->real) (x:real)
                         (h:real))
                        (8 * (n:num) + 1))
                        ((real_of_num:num->real)(8 * (n:num) + 1)))))
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)8)
                  ((suminf:(num->real)->real)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_add:real->real->real) (x:real) (h:real))
                       (8 * (n:num) + 4))
                       ((real_of_num:num->real)(8 * (n:num) + 4))))))
                 ((real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)4)
                  ((sqrt:real->real) ((real_of_num:num->real)2)))
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_div:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_add:real->real->real) (x:real) (h:real))
                      (8 * (n:num) + 5))
                      ((real_of_num:num->real)(8 * (n:num) + 5))))))
                ((real_mul:real->real->real) ((real_of_num:num->real)8)
                ((suminf:(num->real)->real)
                (\(n:num).
                     (real_div:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_add:real->real->real) (x:real) (h:real))
                     (8 * (n:num) + 6))
                     ((real_of_num:num->real)(8 * (n:num) + 6))))))
                ((real_sub:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)4)
                    ((sqrt:real->real) ((real_of_num:num->real)2)))
                   ((suminf:(num->real)->real)
                   (\(n:num).
                        (real_div:real->real->real)
                        ((real_pow:real->num->real) (x:real)
                        (8 * (n:num) + 1))
                        ((real_of_num:num->real)(8 * (n:num) + 1)))))
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)8)
                  ((suminf:(num->real)->real)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (x:real)
                       (8 * (n:num) + 4))
                       ((real_of_num:num->real)(8 * (n:num) + 4))))))
                 ((real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)4)
                  ((sqrt:real->real) ((real_of_num:num->real)2)))
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 5))
                      ((real_of_num:num->real)(8 * (n:num) + 5))))))
                ((real_mul:real->real->real) ((real_of_num:num->real)8)
                ((suminf:(num->real)->real)
                (\(n:num).
                     (real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 6))
                     ((real_of_num:num->real)(8 * (n:num) + 6)))))) [13]
            proof
              assume (real_lt:real->real->bool)
                     ((real_abs:real->real)
                     ((real_add:real->real->real) (x:real) (h:real)))
                     ((real_of_num:num->real)1) [14];
              !(z:real).
                  (real_lt:real->real->bool)
                  ((real_abs:real->real) (z:real))
                  ((real_of_num:num->real)1)
                  ==> (suminf:(num->real)->real)
                      (\(n:num).
                           (real_sub:real->real->real)
                           ((real_sub:real->real->real)
                            ((real_sub:real->real->real)
                             ((real_mul:real->real->real)
                              ((real_mul:real->real->real)
                               ((real_of_num:num->real)4)
                              ((sqrt:real->real)
                              ((real_of_num:num->real)2)))
                             ((real_div:real->real->real)
                              ((real_pow:real->num->real) (z:real)
                              (8 * (n:num) + 1))
                             ((real_of_num:num->real)(8 * (n:num) + 1))))
                            ((real_mul:real->real->real)
                             ((real_of_num:num->real)8)
                            ((real_div:real->real->real)
                             ((real_pow:real->num->real) (z:real)
                             (8 * (n:num) + 4))
                            ((real_of_num:num->real)(8 * (n:num) + 4)))))
                           ((real_mul:real->real->real)
                            ((real_mul:real->real->real)
                             ((real_of_num:num->real)4)
                            ((sqrt:real->real)
                            ((real_of_num:num->real)2)))
                           ((real_div:real->real->real)
                            ((real_pow:real->num->real) (z:real)
                            (8 * (n:num) + 5))
                           ((real_of_num:num->real)(8 * (n:num) + 5)))))
                           ((real_mul:real->real->real)
                            ((real_of_num:num->real)8)
                           ((real_div:real->real->real)
                            ((real_pow:real->num->real) (z:real)
                            (8 * (n:num) + 6))
                           ((real_of_num:num->real)(8 * (n:num) + 6))))) =
                      (real_sub:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_mul:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)4)
                         ((sqrt:real->real) ((real_of_num:num->real)2)))
                        ((suminf:(num->real)->real)
                        (\(n:num).
                             (real_div:real->real->real)
                             ((real_pow:real->num->real) (z:real)
                             (8 * (n:num) + 1))
                             ((real_of_num:num->real)(8 * (n:num) + 1)))))
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)8)
                       ((suminf:(num->real)->real)
                       (\(n:num).
                            (real_div:real->real->real)
                            ((real_pow:real->num->real) (z:real)
                            (8 * (n:num) + 4))
                            ((real_of_num:num->real)(8 * (n:num) + 4))))))
                      ((real_mul:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)4)
                       ((sqrt:real->real) ((real_of_num:num->real)2)))
                      ((suminf:(num->real)->real)
                      (\(n:num).
                           (real_div:real->real->real)
                           ((real_pow:real->num->real) (z:real)
                           (8 * (n:num) + 5))
                           ((real_of_num:num->real)(8 * (n:num) + 5))))))
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)8)
                      ((suminf:(num->real)->real)
                      (\(n:num).
                           (real_div:real->real->real)
                           ((real_pow:real->num->real) (z:real)
                           (8 * (n:num) + 6))
                           ((real_of_num:num->real)(8 * (n:num) + 6))))) [15]
              proof
                let z be real;
                (real_lt:real->real->bool)
                ((real_abs:real->real) (z:real))
                ((real_of_num:num->real)1)
                ==> (suminf:(num->real)->real)
                    (\(n:num).
                         (real_sub:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_mul:real->real->real)
                            ((real_mul:real->real->real)
                             ((real_of_num:num->real)4)
                            ((sqrt:real->real)
                            ((real_of_num:num->real)2)))
                           ((real_div:real->real->real)
                            ((real_pow:real->num->real) (z:real)
                            (8 * (n:num) + 1))
                           ((real_of_num:num->real)(8 * (n:num) + 1))))
                          ((real_mul:real->real->real)
                           ((real_of_num:num->real)8)
                          ((real_div:real->real->real)
                           ((real_pow:real->num->real) (z:real)
                           (8 * (n:num) + 4))
                          ((real_of_num:num->real)(8 * (n:num) + 4)))))
                         ((real_mul:real->real->real)
                          ((real_mul:real->real->real)
                           ((real_of_num:num->real)4)
                          ((sqrt:real->real)
                          ((real_of_num:num->real)2)))
                         ((real_div:real->real->real)
                          ((real_pow:real->num->real) (z:real)
                          (8 * (n:num) + 5))
                         ((real_of_num:num->real)(8 * (n:num) + 5)))))
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)8)
                         ((real_div:real->real->real)
                          ((real_pow:real->num->real) (z:real)
                          (8 * (n:num) + 6))
                         ((real_of_num:num->real)(8 * (n:num) + 6))))) =
                    (real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)4)
                       ((sqrt:real->real) ((real_of_num:num->real)2)))
                      ((suminf:(num->real)->real)
                      (\(n:num).
                           (real_div:real->real->real)
                           ((real_pow:real->num->real) (z:real)
                           (8 * (n:num) + 1))
                           ((real_of_num:num->real)(8 * (n:num) + 1)))))
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)8)
                     ((suminf:(num->real)->real)
                     (\(n:num).
                          (real_div:real->real->real)
                          ((real_pow:real->num->real) (z:real)
                          (8 * (n:num) + 4))
                          ((real_of_num:num->real)(8 * (n:num) + 4))))))
                    ((real_mul:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((sqrt:real->real) ((real_of_num:num->real)2)))
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_div:real->real->real)
                         ((real_pow:real->num->real) (z:real)
                         (8 * (n:num) + 5))
                         ((real_of_num:num->real)(8 * (n:num) + 5))))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_div:real->real->real)
                         ((real_pow:real->num->real) (z:real)
                         (8 * (n:num) + 6))
                         ((real_of_num:num->real)(8 * (n:num) + 6))))) [16]
                proof
                  assume (real_lt:real->real->bool)
                         ((real_abs:real->real) (z:real))
                         ((real_of_num:num->real)1) [17];
                  ~(8 = 0) /\ ~(1 = 0) [18]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (CONV_TAC NUM_REDUCE_CONV),3,6,10,9,14,17;
                  ~(8 = 0) /\
                  ~(1 = 0) /\
                  (real_lt:real->real->bool)
                  ((real_abs:real->real) (z:real))
                  ((real_of_num:num->real)1) [19]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,10,9,14,17,18;
                  (summable:(num->real)->bool)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (z:real)
                       (8 * (n:num) + 1))
                       ((real_of_num:num->real)(8 * (n:num) + 1))) [20]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC POLYLOG_CONVERGES),3,6,10,9,14,17,19;
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (z:real)
                       (8 * (n:num) + 1))
                       ((real_of_num:num->real)(8 * (n:num) + 1))) sums
                  (suminf:(num->real)->real)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (z:real)
                       (8 * (n:num) + 1))
                       ((real_of_num:num->real)(8 * (n:num) + 1))) [21]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUMMABLE_SUM),3,6,10,9,14,17,20;
                  (\(n:num).
                       (real_mul:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)4)
                       ((sqrt:real->real) ((real_of_num:num->real)2)))
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real) (z:real)
                        (8 * (n:num) + 1))
                       ((real_of_num:num->real)(8 * (n:num) + 1)))) sums
                  (real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)4)
                  ((sqrt:real->real) ((real_of_num:num->real)2)))
                  ((suminf:(num->real)->real)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (z:real)
                       (8 * (n:num) + 1))
                       ((real_of_num:num->real)(8 * (n:num) + 1)))) [22]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SER_CMUL),3,6,10,9,14,17,21;
                  ~(8 = 0) /\ ~(4 = 0) [23]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (CONV_TAC NUM_REDUCE_CONV),3,6,10,9,14,17;
                  ~(8 = 0) /\
                  ~(4 = 0) /\
                  (real_lt:real->real->bool)
                  ((real_abs:real->real) (z:real))
                  ((real_of_num:num->real)1) [24]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,10,9,14,17,23;
                  (summable:(num->real)->bool)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (z:real)
                       (8 * (n:num) + 4))
                       ((real_of_num:num->real)(8 * (n:num) + 4))) [25]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC POLYLOG_CONVERGES),3,6,10,9,14,17,24;
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (z:real)
                       (8 * (n:num) + 4))
                       ((real_of_num:num->real)(8 * (n:num) + 4))) sums
                  (suminf:(num->real)->real)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (z:real)
                       (8 * (n:num) + 4))
                       ((real_of_num:num->real)(8 * (n:num) + 4))) [26]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUMMABLE_SUM),3,6,10,9,14,17,25;
                  (\(n:num).
                       (real_mul:real->real->real)
                       ((real_of_num:num->real)8)
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real) (z:real)
                        (8 * (n:num) + 4))
                       ((real_of_num:num->real)(8 * (n:num) + 4)))) sums
                  (real_mul:real->real->real)
                  ((real_of_num:num->real)8)
                  ((suminf:(num->real)->real)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (z:real)
                       (8 * (n:num) + 4))
                       ((real_of_num:num->real)(8 * (n:num) + 4)))) [27]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SER_CMUL),3,6,10,9,14,17,26;
                  ~(8 = 0) /\ ~(5 = 0) [28]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (CONV_TAC NUM_REDUCE_CONV),3,6,10,9,14,17;
                  ~(8 = 0) /\
                  ~(5 = 0) /\
                  (real_lt:real->real->bool)
                  ((real_abs:real->real) (z:real))
                  ((real_of_num:num->real)1) [29]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,10,9,14,17,28;
                  (summable:(num->real)->bool)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (z:real)
                       (8 * (n:num) + 5))
                       ((real_of_num:num->real)(8 * (n:num) + 5))) [30]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC POLYLOG_CONVERGES),3,6,10,9,14,17,29;
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (z:real)
                       (8 * (n:num) + 5))
                       ((real_of_num:num->real)(8 * (n:num) + 5))) sums
                  (suminf:(num->real)->real)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (z:real)
                       (8 * (n:num) + 5))
                       ((real_of_num:num->real)(8 * (n:num) + 5))) [31]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUMMABLE_SUM),3,6,10,9,14,17,30;
                  (\(n:num).
                       (real_mul:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)4)
                       ((sqrt:real->real) ((real_of_num:num->real)2)))
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real) (z:real)
                        (8 * (n:num) + 5))
                       ((real_of_num:num->real)(8 * (n:num) + 5)))) sums
                  (real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)4)
                  ((sqrt:real->real) ((real_of_num:num->real)2)))
                  ((suminf:(num->real)->real)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (z:real)
                       (8 * (n:num) + 5))
                       ((real_of_num:num->real)(8 * (n:num) + 5)))) [32]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SER_CMUL),3,6,10,9,14,17,31;
                  ~(8 = 0) /\ ~(6 = 0) [33]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (CONV_TAC NUM_REDUCE_CONV),3,6,10,9,14,17;
                  ~(8 = 0) /\
                  ~(6 = 0) /\
                  (real_lt:real->real->bool)
                  ((real_abs:real->real) (z:real))
                  ((real_of_num:num->real)1) [34]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,10,9,14,17,33;
                  (summable:(num->real)->bool)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (z:real)
                       (8 * (n:num) + 6))
                       ((real_of_num:num->real)(8 * (n:num) + 6))) [35]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC POLYLOG_CONVERGES),3,6,10,9,14,17,34;
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (z:real)
                       (8 * (n:num) + 6))
                       ((real_of_num:num->real)(8 * (n:num) + 6))) sums
                  (suminf:(num->real)->real)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (z:real)
                       (8 * (n:num) + 6))
                       ((real_of_num:num->real)(8 * (n:num) + 6))) [36]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUMMABLE_SUM),3,6,10,9,14,17,35;
                  (\(n:num).
                       (real_mul:real->real->real)
                       ((real_of_num:num->real)8)
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real) (z:real)
                        (8 * (n:num) + 6))
                       ((real_of_num:num->real)(8 * (n:num) + 6)))) sums
                  (real_mul:real->real->real)
                  ((real_of_num:num->real)8)
                  ((suminf:(num->real)->real)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (z:real)
                       (8 * (n:num) + 6))
                       ((real_of_num:num->real)(8 * (n:num) + 6)))) [37]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SER_CMUL),3,6,10,9,14,17,36;
                  (\(n:num).
                       (real_sub:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_mul:real->real->real)
                           ((real_of_num:num->real)4)
                          ((sqrt:real->real)
                          ((real_of_num:num->real)2)))
                         ((real_div:real->real->real)
                          ((real_pow:real->num->real) (z:real)
                          (8 * (n:num) + 1))
                         ((real_of_num:num->real)(8 * (n:num) + 1))))
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)8)
                        ((real_div:real->real->real)
                         ((real_pow:real->num->real) (z:real)
                         (8 * (n:num) + 4))
                        ((real_of_num:num->real)(8 * (n:num) + 4)))))
                       ((real_mul:real->real->real)
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)4)
                        ((sqrt:real->real) ((real_of_num:num->real)2)))
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real) (z:real)
                        (8 * (n:num) + 5))
                       ((real_of_num:num->real)(8 * (n:num) + 5)))))
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)8)
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real) (z:real)
                        (8 * (n:num) + 6))
                       ((real_of_num:num->real)(8 * (n:num) + 6))))) sums
                  (real_sub:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((sqrt:real->real) ((real_of_num:num->real)2)))
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_div:real->real->real)
                         ((real_pow:real->num->real) (z:real)
                         (8 * (n:num) + 1))
                         ((real_of_num:num->real)(8 * (n:num) + 1)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((suminf:(num->real)->real)
                   (\(n:num).
                        (real_div:real->real->real)
                        ((real_pow:real->num->real) (z:real)
                        (8 * (n:num) + 4))
                        ((real_of_num:num->real)(8 * (n:num) + 4))))))
                  ((real_mul:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((sqrt:real->real) ((real_of_num:num->real)2)))
                  ((suminf:(num->real)->real)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (z:real)
                       (8 * (n:num) + 5))
                       ((real_of_num:num->real)(8 * (n:num) + 5))))))
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)8)
                  ((suminf:(num->real)->real)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (z:real)
                       (8 * (n:num) + 6))
                       ((real_of_num:num->real)(8 * (n:num) + 6))))) [38]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 4 (REPEAT (then_ (MATCH_MP_TAC SER_SUB) CONJ_TAC)),3,6,10,9,14,17,22,27,32,37;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (GSYM SUM_UNIQ)),3,6,10,9,14,17,38;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),3,6,10,9,14,16;
              (real_sub:real->real->real)
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)4)
                      ((sqrt:real->real) ((real_of_num:num->real)2)))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_add:real->real->real) (x:real) (h:real))
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_add:real->real->real) (x:real) (h:real))
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)4)
                    ((sqrt:real->real) ((real_of_num:num->real)2)))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_add:real->real->real) (x:real) (h:real))
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_add:real->real->real) (x:real) (h:real))
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6))))))
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)4)
                      ((sqrt:real->real) ((real_of_num:num->real)2)))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)4)
                    ((sqrt:real->real) ((real_of_num:num->real)2)))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))) =
              (real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_sub:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)4)
                  ((sqrt:real->real) ((real_of_num:num->real)2)))
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_div:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_add:real->real->real) (x:real) (h:real))
                      (8 * (n:num) + 1))
                      ((real_of_num:num->real)(8 * (n:num) + 1)))))
                ((real_mul:real->real->real) ((real_of_num:num->real)8)
                ((suminf:(num->real)->real)
                (\(n:num).
                     (real_div:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_add:real->real->real) (x:real) (h:real))
                     (8 * (n:num) + 4))
                     ((real_of_num:num->real)(8 * (n:num) + 4))))))
               ((real_mul:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((sqrt:real->real) ((real_of_num:num->real)2)))
               ((suminf:(num->real)->real)
               (\(n:num).
                    (real_div:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_add:real->real->real) (x:real) (h:real))
                    (8 * (n:num) + 5))
                    ((real_of_num:num->real)(8 * (n:num) + 5))))))
              ((real_mul:real->real->real) ((real_of_num:num->real)8)
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_add:real->real->real) (x:real) (h:real))
                   (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6))))))
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_sub:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)4)
                  ((sqrt:real->real) ((real_of_num:num->real)2)))
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                      ((real_of_num:num->real)(8 * (n:num) + 1)))))
                ((real_mul:real->real->real) ((real_of_num:num->real)8)
                ((suminf:(num->real)->real)
                (\(n:num).
                     (real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                     ((real_of_num:num->real)(8 * (n:num) + 4))))))
               ((real_mul:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((sqrt:real->real) ((real_of_num:num->real)2)))
               ((suminf:(num->real)->real)
               (\(n:num).
                    (real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                    ((real_of_num:num->real)(8 * (n:num) + 5))))))
              ((real_mul:real->real->real) ((real_of_num:num->real)8)
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))) [39] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "!z. abs(z) < &1\n          ==> (suminf\n                  (\\n. (&4 * sqrt (&2)) * z pow (8 * n + 1) / &(8 * n + 1) -\n                       &8 * z pow (8 * n + 4) / &(8 * n + 4) -\n                       (&4 * sqrt (&2)) * z pow (8 * n + 5) / &(8 * n + 5) -\n                       &8 * z pow (8 * n + 6) / &(8 * n + 6)) =\n            (&4 * sqrt (&2)) * suminf (\\n. z pow (8 * n + 1) / &(8 * n + 1)) -\n             &8 * suminf (\\n. z pow (8 * n + 4) / &(8 * n + 4)) -\n             (&4 * sqrt (&2)) * suminf (\\n. z pow (8 * n + 5) / &(8 * n + 5)) -\n             &8 * suminf (\\n. z pow (8 * n + 6) / &(8 * n + 6)))")
  (fun th -> ASM_SIMP_TAC [th])),3,6,10,9,14,15;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),3,6,10,9,14,39;
            (real_sub:real->real->real)
            ((suminf:(num->real)->real)
            (\(n:num).
                 (real_sub:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)4)
                    ((sqrt:real->real) ((real_of_num:num->real)2)))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_add:real->real->real) (x:real) (h:real))
                    (8 * (n:num) + 1))
                   ((real_of_num:num->real)(8 * (n:num) + 1))))
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)8)
                  ((real_div:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_add:real->real->real) (x:real) (h:real))
                   (8 * (n:num) + 4))
                  ((real_of_num:num->real)(8 * (n:num) + 4)))))
                 ((real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)4)
                  ((sqrt:real->real) ((real_of_num:num->real)2)))
                 ((real_div:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_add:real->real->real) (x:real) (h:real))
                  (8 * (n:num) + 5))
                 ((real_of_num:num->real)(8 * (n:num) + 5)))))
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)8)
                 ((real_div:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_add:real->real->real) (x:real) (h:real))
                  (8 * (n:num) + 6))
                 ((real_of_num:num->real)(8 * (n:num) + 6))))))
            ((suminf:(num->real)->real)
            (\(n:num).
                 (real_sub:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)4)
                    ((sqrt:real->real) ((real_of_num:num->real)2)))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 1))
                   ((real_of_num:num->real)(8 * (n:num) + 1))))
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)8)
                  ((real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 4))
                  ((real_of_num:num->real)(8 * (n:num) + 4)))))
                 ((real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)4)
                  ((sqrt:real->real) ((real_of_num:num->real)2)))
                 ((real_div:real->real->real)
                  ((real_pow:real->num->real) (x:real)
                  (8 * (n:num) + 5))
                 ((real_of_num:num->real)(8 * (n:num) + 5)))))
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)8)
                 ((real_div:real->real->real)
                  ((real_pow:real->num->real) (x:real)
                  (8 * (n:num) + 6))
                 ((real_of_num:num->real)(8 * (n:num) + 6)))))) =
            (real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((sqrt:real->real) ((real_of_num:num->real)2)))
               ((suminf:(num->real)->real)
               (\(n:num).
                    (real_div:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_add:real->real->real) (x:real) (h:real))
                    (8 * (n:num) + 1))
                    ((real_of_num:num->real)(8 * (n:num) + 1)))))
              ((real_mul:real->real->real) ((real_of_num:num->real)8)
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_add:real->real->real) (x:real) (h:real))
                   (8 * (n:num) + 4))
                   ((real_of_num:num->real)(8 * (n:num) + 4))))))
             ((real_mul:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
             ((suminf:(num->real)->real)
             (\(n:num).
                  (real_div:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_add:real->real->real) (x:real) (h:real))
                  (8 * (n:num) + 5))
                  ((real_of_num:num->real)(8 * (n:num) + 5))))))
            ((real_mul:real->real->real) ((real_of_num:num->real)8)
            ((suminf:(num->real)->real)
            (\(n:num).
                 (real_div:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_add:real->real->real) (x:real) (h:real))
                 (8 * (n:num) + 6))
                 ((real_of_num:num->real)(8 * (n:num) + 6))))))
            ((real_sub:real->real->real)
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((sqrt:real->real) ((real_of_num:num->real)2)))
               ((suminf:(num->real)->real)
               (\(n:num).
                    (real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 1))
                    ((real_of_num:num->real)(8 * (n:num) + 1)))))
              ((real_mul:real->real->real) ((real_of_num:num->real)8)
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 4))
                   ((real_of_num:num->real)(8 * (n:num) + 4))))))
             ((real_mul:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
             ((suminf:(num->real)->real)
             (\(n:num).
                  (real_div:real->real->real)
                  ((real_pow:real->num->real) (x:real)
                  (8 * (n:num) + 5))
                  ((real_of_num:num->real)(8 * (n:num) + 5))))))
            ((real_mul:real->real->real) ((real_of_num:num->real)8)
            ((suminf:(num->real)->real)
            (\(n:num).
                 (real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real)
                 (8 * (n:num) + 6))
                 ((real_of_num:num->real)(8 * (n:num) + 6)))))) [40]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "abs(x + h) < &1") ASSUME_TAC),3,6,10,9,12,13;
            (real_div:real->real->real)
            ((real_sub:real->real->real)
             ((suminf:(num->real)->real)
             (\(n:num).
                  (real_sub:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((sqrt:real->real) ((real_of_num:num->real)2)))
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_add:real->real->real) (x:real) (h:real))
                     (8 * (n:num) + 1))
                    ((real_of_num:num->real)(8 * (n:num) + 1))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_add:real->real->real) (x:real) (h:real))
                    (8 * (n:num) + 4))
                   ((real_of_num:num->real)(8 * (n:num) + 4)))))
                  ((real_mul:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((sqrt:real->real) ((real_of_num:num->real)2)))
                  ((real_div:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_add:real->real->real) (x:real) (h:real))
                   (8 * (n:num) + 5))
                  ((real_of_num:num->real)(8 * (n:num) + 5)))))
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)8)
                  ((real_div:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_add:real->real->real) (x:real) (h:real))
                   (8 * (n:num) + 6))
                  ((real_of_num:num->real)(8 * (n:num) + 6))))))
            ((suminf:(num->real)->real)
            (\(n:num).
                 (real_sub:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)4)
                    ((sqrt:real->real) ((real_of_num:num->real)2)))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 1))
                   ((real_of_num:num->real)(8 * (n:num) + 1))))
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)8)
                  ((real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 4))
                  ((real_of_num:num->real)(8 * (n:num) + 4)))))
                 ((real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)4)
                  ((sqrt:real->real) ((real_of_num:num->real)2)))
                 ((real_div:real->real->real)
                  ((real_pow:real->num->real) (x:real)
                  (8 * (n:num) + 5))
                 ((real_of_num:num->real)(8 * (n:num) + 5)))))
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)8)
                 ((real_div:real->real->real)
                  ((real_pow:real->num->real) (x:real)
                  (8 * (n:num) + 6))
                 ((real_of_num:num->real)(8 * (n:num) + 6))))))) =
            (real_div:real->real->real)
            ((real_sub:real->real->real)
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)4)
                 ((sqrt:real->real) ((real_of_num:num->real)2)))
                ((suminf:(num->real)->real)
                (\(n:num).
                     (real_div:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_add:real->real->real) (x:real) (h:real))
                     (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
               ((real_mul:real->real->real) ((real_of_num:num->real)8)
               ((suminf:(num->real)->real)
               (\(n:num).
                    (real_div:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_add:real->real->real) (x:real) (h:real))
                    (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4))))))
              ((real_mul:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)4)
               ((sqrt:real->real) ((real_of_num:num->real)2)))
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_add:real->real->real) (x:real) (h:real))
                   (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))))
             ((real_mul:real->real->real) ((real_of_num:num->real)8)
             ((suminf:(num->real)->real)
             (\(n:num).
                  (real_div:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_add:real->real->real) (x:real) (h:real))
                  (8 * (n:num) + 6))
                  ((real_of_num:num->real)(8 * (n:num) + 6))))))
            ((real_sub:real->real->real)
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((sqrt:real->real) ((real_of_num:num->real)2)))
               ((suminf:(num->real)->real)
               (\(n:num).
                    (real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 1))
                    ((real_of_num:num->real)(8 * (n:num) + 1)))))
              ((real_mul:real->real->real) ((real_of_num:num->real)8)
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 4))
                   ((real_of_num:num->real)(8 * (n:num) + 4))))))
             ((real_mul:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
             ((suminf:(num->real)->real)
             (\(n:num).
                  (real_div:real->real->real)
                  ((real_pow:real->num->real) (x:real)
                  (8 * (n:num) + 5))
                  ((real_of_num:num->real)(8 * (n:num) + 5))))))
            ((real_mul:real->real->real) ((real_of_num:num->real)8)
            ((suminf:(num->real)->real)
            (\(n:num).
                 (real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real)
                 (8 * (n:num) + 6))
                 ((real_of_num:num->real)(8 * (n:num) + 6))))))) [41]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),3,6,10,9,40;
            (real_div:real->real->real)
            ((real_sub:real->real->real)
             ((suminf:(num->real)->real)
             (\(n:num).
                  (real_sub:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((sqrt:real->real) ((real_of_num:num->real)2)))
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_add:real->real->real) (x:real) (h:real))
                     (8 * (n:num) + 1))
                    ((real_of_num:num->real)(8 * (n:num) + 1))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_add:real->real->real) (x:real) (h:real))
                    (8 * (n:num) + 4))
                   ((real_of_num:num->real)(8 * (n:num) + 4)))))
                  ((real_mul:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((sqrt:real->real) ((real_of_num:num->real)2)))
                  ((real_div:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_add:real->real->real) (x:real) (h:real))
                   (8 * (n:num) + 5))
                  ((real_of_num:num->real)(8 * (n:num) + 5)))))
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)8)
                  ((real_div:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_add:real->real->real) (x:real) (h:real))
                   (8 * (n:num) + 6))
                  ((real_of_num:num->real)(8 * (n:num) + 6))))))
            ((suminf:(num->real)->real)
            (\(n:num).
                 (real_sub:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)4)
                    ((sqrt:real->real) ((real_of_num:num->real)2)))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 1))
                   ((real_of_num:num->real)(8 * (n:num) + 1))))
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)8)
                  ((real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 4))
                  ((real_of_num:num->real)(8 * (n:num) + 4)))))
                 ((real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)4)
                  ((sqrt:real->real) ((real_of_num:num->real)2)))
                 ((real_div:real->real->real)
                  ((real_pow:real->num->real) (x:real)
                  (8 * (n:num) + 5))
                 ((real_of_num:num->real)(8 * (n:num) + 5)))))
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)8)
                 ((real_div:real->real->real)
                  ((real_pow:real->num->real) (x:real)
                  (8 * (n:num) + 6))
                 ((real_of_num:num->real)(8 * (n:num) + 6)))))))
            (h:real) =
            (real_div:real->real->real)
            ((real_sub:real->real->real)
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)4)
                 ((sqrt:real->real) ((real_of_num:num->real)2)))
                ((suminf:(num->real)->real)
                (\(n:num).
                     (real_div:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_add:real->real->real) (x:real) (h:real))
                     (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
               ((real_mul:real->real->real) ((real_of_num:num->real)8)
               ((suminf:(num->real)->real)
               (\(n:num).
                    (real_div:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_add:real->real->real) (x:real) (h:real))
                    (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4))))))
              ((real_mul:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)4)
               ((sqrt:real->real) ((real_of_num:num->real)2)))
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_add:real->real->real) (x:real) (h:real))
                   (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))))
             ((real_mul:real->real->real) ((real_of_num:num->real)8)
             ((suminf:(num->real)->real)
             (\(n:num).
                  (real_div:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_add:real->real->real) (x:real) (h:real))
                  (8 * (n:num) + 6))
                  ((real_of_num:num->real)(8 * (n:num) + 6))))))
            ((real_sub:real->real->real)
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((sqrt:real->real) ((real_of_num:num->real)2)))
               ((suminf:(num->real)->real)
               (\(n:num).
                    (real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 1))
                    ((real_of_num:num->real)(8 * (n:num) + 1)))))
              ((real_mul:real->real->real) ((real_of_num:num->real)8)
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 4))
                   ((real_of_num:num->real)(8 * (n:num) + 4))))))
             ((real_mul:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
             ((suminf:(num->real)->real)
             (\(n:num).
                  (real_div:real->real->real)
                  ((real_pow:real->num->real) (x:real)
                  (8 * (n:num) + 5))
                  ((real_of_num:num->real)(8 * (n:num) + 5))))))
            ((real_mul:real->real->real) ((real_of_num:num->real)8)
            ((suminf:(num->real)->real)
            (\(n:num).
                 (real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real)
                 (8 * (n:num) + 6))
                 ((real_of_num:num->real)(8 * (n:num) + 6)))))))
            (h:real) [42]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_THM_TAC),3,6,10,9,41;
            (real_div:real->real->real)
            ((real_sub:real->real->real)
             ((suminf:(num->real)->real)
             (\(n:num).
                  (real_sub:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((sqrt:real->real) ((real_of_num:num->real)2)))
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_add:real->real->real) (x:real) (h:real))
                     (8 * (n:num) + 1))
                    ((real_of_num:num->real)(8 * (n:num) + 1))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_add:real->real->real) (x:real) (h:real))
                    (8 * (n:num) + 4))
                   ((real_of_num:num->real)(8 * (n:num) + 4)))))
                  ((real_mul:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((sqrt:real->real) ((real_of_num:num->real)2)))
                  ((real_div:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_add:real->real->real) (x:real) (h:real))
                   (8 * (n:num) + 5))
                  ((real_of_num:num->real)(8 * (n:num) + 5)))))
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)8)
                  ((real_div:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_add:real->real->real) (x:real) (h:real))
                   (8 * (n:num) + 6))
                  ((real_of_num:num->real)(8 * (n:num) + 6))))))
            ((suminf:(num->real)->real)
            (\(n:num).
                 (real_sub:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)4)
                    ((sqrt:real->real) ((real_of_num:num->real)2)))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 1))
                   ((real_of_num:num->real)(8 * (n:num) + 1))))
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)8)
                  ((real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 4))
                  ((real_of_num:num->real)(8 * (n:num) + 4)))))
                 ((real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)4)
                  ((sqrt:real->real) ((real_of_num:num->real)2)))
                 ((real_div:real->real->real)
                  ((real_pow:real->num->real) (x:real)
                  (8 * (n:num) + 5))
                 ((real_of_num:num->real)(8 * (n:num) + 5)))))
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)8)
                 ((real_div:real->real->real)
                  ((real_pow:real->num->real) (x:real)
                  (8 * (n:num) + 6))
                 ((real_of_num:num->real)(8 * (n:num) + 6)))))))
            (h:real) =
            (real_div:real->real->real)
            ((real_sub:real->real->real)
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)4)
                 ((sqrt:real->real) ((real_of_num:num->real)2)))
                ((suminf:(num->real)->real)
                (\(n:num).
                     (real_div:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_add:real->real->real) (x:real) (h:real))
                     (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
               ((real_mul:real->real->real) ((real_of_num:num->real)8)
               ((suminf:(num->real)->real)
               (\(n:num).
                    (real_div:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_add:real->real->real) (x:real) (h:real))
                    (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4))))))
              ((real_mul:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)4)
               ((sqrt:real->real) ((real_of_num:num->real)2)))
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_add:real->real->real) (x:real) (h:real))
                   (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))))
             ((real_mul:real->real->real) ((real_of_num:num->real)8)
             ((suminf:(num->real)->real)
             (\(n:num).
                  (real_div:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_add:real->real->real) (x:real) (h:real))
                  (8 * (n:num) + 6))
                  ((real_of_num:num->real)(8 * (n:num) + 6))))))
            ((real_sub:real->real->real)
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((sqrt:real->real) ((real_of_num:num->real)2)))
               ((suminf:(num->real)->real)
               (\(n:num).
                    (real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 1))
                    ((real_of_num:num->real)(8 * (n:num) + 1)))))
              ((real_mul:real->real->real) ((real_of_num:num->real)8)
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 4))
                   ((real_of_num:num->real)(8 * (n:num) + 4))))))
             ((real_mul:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
             ((suminf:(num->real)->real)
             (\(n:num).
                  (real_div:real->real->real)
                  ((real_pow:real->num->real) (x:real)
                  (8 * (n:num) + 5))
                  ((real_of_num:num->real)(8 * (n:num) + 5))))))
            ((real_mul:real->real->real) ((real_of_num:num->real)8)
            ((suminf:(num->real)->real)
            (\(n:num).
                 (real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real)
                 (8 * (n:num) + 6))
                 ((real_of_num:num->real)(8 * (n:num) + 6)))))))
            (h:real) /\
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (e:real) [43]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,10,9,42;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "(a = a') /\\ &0 < b ==> abs(a - a') < b"))),3,6,10,9,43;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),3,6,8;
        !(x':real).
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_abs:real->real) (x':real)) /\
            (real_lt:real->real->bool)
            ((real_abs:real->real) (x':real))
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
            ((real_abs:real->real) (x:real)))
            ==> (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((real_div:real->real->real)
                  ((real_sub:real->real->real)
                   ((suminf:(num->real)->real)
                   (\(n:num).
                        (real_sub:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_mul:real->real->real)
                           ((real_mul:real->real->real)
                            ((real_of_num:num->real)4)
                           ((sqrt:real->real)
                           ((real_of_num:num->real)2)))
                          ((real_div:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_add:real->real->real) (x:real)
                            (x':real))
                           (8 * (n:num) + 1))
                          ((real_of_num:num->real)(8 * (n:num) + 1))))
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)8)
                         ((real_div:real->real->real)
                          ((real_pow:real->num->real)
                           ((real_add:real->real->real) (x:real)
                           (x':real))
                          (8 * (n:num) + 4))
                         ((real_of_num:num->real)(8 * (n:num) + 4)))))
                        ((real_mul:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)4)
                         ((sqrt:real->real) ((real_of_num:num->real)2)))
                        ((real_div:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_add:real->real->real) (x:real)
                          (x':real))
                         (8 * (n:num) + 5))
                        ((real_of_num:num->real)(8 * (n:num) + 5)))))
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)8)
                        ((real_div:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_add:real->real->real) (x:real)
                          (x':real))
                         (8 * (n:num) + 6))
                        ((real_of_num:num->real)(8 * (n:num) + 6))))))
                  ((suminf:(num->real)->real)
                  (\(n:num).
                       (real_sub:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_mul:real->real->real)
                           ((real_of_num:num->real)4)
                          ((sqrt:real->real)
                          ((real_of_num:num->real)2)))
                         ((real_div:real->real->real)
                          ((real_pow:real->num->real) (x:real)
                          (8 * (n:num) + 1))
                         ((real_of_num:num->real)(8 * (n:num) + 1))))
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)8)
                        ((real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         (8 * (n:num) + 4))
                        ((real_of_num:num->real)(8 * (n:num) + 4)))))
                       ((real_mul:real->real->real)
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)4)
                        ((sqrt:real->real) ((real_of_num:num->real)2)))
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real) (x:real)
                        (8 * (n:num) + 5))
                       ((real_of_num:num->real)(8 * (n:num) + 5)))))
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)8)
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real) (x:real)
                        (8 * (n:num) + 6))
                       ((real_of_num:num->real)(8 * (n:num) + 6)))))))
                 (x':real))
                ((real_div:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)4)
                      ((sqrt:real->real) ((real_of_num:num->real)2)))
                     ((suminf:(num->real)->real)
                     (\(n:num).
                          (real_div:real->real->real)
                          ((real_pow:real->num->real)
                           ((real_add:real->real->real) (x:real)
                           (x':real))
                          (8 * (n:num) + 1))
                          ((real_of_num:num->real)(8 * (n:num) + 1)))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_div:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_add:real->real->real) (x:real)
                          (x':real))
                         (8 * (n:num) + 4))
                         ((real_of_num:num->real)(8 * (n:num) + 4))))))
                   ((real_mul:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)4)
                    ((sqrt:real->real) ((real_of_num:num->real)2)))
                   ((suminf:(num->real)->real)
                   (\(n:num).
                        (real_div:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_add:real->real->real) (x:real)
                         (x':real))
                        (8 * (n:num) + 5))
                        ((real_of_num:num->real)(8 * (n:num) + 5))))))
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)8)
                  ((suminf:(num->real)->real)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_add:real->real->real) (x:real)
                        (x':real))
                       (8 * (n:num) + 6))
                       ((real_of_num:num->real)(8 * (n:num) + 6))))))
                 ((real_sub:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((sqrt:real->real) ((real_of_num:num->real)2)))
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         (8 * (n:num) + 1))
                         ((real_of_num:num->real)(8 * (n:num) + 1)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((suminf:(num->real)->real)
                   (\(n:num).
                        (real_div:real->real->real)
                        ((real_pow:real->num->real) (x:real)
                        (8 * (n:num) + 4))
                        ((real_of_num:num->real)(8 * (n:num) + 4))))))
                  ((real_mul:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((sqrt:real->real) ((real_of_num:num->real)2)))
                  ((suminf:(num->real)->real)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (x:real)
                       (8 * (n:num) + 5))
                       ((real_of_num:num->real)(8 * (n:num) + 5))))))
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)8)
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 6))
                      ((real_of_num:num->real)(8 * (n:num) + 6)))))))
                (x':real))))
                (e:real) [44]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "h:real")),3,6,7;
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_sub:real->real->real) ((real_of_num:num->real)1)
        ((real_abs:real->real) (x:real))) /\
        (!(x':real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x':real)
             ((real_of_num:num->real)0))) /\
             (real_lt:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x':real)
             ((real_of_num:num->real)0)))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             ((real_abs:real->real) (x:real)))
             ==> (real_lt:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_div:real->real->real)
                    ((real_sub:real->real->real)
                     ((suminf:(num->real)->real)
                     (\(n:num).
                          (real_sub:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_sub:real->real->real)
                            ((real_mul:real->real->real)
                             ((real_mul:real->real->real)
                              ((real_of_num:num->real)4)
                             ((sqrt:real->real)
                             ((real_of_num:num->real)2)))
                            ((real_div:real->real->real)
                             ((real_pow:real->num->real)
                              ((real_add:real->real->real) (x:real)
                              (x':real))
                             (8 * (n:num) + 1))
                            ((real_of_num:num->real)(8 * (n:num) + 1))))
                           ((real_mul:real->real->real)
                            ((real_of_num:num->real)8)
                           ((real_div:real->real->real)
                            ((real_pow:real->num->real)
                             ((real_add:real->real->real) (x:real)
                             (x':real))
                            (8 * (n:num) + 4))
                           ((real_of_num:num->real)(8 * (n:num) + 4)))))
                          ((real_mul:real->real->real)
                           ((real_mul:real->real->real)
                            ((real_of_num:num->real)4)
                           ((sqrt:real->real)
                           ((real_of_num:num->real)2)))
                          ((real_div:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_add:real->real->real) (x:real)
                            (x':real))
                           (8 * (n:num) + 5))
                          ((real_of_num:num->real)(8 * (n:num) + 5)))))
                          ((real_mul:real->real->real)
                           ((real_of_num:num->real)8)
                          ((real_div:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_add:real->real->real) (x:real)
                            (x':real))
                           (8 * (n:num) + 6))
                          ((real_of_num:num->real)(8 * (n:num) + 6))))))
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_sub:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_mul:real->real->real)
                            ((real_mul:real->real->real)
                             ((real_of_num:num->real)4)
                            ((sqrt:real->real)
                            ((real_of_num:num->real)2)))
                           ((real_div:real->real->real)
                            ((real_pow:real->num->real) (x:real)
                            (8 * (n:num) + 1))
                           ((real_of_num:num->real)(8 * (n:num) + 1))))
                          ((real_mul:real->real->real)
                           ((real_of_num:num->real)8)
                          ((real_div:real->real->real)
                           ((real_pow:real->num->real) (x:real)
                           (8 * (n:num) + 4))
                          ((real_of_num:num->real)(8 * (n:num) + 4)))))
                         ((real_mul:real->real->real)
                          ((real_mul:real->real->real)
                           ((real_of_num:num->real)4)
                          ((sqrt:real->real)
                          ((real_of_num:num->real)2)))
                         ((real_div:real->real->real)
                          ((real_pow:real->num->real) (x:real)
                          (8 * (n:num) + 5))
                         ((real_of_num:num->real)(8 * (n:num) + 5)))))
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)8)
                         ((real_div:real->real->real)
                          ((real_pow:real->num->real) (x:real)
                          (8 * (n:num) + 6))
                         ((real_of_num:num->real)(8 * (n:num) + 6)))))))
                   (x':real))
                  ((real_div:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)4)
                        ((sqrt:real->real) ((real_of_num:num->real)2)))
                       ((suminf:(num->real)->real)
                       (\(n:num).
                            (real_div:real->real->real)
                            ((real_pow:real->num->real)
                             ((real_add:real->real->real) (x:real)
                             (x':real))
                            (8 * (n:num) + 1))
                            ((real_of_num:num->real)(8 * (n:num) + 1)))))
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)8)
                      ((suminf:(num->real)->real)
                      (\(n:num).
                           (real_div:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_add:real->real->real) (x:real)
                            (x':real))
                           (8 * (n:num) + 4))
                           ((real_of_num:num->real)(8 * (n:num) + 4))))))
                     ((real_mul:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)4)
                      ((sqrt:real->real) ((real_of_num:num->real)2)))
                     ((suminf:(num->real)->real)
                     (\(n:num).
                          (real_div:real->real->real)
                          ((real_pow:real->num->real)
                           ((real_add:real->real->real) (x:real)
                           (x':real))
                          (8 * (n:num) + 5))
                          ((real_of_num:num->real)(8 * (n:num) + 5))))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_div:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_add:real->real->real) (x:real)
                          (x':real))
                         (8 * (n:num) + 6))
                         ((real_of_num:num->real)(8 * (n:num) + 6))))))
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)4)
                       ((sqrt:real->real) ((real_of_num:num->real)2)))
                      ((suminf:(num->real)->real)
                      (\(n:num).
                           (real_div:real->real->real)
                           ((real_pow:real->num->real) (x:real)
                           (8 * (n:num) + 1))
                           ((real_of_num:num->real)(8 * (n:num) + 1)))))
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)8)
                     ((suminf:(num->real)->real)
                     (\(n:num).
                          (real_div:real->real->real)
                          ((real_pow:real->num->real) (x:real)
                          (8 * (n:num) + 4))
                          ((real_of_num:num->real)(8 * (n:num) + 4))))))
                    ((real_mul:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((sqrt:real->real) ((real_of_num:num->real)2)))
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         (8 * (n:num) + 5))
                         ((real_of_num:num->real)(8 * (n:num) + 5))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((suminf:(num->real)->real)
                   (\(n:num).
                        (real_div:real->real->real)
                        ((real_pow:real->num->real) (x:real)
                        (8 * (n:num) + 6))
                        ((real_of_num:num->real)(8 * (n:num) + 6)))))))
                  (x':real)))
                 ((real_of_num:num->real)0)))
                 (e:real)) [45]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REAL_SUB_LT; REAL_SUB_RZERO]),3,6,44;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "&1 - abs(x)")),3,6,45;
    qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),3,5;
    ((\(x':real).
          (real_sub:real->real->real)
          ((\(h:real).
                (real_div:real->real->real)
                ((real_sub:real->real->real)
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_sub:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_mul:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)4)
                         ((sqrt:real->real) ((real_of_num:num->real)2)))
                        ((real_div:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_add:real->real->real) (x:real)
                          (h:real))
                         (8 * (n:num) + 1))
                        ((real_of_num:num->real)(8 * (n:num) + 1))))
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)8)
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_add:real->real->real) (x:real)
                         (h:real))
                        (8 * (n:num) + 4))
                       ((real_of_num:num->real)(8 * (n:num) + 4)))))
                      ((real_mul:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)4)
                       ((sqrt:real->real) ((real_of_num:num->real)2)))
                      ((real_div:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_add:real->real->real) (x:real) (h:real))
                       (8 * (n:num) + 5))
                      ((real_of_num:num->real)(8 * (n:num) + 5)))))
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)8)
                      ((real_div:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_add:real->real->real) (x:real) (h:real))
                       (8 * (n:num) + 6))
                      ((real_of_num:num->real)(8 * (n:num) + 6))))))
                ((suminf:(num->real)->real)
                (\(n:num).
                     (real_sub:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)4)
                        ((sqrt:real->real) ((real_of_num:num->real)2)))
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real) (x:real)
                        (8 * (n:num) + 1))
                       ((real_of_num:num->real)(8 * (n:num) + 1))))
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)8)
                      ((real_div:real->real->real)
                       ((real_pow:real->num->real) (x:real)
                       (8 * (n:num) + 4))
                      ((real_of_num:num->real)(8 * (n:num) + 4)))))
                     ((real_mul:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)4)
                      ((sqrt:real->real) ((real_of_num:num->real)2)))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 5))
                     ((real_of_num:num->real)(8 * (n:num) + 5)))))
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)8)
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 6))
                     ((real_of_num:num->real)(8 * (n:num) + 6)))))))
                (h:real))
          (x':real))
          ((\(h:real).
                (real_div:real->real->real)
                ((real_sub:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((sqrt:real->real) ((real_of_num:num->real)2)))
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_div:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_add:real->real->real) (x:real)
                          (h:real))
                         (8 * (n:num) + 1))
                         ((real_of_num:num->real)(8 * (n:num) + 1)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((suminf:(num->real)->real)
                   (\(n:num).
                        (real_div:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_add:real->real->real) (x:real)
                         (h:real))
                        (8 * (n:num) + 4))
                        ((real_of_num:num->real)(8 * (n:num) + 4))))))
                  ((real_mul:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((sqrt:real->real) ((real_of_num:num->real)2)))
                  ((suminf:(num->real)->real)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_add:real->real->real) (x:real) (h:real))
                       (8 * (n:num) + 5))
                       ((real_of_num:num->real)(8 * (n:num) + 5))))))
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)8)
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_div:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_add:real->real->real) (x:real) (h:real))
                      (8 * (n:num) + 6))
                      ((real_of_num:num->real)(8 * (n:num) + 6))))))
                ((real_sub:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)4)
                    ((sqrt:real->real) ((real_of_num:num->real)2)))
                   ((suminf:(num->real)->real)
                   (\(n:num).
                        (real_div:real->real->real)
                        ((real_pow:real->num->real) (x:real)
                        (8 * (n:num) + 1))
                        ((real_of_num:num->real)(8 * (n:num) + 1)))))
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)8)
                  ((suminf:(num->real)->real)
                  (\(n:num).
                       (real_div:real->real->real)
                       ((real_pow:real->num->real) (x:real)
                       (8 * (n:num) + 4))
                       ((real_of_num:num->real)(8 * (n:num) + 4))))))
                 ((real_mul:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)4)
                  ((sqrt:real->real) ((real_of_num:num->real)2)))
                 ((suminf:(num->real)->real)
                 (\(n:num).
                      (real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 5))
                      ((real_of_num:num->real)(8 * (n:num) + 5))))))
                ((real_mul:real->real->real) ((real_of_num:num->real)8)
                ((suminf:(num->real)->real)
                (\(n:num).
                     (real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 6))
                     ((real_of_num:num->real)(8 * (n:num) + 6)))))))
                (h:real))
          (x':real))) tends_real_real
     (real_of_num:num->real)0)
    ((real_of_num:num->real)0) [46]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LIM])),3,4;
    ((\(h:real).
          (real_div:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_sub:real->real->real)
              ((real_mul:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)4)
               ((sqrt:real->real) ((real_of_num:num->real)2)))
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_add:real->real->real) (x:real) (h:real))
                   (8 * (n:num) + 1))
                   ((real_of_num:num->real)(8 * (n:num) + 1)))))
             ((real_mul:real->real->real) ((real_of_num:num->real)8)
             ((suminf:(num->real)->real)
             (\(n:num).
                  (real_div:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_add:real->real->real) (x:real) (h:real))
                  (8 * (n:num) + 4))
                  ((real_of_num:num->real)(8 * (n:num) + 4))))))
            ((real_mul:real->real->real)
             ((real_mul:real->real->real) ((real_of_num:num->real)4)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            ((suminf:(num->real)->real)
            (\(n:num).
                 (real_div:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_add:real->real->real) (x:real) (h:real))
                 (8 * (n:num) + 5))
                 ((real_of_num:num->real)(8 * (n:num) + 5))))))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((suminf:(num->real)->real)
           (\(n:num).
                (real_div:real->real->real)
                ((real_pow:real->num->real)
                 ((real_add:real->real->real) (x:real) (h:real))
                (8 * (n:num) + 6))
                ((real_of_num:num->real)(8 * (n:num) + 6))))))
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
             ((suminf:(num->real)->real)
             (\(n:num).
                  (real_div:real->real->real)
                  ((real_pow:real->num->real) (x:real)
                  (8 * (n:num) + 1))
                  ((real_of_num:num->real)(8 * (n:num) + 1)))))
            ((real_mul:real->real->real) ((real_of_num:num->real)8)
            ((suminf:(num->real)->real)
            (\(n:num).
                 (real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real)
                 (8 * (n:num) + 4))
                 ((real_of_num:num->real)(8 * (n:num) + 4))))))
           ((real_mul:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((suminf:(num->real)->real)
           (\(n:num).
                (real_div:real->real->real)
                ((real_pow:real->num->real) (x:real) (8 * (n:num) + 5))
                ((real_of_num:num->real)(8 * (n:num) + 5))))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((suminf:(num->real)->real)
          (\(n:num).
               (real_div:real->real->real)
               ((real_pow:real->num->real) (x:real) (8 * (n:num) + 6))
               ((real_of_num:num->real)(8 * (n:num) + 6)))))))
          (h:real)) tends_real_real
     (real_div:real->real->real)
     ((real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)4)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       ((real_mul:real->real->real) ((real_of_num:num->real)8)
       ((real_pow:real->num->real) (x:real) 3)))
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)4)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_pow:real->num->real) (x:real) 4)))
     ((real_mul:real->real->real) ((real_of_num:num->real)8)
     ((real_pow:real->num->real) (x:real) 5)))
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_pow:real->num->real) (x:real) 8)))
    ((real_of_num:num->real)0)
    ==> ((\(h:real).
              (real_div:real->real->real)
              ((real_sub:real->real->real)
               ((suminf:(num->real)->real)
               (\(n:num).
                    (real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)4)
                       ((sqrt:real->real) ((real_of_num:num->real)2)))
                      ((real_div:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_add:real->real->real) (x:real) (h:real))
                       (8 * (n:num) + 1))
                      ((real_of_num:num->real)(8 * (n:num) + 1))))
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)8)
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_add:real->real->real) (x:real) (h:real))
                      (8 * (n:num) + 4))
                     ((real_of_num:num->real)(8 * (n:num) + 4)))))
                    ((real_mul:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((sqrt:real->real) ((real_of_num:num->real)2)))
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_add:real->real->real) (x:real) (h:real))
                     (8 * (n:num) + 5))
                    ((real_of_num:num->real)(8 * (n:num) + 5)))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_add:real->real->real) (x:real) (h:real))
                     (8 * (n:num) + 6))
                    ((real_of_num:num->real)(8 * (n:num) + 6))))))
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)4)
                      ((sqrt:real->real) ((real_of_num:num->real)2)))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)4)
                    ((sqrt:real->real) ((real_of_num:num->real)2)))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))))
              (h:real)) tends_real_real
         (real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          ((real_pow:real->num->real) (x:real) 4)))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8)))
        ((real_of_num:num->real)0) [47]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (ONCE_REWRITE_RULE [IMP_CONJ] LIM_TRANSFORM)),3,46;
    ((\(x:real).
          (real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real)
             ((real_mul:real->real->real) ((real_of_num:num->real)4)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            ((suminf:(num->real)->real)
            (\(n:num).
                 (real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real)
                 (8 * (n:num) + 1))
                 ((real_of_num:num->real)(8 * (n:num) + 1)))))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((suminf:(num->real)->real)
           (\(n:num).
                (real_div:real->real->real)
                ((real_pow:real->num->real) (x:real) (8 * (n:num) + 4))
                ((real_of_num:num->real)(8 * (n:num) + 4))))))
          ((real_mul:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          ((suminf:(num->real)->real)
          (\(n:num).
               (real_div:real->real->real)
               ((real_pow:real->num->real) (x:real) (8 * (n:num) + 5))
               ((real_of_num:num->real)(8 * (n:num) + 5))))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((suminf:(num->real)->real)
          (\(n:num).
               (real_div:real->real->real)
               ((real_pow:real->num->real) (x:real) (8 * (n:num) + 6))
               ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
     (real_div:real->real->real)
     ((real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)4)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       ((real_mul:real->real->real) ((real_of_num:num->real)8)
       ((real_pow:real->num->real) (x:real) 3)))
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)4)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_pow:real->num->real) (x:real) 4)))
     ((real_mul:real->real->real) ((real_of_num:num->real)8)
     ((real_pow:real->num->real) (x:real) 5)))
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_pow:real->num->real) (x:real) 8)))
    (x:real)
    ==> ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)4)
                      ((sqrt:real->real) ((real_of_num:num->real)2)))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)4)
                    ((sqrt:real->real) ((real_of_num:num->real)2)))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
         (real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          ((real_pow:real->num->real) (x:real) 4)))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8)))
        (x:real) [48]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [diffl]),3,47;
    ((\(x:real).
          (real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((real_mul:real->real->real)
             ((sqrt:real->real) ((real_of_num:num->real)2))
            ((suminf:(num->real)->real)
            (\(n:num).
                 (real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real)
                 (8 * (n:num) + 1))
                 ((real_of_num:num->real)(8 * (n:num) + 1))))))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((suminf:(num->real)->real)
           (\(n:num).
                (real_div:real->real->real)
                ((real_pow:real->num->real) (x:real) (8 * (n:num) + 4))
                ((real_of_num:num->real)(8 * (n:num) + 4))))))
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((real_mul:real->real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2))
          ((suminf:(num->real)->real)
          (\(n:num).
               (real_div:real->real->real)
               ((real_pow:real->num->real) (x:real) (8 * (n:num) + 5))
               ((real_of_num:num->real)(8 * (n:num) + 5)))))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((suminf:(num->real)->real)
          (\(n:num).
               (real_div:real->real->real)
               ((real_pow:real->num->real) (x:real) (8 * (n:num) + 6))
               ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
     (real_div:real->real->real)
     ((real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)4)
        ((real_mul:real->real->real)
         ((sqrt:real->real) ((real_of_num:num->real)2))
        ((real_of_num:num->real)1)))
       ((real_mul:real->real->real) ((real_of_num:num->real)8)
       ((real_pow:real->num->real) (x:real) 3)))
      ((real_mul:real->real->real) ((real_of_num:num->real)4)
      ((real_mul:real->real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2))
      ((real_pow:real->num->real) (x:real) 4))))
     ((real_mul:real->real->real) ((real_of_num:num->real)8)
     ((real_pow:real->num->real) (x:real) 5)))
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_pow:real->num->real) (x:real) 8)))
    (x:real)
    ==> ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((real_mul:real->real->real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
         (real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((real_mul:real->real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2))
          ((real_pow:real->num->real) (x:real) 4))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8)))
        (x:real) [49]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_MUL_ASSOC; REAL_MUL_RID]),3,48;
    ((\(x:real).
          (real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((real_mul:real->real->real)
             ((sqrt:real->real) ((real_of_num:num->real)2))
            ((suminf:(num->real)->real)
            (\(n:num).
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real)
                 (8 * (n:num) + 1))
                 ((real_inv:real->real)
                 ((real_of_num:num->real)(8 * (n:num) + 1)))))))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((suminf:(num->real)->real)
           (\(n:num).
                (real_mul:real->real->real)
                ((real_pow:real->num->real) (x:real) (8 * (n:num) + 4))
                ((real_inv:real->real)
                ((real_of_num:num->real)(8 * (n:num) + 4)))))))
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((real_mul:real->real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2))
          ((suminf:(num->real)->real)
          (\(n:num).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (8 * (n:num) + 5))
               ((real_inv:real->real)
               ((real_of_num:num->real)(8 * (n:num) + 5))))))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((suminf:(num->real)->real)
          (\(n:num).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (8 * (n:num) + 6))
               ((real_inv:real->real)
               ((real_of_num:num->real)(8 * (n:num) + 6))))))) diffl
     (real_mul:real->real->real)
     ((real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)4)
        ((real_mul:real->real->real)
         ((sqrt:real->real) ((real_of_num:num->real)2))
        ((real_of_num:num->real)1)))
       ((real_mul:real->real->real) ((real_of_num:num->real)8)
       ((real_pow:real->num->real) (x:real) 3)))
      ((real_mul:real->real->real) ((real_of_num:num->real)4)
      ((real_mul:real->real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2))
      ((real_pow:real->num->real) (x:real) 4))))
     ((real_mul:real->real->real) ((real_of_num:num->real)8)
     ((real_pow:real->num->real) (x:real) 5)))
     ((real_inv:real->real)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_pow:real->num->real) (x:real) 8))))
    (x:real)
    ==> ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_mul:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_inv:real->real)
                     ((real_of_num:num->real)(8 * (n:num) + 1))))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_inv:real->real)
                    ((real_of_num:num->real)(8 * (n:num) + 4))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((real_mul:real->real->real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))
                   ((real_mul:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_inv:real->real)
                   ((real_of_num:num->real)(8 * (n:num) + 5)))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_mul:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_inv:real->real)
                   ((real_of_num:num->real)(8 * (n:num) + 6))))))) diffl
         (real_mul:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((real_mul:real->real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2))
          ((real_pow:real->num->real) (x:real) 4))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_inv:real->real)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real) [50]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM real_div]),3,49;
    ((\(x:real).
          (real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real)
             ((real_mul:real->real->real) ((real_of_num:num->real)4)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            ((suminf:(num->real)->real)
            (\(n:num).
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real)
                 (8 * (n:num) + 1))
                 ((real_inv:real->real)
                 ((real_of_num:num->real)(8 * (n:num) + 1))))))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((suminf:(num->real)->real)
           (\(n:num).
                (real_mul:real->real->real)
                ((real_pow:real->num->real) (x:real) (8 * (n:num) + 4))
                ((real_inv:real->real)
                ((real_of_num:num->real)(8 * (n:num) + 4)))))))
          ((real_mul:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          ((suminf:(num->real)->real)
          (\(n:num).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (8 * (n:num) + 5))
               ((real_inv:real->real)
               ((real_of_num:num->real)(8 * (n:num) + 5)))))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((suminf:(num->real)->real)
          (\(n:num).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (8 * (n:num) + 6))
               ((real_inv:real->real)
               ((real_of_num:num->real)(8 * (n:num) + 6))))))) diffl
     (real_mul:real->real->real)
     ((real_sub:real->real->real)
      ((real_sub:real->real->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
        ((real_of_num:num->real)1))
       ((real_mul:real->real->real) ((real_of_num:num->real)8)
       ((real_pow:real->num->real) (x:real) 3)))
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)4)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_pow:real->num->real) (x:real) 4)))
     ((real_mul:real->real->real) ((real_of_num:num->real)8)
     ((real_pow:real->num->real) (x:real) 5)))
     ((real_inv:real->real)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_pow:real->num->real) (x:real) 8))))
    (x:real)
    ==> ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)4)
                       ((sqrt:real->real) ((real_of_num:num->real)2)))
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1)))
                     ((real_inv:real->real)
                     ((real_of_num:num->real)(8 * (n:num) + 1))))
                    ((real_mul:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)8)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4)))
                    ((real_inv:real->real)
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((sqrt:real->real) ((real_of_num:num->real)2)))
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5)))
                   ((real_inv:real->real)
                   ((real_of_num:num->real)(8 * (n:num) + 5)))))
                   ((real_mul:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6)))
                   ((real_inv:real->real)
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
         (real_mul:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          ((real_pow:real->num->real) (x:real) 4)))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_inv:real->real)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real) [51]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_MUL_ASSOC]),3,50;
    ((\(x:real).
          (real_sub:real->real->real)
          ((real_mul:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          ((suminf:(num->real)->real)
          (\(n:num).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (8 * (n:num) + 1))
               ((real_inv:real->real)
               ((real_of_num:num->real)(8 * (n:num) + 1))))))
          ((real_add:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((suminf:(num->real)->real)
           (\(n:num).
                (real_mul:real->real->real)
                ((real_pow:real->num->real) (x:real) (8 * (n:num) + 4))
                ((real_inv:real->real)
                ((real_of_num:num->real)(8 * (n:num) + 4))))))
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((suminf:(num->real)->real)
           (\(n:num).
                (real_mul:real->real->real)
                ((real_pow:real->num->real) (x:real) (8 * (n:num) + 5))
                ((real_inv:real->real)
                ((real_of_num:num->real)(8 * (n:num) + 5))))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((suminf:(num->real)->real)
          (\(n:num).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (8 * (n:num) + 6))
               ((real_inv:real->real)
               ((real_of_num:num->real)(8 * (n:num) + 6))))))))) diffl
     (real_mul:real->real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)4)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1))
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)8)
      ((real_pow:real->num->real) (x:real) 3))
     ((real_add:real->real->real)
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)4)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_pow:real->num->real) (x:real) 4))
     ((real_mul:real->real->real) ((real_of_num:num->real)8)
     ((real_pow:real->num->real) (x:real) 5)))))
     ((real_inv:real->real)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_pow:real->num->real) (x:real) 8))))
    (x:real)
    ==> ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)4)
                       ((sqrt:real->real) ((real_of_num:num->real)2)))
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1)))
                     ((real_inv:real->real)
                     ((real_of_num:num->real)(8 * (n:num) + 1))))
                    ((real_mul:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)8)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4)))
                    ((real_inv:real->real)
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((sqrt:real->real) ((real_of_num:num->real)2)))
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5)))
                   ((real_inv:real->real)
                   ((real_of_num:num->real)(8 * (n:num) + 5)))))
                   ((real_mul:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6)))
                   ((real_inv:real->real)
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
         (real_mul:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          ((real_pow:real->num->real) (x:real) 4)))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_inv:real->real)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real) [52]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "a - (b + c + d) = a - b - c - d")]),3,51;
    ((\(x:real).
          (real_sub:real->real->real)
          ((\(x:real).
                (real_mul:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((sqrt:real->real) ((real_of_num:num->real)2)))
                ((suminf:(num->real)->real)
                (\(n:num).
                     (real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
          (x:real))
          ((\(x:real).
                (real_add:real->real->real)
                ((\(x:real).
                      (real_mul:real->real->real)
                      ((real_of_num:num->real)8)
                      ((suminf:(num->real)->real)
                      (\(n:num).
                           (real_div:real->real->real)
                           ((real_pow:real->num->real) (x:real)
                           (8 * (n:num) + 4))
                           ((real_of_num:num->real)(8 * (n:num) + 4)))))
                (x:real))
                ((\(x:real).
                      (real_add:real->real->real)
                      ((\(x:real).
                            (real_mul:real->real->real)
                            ((real_mul:real->real->real)
                             ((real_of_num:num->real)4)
                            ((sqrt:real->real)
                            ((real_of_num:num->real)2)))
                            ((suminf:(num->real)->real)
                            (\(n:num).
                                 (real_div:real->real->real)
                                 ((real_pow:real->num->real) (x:real)
                                 (8 * (n:num) + 5))
                                 ((real_of_num:num->real)
                                 (8 * (n:num) +
                                  5)))))
                      (x:real))
                      ((\(x:real).
                            (real_mul:real->real->real)
                            ((real_of_num:num->real)8)
                            ((suminf:(num->real)->real)
                            (\(n:num).
                                 (real_div:real->real->real)
                                 ((real_pow:real->num->real) (x:real)
                                 (8 * (n:num) + 6))
                                 ((real_of_num:num->real)
                                 (8 * (n:num) +
                                  6)))))
                      (x:real)))
                (x:real)))
          (x:real))) diffl
     (real_sub:real->real->real)
     ((real_mul:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)4)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_pow:real->num->real) (x:real) 8))))
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)8)
      ((real_div:real->real->real)
       ((real_pow:real->num->real) (x:real) 3)
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
      ((real_pow:real->num->real) (x:real) 8))))
     ((real_add:real->real->real)
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)4)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_div:real->real->real)
       ((real_pow:real->num->real) (x:real) 4)
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
      ((real_pow:real->num->real) (x:real) 8))))
     ((real_mul:real->real->real) ((real_of_num:num->real)8)
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) 5)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_pow:real->num->real) (x:real) 8)))))))
    (x:real)
    ==> ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((real_mul:real->real->real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
         (real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((real_mul:real->real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2))
          ((real_pow:real->num->real) (x:real) 4))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8)))
        (x:real) [53]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [real_div; REAL_MUL_ASSOC; GSYM REAL_ADD_RDISTRIB; GSYM REAL_SUB_RDISTRIB])),3,52;
    ((\(x:real).
          (real_mul:real->real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((sqrt:real->real) ((real_of_num:num->real)2)))
          ((suminf:(num->real)->real)
          (\(n:num).
               (real_div:real->real->real)
               ((real_pow:real->num->real) (x:real) (8 * (n:num) + 1))
               ((real_of_num:num->real)(8 * (n:num) + 1))))) diffl
     (real_mul:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)4)
     ((sqrt:real->real) ((real_of_num:num->real)2)))
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_pow:real->num->real) (x:real) 8))))
    (x:real) /\
    ((\(x:real).
          (real_add:real->real->real)
          ((\(x:real).
                (real_mul:real->real->real) ((real_of_num:num->real)8)
                ((suminf:(num->real)->real)
                (\(n:num).
                     (real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                     ((real_of_num:num->real)(8 * (n:num) + 4)))))
          (x:real))
          ((\(x:real).
                (real_add:real->real->real)
                ((\(x:real).
                      (real_mul:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)4)
                      ((sqrt:real->real) ((real_of_num:num->real)2)))
                      ((suminf:(num->real)->real)
                      (\(n:num).
                           (real_div:real->real->real)
                           ((real_pow:real->num->real) (x:real)
                           (8 * (n:num) + 5))
                           ((real_of_num:num->real)(8 * (n:num) + 5)))))
                (x:real))
                ((\(x:real).
                      (real_mul:real->real->real)
                      ((real_of_num:num->real)8)
                      ((suminf:(num->real)->real)
                      (\(n:num).
                           (real_div:real->real->real)
                           ((real_pow:real->num->real) (x:real)
                           (8 * (n:num) + 6))
                           ((real_of_num:num->real)(8 * (n:num) + 6)))))
                (x:real)))
          (x:real))) diffl
     (real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)8)
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) 3)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_pow:real->num->real) (x:real) 8))))
     ((real_add:real->real->real)
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)4)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_div:real->real->real)
       ((real_pow:real->num->real) (x:real) 4)
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
      ((real_pow:real->num->real) (x:real) 8))))
     ((real_mul:real->real->real) ((real_of_num:num->real)8)
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) 5)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_pow:real->num->real) (x:real) 8))))))
    (x:real)
    ==> ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((real_mul:real->real->real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
         (real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((real_mul:real->real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2))
          ((real_pow:real->num->real) (x:real) 4))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8)))
        (x:real) [54]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIFF_SUB)))),3,53;
    ((\(x:real).
          (real_add:real->real->real)
          ((\(x:real).
                (real_mul:real->real->real) ((real_of_num:num->real)8)
                ((suminf:(num->real)->real)
                (\(n:num).
                     (real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                     ((real_of_num:num->real)(8 * (n:num) + 4)))))
          (x:real))
          ((\(x:real).
                (real_add:real->real->real)
                ((\(x:real).
                      (real_mul:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)4)
                      ((sqrt:real->real) ((real_of_num:num->real)2)))
                      ((suminf:(num->real)->real)
                      (\(n:num).
                           (real_div:real->real->real)
                           ((real_pow:real->num->real) (x:real)
                           (8 * (n:num) + 5))
                           ((real_of_num:num->real)(8 * (n:num) + 5)))))
                (x:real))
                ((\(x:real).
                      (real_mul:real->real->real)
                      ((real_of_num:num->real)8)
                      ((suminf:(num->real)->real)
                      (\(n:num).
                           (real_div:real->real->real)
                           ((real_pow:real->num->real) (x:real)
                           (8 * (n:num) + 6))
                           ((real_of_num:num->real)(8 * (n:num) + 6)))))
                (x:real)))
          (x:real))) diffl
     (real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)8)
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) 3)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_pow:real->num->real) (x:real) 8))))
     ((real_add:real->real->real)
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)4)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_div:real->real->real)
       ((real_pow:real->num->real) (x:real) 4)
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
      ((real_pow:real->num->real) (x:real) 8))))
     ((real_mul:real->real->real) ((real_of_num:num->real)8)
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) 5)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_pow:real->num->real) (x:real) 8))))))
    (x:real)
    ==> ((\(x:real).
              (real_mul:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 1))
                   ((real_of_num:num->real)(8 * (n:num) + 1))))) diffl
         (real_mul:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((real_mul:real->real->real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
         (real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((real_mul:real->real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2))
          ((real_pow:real->num->real) (x:real) 4))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8)))
        (x:real) [55]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "a ==> b ==> c <=> b /\\ a ==> c")])),3,54;
    ((\(x:real).
          (real_mul:real->real->real) ((real_of_num:num->real)8)
          ((suminf:(num->real)->real)
          (\(n:num).
               (real_div:real->real->real)
               ((real_pow:real->num->real) (x:real) (8 * (n:num) + 4))
               ((real_of_num:num->real)(8 * (n:num) + 4))))) diffl
     (real_mul:real->real->real) ((real_of_num:num->real)8)
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) 3)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_pow:real->num->real) (x:real) 8))))
    (x:real) /\
    ((\(x:real).
          (real_add:real->real->real)
          ((\(x:real).
                (real_mul:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((sqrt:real->real) ((real_of_num:num->real)2)))
                ((suminf:(num->real)->real)
                (\(n:num).
                     (real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 5))
                     ((real_of_num:num->real)(8 * (n:num) + 5)))))
          (x:real))
          ((\(x:real).
                (real_mul:real->real->real) ((real_of_num:num->real)8)
                ((suminf:(num->real)->real)
                (\(n:num).
                     (real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 6))
                     ((real_of_num:num->real)(8 * (n:num) + 6)))))
          (x:real))) diffl
     (real_add:real->real->real)
     ((real_mul:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)4)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) 4)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_pow:real->num->real) (x:real) 8))))
     ((real_mul:real->real->real) ((real_of_num:num->real)8)
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) 5)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_pow:real->num->real) (x:real) 8)))))
    (x:real)
    ==> ((\(x:real).
              (real_mul:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 1))
                   ((real_of_num:num->real)(8 * (n:num) + 1))))) diffl
         (real_mul:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((real_mul:real->real->real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
         (real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((real_mul:real->real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2))
          ((real_pow:real->num->real) (x:real) 4))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8)))
        (x:real) [56]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIFF_ADD)))),3,55;
    ((\(x:real).
          (real_add:real->real->real)
          ((\(x:real).
                (real_mul:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((sqrt:real->real) ((real_of_num:num->real)2)))
                ((suminf:(num->real)->real)
                (\(n:num).
                     (real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 5))
                     ((real_of_num:num->real)(8 * (n:num) + 5)))))
          (x:real))
          ((\(x:real).
                (real_mul:real->real->real) ((real_of_num:num->real)8)
                ((suminf:(num->real)->real)
                (\(n:num).
                     (real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 6))
                     ((real_of_num:num->real)(8 * (n:num) + 6)))))
          (x:real))) diffl
     (real_add:real->real->real)
     ((real_mul:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)4)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) 4)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_pow:real->num->real) (x:real) 8))))
     ((real_mul:real->real->real) ((real_of_num:num->real)8)
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) 5)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_pow:real->num->real) (x:real) 8)))))
    (x:real)
    ==> ((\(x:real).
              (real_mul:real->real->real) ((real_of_num:num->real)8)
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 4))
                   ((real_of_num:num->real)(8 * (n:num) + 4))))) diffl
         (real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 3)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (real_mul:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 1))
                   ((real_of_num:num->real)(8 * (n:num) + 1))))) diffl
         (real_mul:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((real_mul:real->real->real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
         (real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((real_mul:real->real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2))
          ((real_pow:real->num->real) (x:real) 4))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8)))
        (x:real) [57]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "a ==> b ==> c <=> b /\\ a ==> c")])),3,56;
    ((\(x:real).
          (real_mul:real->real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((sqrt:real->real) ((real_of_num:num->real)2)))
          ((suminf:(num->real)->real)
          (\(n:num).
               (real_div:real->real->real)
               ((real_pow:real->num->real) (x:real) (8 * (n:num) + 5))
               ((real_of_num:num->real)(8 * (n:num) + 5))))) diffl
     (real_mul:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)4)
     ((sqrt:real->real) ((real_of_num:num->real)2)))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) 4)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_pow:real->num->real) (x:real) 8))))
    (x:real) /\
    ((\(x:real).
          (real_mul:real->real->real) ((real_of_num:num->real)8)
          ((suminf:(num->real)->real)
          (\(n:num).
               (real_div:real->real->real)
               ((real_pow:real->num->real) (x:real) (8 * (n:num) + 6))
               ((real_of_num:num->real)(8 * (n:num) + 6))))) diffl
     (real_mul:real->real->real) ((real_of_num:num->real)8)
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) 5)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_pow:real->num->real) (x:real) 8))))
    (x:real)
    ==> ((\(x:real).
              (real_mul:real->real->real) ((real_of_num:num->real)8)
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 4))
                   ((real_of_num:num->real)(8 * (n:num) + 4))))) diffl
         (real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 3)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (real_mul:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 1))
                   ((real_of_num:num->real)(8 * (n:num) + 1))))) diffl
         (real_mul:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((real_mul:real->real->real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
         (real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((real_mul:real->real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2))
          ((real_pow:real->num->real) (x:real) 4))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8)))
        (x:real) [58]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIFF_ADD))),3,57;
    ((\(x:real).
          (real_mul:real->real->real) ((real_of_num:num->real)8)
          ((suminf:(num->real)->real)
          (\(n:num).
               (real_div:real->real->real)
               ((real_pow:real->num->real) (x:real) (8 * (n:num) + 6))
               ((real_of_num:num->real)(8 * (n:num) + 6))))) diffl
     (real_mul:real->real->real) ((real_of_num:num->real)8)
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) 5)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_pow:real->num->real) (x:real) 8))))
    (x:real)
    ==> ((\(x:real).
              (real_mul:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))) diffl
         (real_mul:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 4)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (real_mul:real->real->real) ((real_of_num:num->real)8)
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 4))
                   ((real_of_num:num->real)(8 * (n:num) + 4))))) diffl
         (real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 3)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (real_mul:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 1))
                   ((real_of_num:num->real)(8 * (n:num) + 1))))) diffl
         (real_mul:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((real_mul:real->real->real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
         (real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((real_mul:real->real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2))
          ((real_pow:real->num->real) (x:real) 4))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8)))
        (x:real) [59]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "a ==> b ==> c <=> b /\\ a ==> c")]),3,58;
    ((\(x:real).
          (real_mul:real->real->real) ((real_of_num:num->real)8)
          ((\(x:real).
                (suminf:(num->real)->real)
                (\(n:num).
                     (real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 6))
                     ((real_of_num:num->real)(8 * (n:num) + 6))))
          (x:real))) diffl
     (real_mul:real->real->real) ((real_of_num:num->real)8)
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) 5)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_pow:real->num->real) (x:real) 8))))
    (x:real)
    ==> ((\(x:real).
              (real_mul:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))) diffl
         (real_mul:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 4)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (real_mul:real->real->real) ((real_of_num:num->real)8)
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 4))
                   ((real_of_num:num->real)(8 * (n:num) + 4))))) diffl
         (real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 3)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (real_mul:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 1))
                   ((real_of_num:num->real)(8 * (n:num) + 1))))) diffl
         (real_mul:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((real_mul:real->real->real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
         (real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((real_mul:real->real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2))
          ((real_pow:real->num->real) (x:real) 4))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8)))
        (x:real) [60]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [])),3,59;
    ((\(x:real).
          (suminf:(num->real)->real)
          (\(n:num).
               (real_div:real->real->real)
               ((real_pow:real->num->real) (x:real) (8 * (n:num) + 6))
               ((real_of_num:num->real)(8 * (n:num) + 6)))) diffl
     (real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) 5)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_pow:real->num->real) (x:real) 8)))
    (x:real)
    ==> ((\(x:real).
              (real_mul:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))) diffl
         (real_mul:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 4)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (real_mul:real->real->real) ((real_of_num:num->real)8)
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 4))
                   ((real_of_num:num->real)(8 * (n:num) + 4))))) diffl
         (real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 3)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (real_mul:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 1))
                   ((real_of_num:num->real)(8 * (n:num) + 1))))) diffl
         (real_mul:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((real_mul:real->real->real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
         (real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((real_mul:real->real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2))
          ((real_pow:real->num->real) (x:real) 4))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8)))
        (x:real) [61]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) ((o) MP_TAC (SPEC (parse_term "&8"))) (MATCH_MP DIFF_CMUL))),3,60;
    ((real_lt:real->real->bool) ((real_abs:real->real) (x:real))
     ((real_of_num:num->real)1)
     ==> ((\(x:real).
               (suminf:(num->real)->real)
               (\(n:num).
                    (real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                    ((real_of_num:num->real)(8 * (n:num) + 6)))) diffl
          (real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 5)
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_pow:real->num->real) (x:real) 8)))
         (x:real))
    ==> ((\(x:real).
              (real_mul:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))) diffl
         (real_mul:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 4)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (real_mul:real->real->real) ((real_of_num:num->real)8)
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 4))
                   ((real_of_num:num->real)(8 * (n:num) + 4))))) diffl
         (real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 3)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (real_mul:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 1))
                   ((real_of_num:num->real)(8 * (n:num) + 1))))) diffl
         (real_mul:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((real_mul:real->real->real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
         (real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((real_mul:real->real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2))
          ((real_pow:real->num->real) (x:real) 4))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8)))
        (x:real) [62]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,61;
    (~(8 = 0) /\
     ~(6 = 0) /\
     (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
     ((real_of_num:num->real)1)
     ==> ((\(x:real).
               (suminf:(num->real)->real)
               (\(n:num).
                    (real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                    ((real_of_num:num->real)(8 * (n:num) + 6)))) diffl
          (real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) (6 - 1))
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_pow:real->num->real) (x:real) 8)))
         (x:real))
    ==> ((\(x:real).
              (real_mul:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
              ((\(x:real).
                    (suminf:(num->real)->real)
                    (\(n:num).
                         (real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         (8 * (n:num) + 5))
                         ((real_of_num:num->real)(8 * (n:num) + 5))))
              (x:real))) diffl
         (real_mul:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 4)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (real_mul:real->real->real) ((real_of_num:num->real)8)
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 4))
                   ((real_of_num:num->real)(8 * (n:num) + 4))))) diffl
         (real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 3)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (real_mul:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 1))
                   ((real_of_num:num->real)(8 * (n:num) + 1))))) diffl
         (real_mul:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((real_mul:real->real->real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
         (real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((real_mul:real->real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2))
          ((real_pow:real->num->real) (x:real) 4))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8)))
        (x:real) [63]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC NUM_REDUCE_CONV)),3,62;
    ((\(x:real).
          (real_mul:real->real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((sqrt:real->real) ((real_of_num:num->real)2)))
          ((\(x:real).
                (suminf:(num->real)->real)
                (\(n:num).
                     (real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 5))
                     ((real_of_num:num->real)(8 * (n:num) + 5))))
          (x:real))) diffl
     (real_mul:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)4)
     ((sqrt:real->real) ((real_of_num:num->real)2)))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) 4)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_pow:real->num->real) (x:real) 8))))
    (x:real)
    ==> ((\(x:real).
              (real_mul:real->real->real) ((real_of_num:num->real)8)
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 4))
                   ((real_of_num:num->real)(8 * (n:num) + 4))))) diffl
         (real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 3)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (real_mul:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 1))
                   ((real_of_num:num->real)(8 * (n:num) + 1))))) diffl
         (real_mul:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((real_mul:real->real->real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
         (real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((real_mul:real->real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2))
          ((real_pow:real->num->real) (x:real) 4))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8)))
        (x:real) [64] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPECL [parse_term "8"; parse_term "6"; parse_term "x:real"]
     POLYLOG_DERIVATIVE))),3,63;
    ((\(x:real).
          (suminf:(num->real)->real)
          (\(n:num).
               (real_div:real->real->real)
               ((real_pow:real->num->real) (x:real) (8 * (n:num) + 5))
               ((real_of_num:num->real)(8 * (n:num) + 5)))) diffl
     (real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) 4)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_pow:real->num->real) (x:real) 8)))
    (x:real)
    ==> ((\(x:real).
              (real_mul:real->real->real) ((real_of_num:num->real)8)
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 4))
                   ((real_of_num:num->real)(8 * (n:num) + 4))))) diffl
         (real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 3)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (real_mul:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 1))
                   ((real_of_num:num->real)(8 * (n:num) + 1))))) diffl
         (real_mul:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((real_mul:real->real->real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
         (real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((real_mul:real->real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2))
          ((real_pow:real->num->real) (x:real) 4))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8)))
        (x:real) [65]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (SPEC (parse_term "&4 * sqrt(&2)"))) (MATCH_MP DIFF_CMUL))),3,64;
    ((real_lt:real->real->bool) ((real_abs:real->real) (x:real))
     ((real_of_num:num->real)1)
     ==> ((\(x:real).
               (suminf:(num->real)->real)
               (\(n:num).
                    (real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                    ((real_of_num:num->real)(8 * (n:num) + 5)))) diffl
          (real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 4)
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_pow:real->num->real) (x:real) 8)))
         (x:real))
    ==> ((\(x:real).
              (real_mul:real->real->real) ((real_of_num:num->real)8)
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 4))
                   ((real_of_num:num->real)(8 * (n:num) + 4))))) diffl
         (real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 3)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (real_mul:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 1))
                   ((real_of_num:num->real)(8 * (n:num) + 1))))) diffl
         (real_mul:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((real_mul:real->real->real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
         (real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((real_mul:real->real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2))
          ((real_pow:real->num->real) (x:real) 4))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8)))
        (x:real) [66]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,65;
    (~(8 = 0) /\
     ~(5 = 0) /\
     (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
     ((real_of_num:num->real)1)
     ==> ((\(x:real).
               (suminf:(num->real)->real)
               (\(n:num).
                    (real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                    ((real_of_num:num->real)(8 * (n:num) + 5)))) diffl
          (real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) (5 - 1))
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_pow:real->num->real) (x:real) 8)))
         (x:real))
    ==> ((\(x:real).
              (real_mul:real->real->real) ((real_of_num:num->real)8)
              ((\(x:real).
                    (suminf:(num->real)->real)
                    (\(n:num).
                         (real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         (8 * (n:num) + 4))
                         ((real_of_num:num->real)(8 * (n:num) + 4))))
              (x:real))) diffl
         (real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 3)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (real_mul:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 1))
                   ((real_of_num:num->real)(8 * (n:num) + 1))))) diffl
         (real_mul:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((real_mul:real->real->real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
         (real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((real_mul:real->real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2))
          ((real_pow:real->num->real) (x:real) 4))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8)))
        (x:real) [67]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC NUM_REDUCE_CONV)),3,66;
    ((\(x:real).
          (real_mul:real->real->real) ((real_of_num:num->real)8)
          ((\(x:real).
                (suminf:(num->real)->real)
                (\(n:num).
                     (real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                     ((real_of_num:num->real)(8 * (n:num) + 4))))
          (x:real))) diffl
     (real_mul:real->real->real) ((real_of_num:num->real)8)
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) 3)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_pow:real->num->real) (x:real) 8))))
    (x:real)
    ==> ((\(x:real).
              (real_mul:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 1))
                   ((real_of_num:num->real)(8 * (n:num) + 1))))) diffl
         (real_mul:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((real_mul:real->real->real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
         (real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((real_mul:real->real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2))
          ((real_pow:real->num->real) (x:real) 4))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8)))
        (x:real) [68] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPECL [parse_term "8"; parse_term "5"; parse_term "x:real"]
     POLYLOG_DERIVATIVE))),3,67;
    ((\(x:real).
          (suminf:(num->real)->real)
          (\(n:num).
               (real_div:real->real->real)
               ((real_pow:real->num->real) (x:real) (8 * (n:num) + 4))
               ((real_of_num:num->real)(8 * (n:num) + 4)))) diffl
     (real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) 3)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_pow:real->num->real) (x:real) 8)))
    (x:real)
    ==> ((\(x:real).
              (real_mul:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 1))
                   ((real_of_num:num->real)(8 * (n:num) + 1))))) diffl
         (real_mul:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((real_mul:real->real->real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
         (real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((real_mul:real->real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2))
          ((real_pow:real->num->real) (x:real) 4))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8)))
        (x:real) [69]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) ((o) MP_TAC (SPEC (parse_term "&8"))) (MATCH_MP DIFF_CMUL))),3,68;
    ((real_lt:real->real->bool) ((real_abs:real->real) (x:real))
     ((real_of_num:num->real)1)
     ==> ((\(x:real).
               (suminf:(num->real)->real)
               (\(n:num).
                    (real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))) diffl
          (real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 3)
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_pow:real->num->real) (x:real) 8)))
         (x:real))
    ==> ((\(x:real).
              (real_mul:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   (8 * (n:num) + 1))
                   ((real_of_num:num->real)(8 * (n:num) + 1))))) diffl
         (real_mul:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((real_mul:real->real->real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
         (real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((real_mul:real->real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2))
          ((real_pow:real->num->real) (x:real) 4))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8)))
        (x:real) [70]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,69;
    (~(8 = 0) /\
     ~(4 = 0) /\
     (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
     ((real_of_num:num->real)1)
     ==> ((\(x:real).
               (suminf:(num->real)->real)
               (\(n:num).
                    (real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))) diffl
          (real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) (4 - 1))
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_pow:real->num->real) (x:real) 8)))
         (x:real))
    ==> ((\(x:real).
              (real_mul:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
              ((\(x:real).
                    (suminf:(num->real)->real)
                    (\(n:num).
                         (real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         (8 * (n:num) + 1))
                         ((real_of_num:num->real)(8 * (n:num) + 1))))
              (x:real))) diffl
         (real_mul:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
    ==> ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((real_mul:real->real->real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
         (real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((real_mul:real->real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2))
          ((real_pow:real->num->real) (x:real) 4))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8)))
        (x:real) [71]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC NUM_REDUCE_CONV)),3,70;
    ((\(x:real).
          (real_mul:real->real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((sqrt:real->real) ((real_of_num:num->real)2)))
          ((\(x:real).
                (suminf:(num->real)->real)
                (\(n:num).
                     (real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1))))
          (x:real))) diffl
     (real_mul:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)4)
     ((sqrt:real->real) ((real_of_num:num->real)2)))
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_pow:real->num->real) (x:real) 8))))
    (x:real)
    ==> ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((real_mul:real->real->real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
         (real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((real_mul:real->real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2))
          ((real_pow:real->num->real) (x:real) 4))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8)))
        (x:real) [72] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPECL [parse_term "8"; parse_term "4"; parse_term "x:real"]
     POLYLOG_DERIVATIVE))),3,71;
    ((\(x:real).
          (suminf:(num->real)->real)
          (\(n:num).
               (real_div:real->real->real)
               ((real_pow:real->num->real) (x:real) (8 * (n:num) + 1))
               ((real_of_num:num->real)(8 * (n:num) + 1)))) diffl
     (real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_pow:real->num->real) (x:real) 8)))
    (x:real)
    ==> ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((real_mul:real->real->real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
         (real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((real_mul:real->real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2))
          ((real_pow:real->num->real) (x:real) 4))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8)))
        (x:real) [73]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (SPEC (parse_term "&4 * sqrt(&2)"))) (MATCH_MP DIFF_CMUL))),3,72;
    ((real_lt:real->real->bool) ((real_abs:real->real) (x:real))
     ((real_of_num:num->real)1)
     ==> ((\(x:real).
               (suminf:(num->real)->real)
               (\(n:num).
                    (real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 1))
                    ((real_of_num:num->real)(8 * (n:num) + 1)))) diffl
          (real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 0)
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_pow:real->num->real) (x:real) 8)))
         (x:real))
    ==> ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((real_mul:real->real->real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
         (real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((real_mul:real->real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2))
          ((real_pow:real->num->real) (x:real) 4))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8)))
        (x:real) [74]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [real_pow]),3,73;
    (~(8 = 0) /\
     ~(1 = 0) /\
     (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
     ((real_of_num:num->real)1)
     ==> ((\(x:real).
               (suminf:(num->real)->real)
               (\(n:num).
                    (real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 1))
                    ((real_of_num:num->real)(8 * (n:num) + 1)))) diffl
          (real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) (1 - 1))
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_pow:real->num->real) (x:real) 8)))
         (x:real))
    ==> ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((real_mul:real->real->real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
         (real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((real_mul:real->real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2))
          ((real_pow:real->num->real) (x:real) 4))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8)))
        (x:real) [75]
      by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC NUM_REDUCE_CONV),3,74;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPECL [parse_term "8"; parse_term "1"; parse_term "x:real"]
     POLYLOG_DERIVATIVE)),3,75;
  (!(x:real).
       (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
       ((real_of_num:num->real)1)
       ==> ((\(x:real).
                 (suminf:(num->real)->real)
                 (\(n:num).
                      (real_sub:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)4)
                        ((real_mul:real->real->real)
                         ((sqrt:real->real) ((real_of_num:num->real)2))
                        ((real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         (8 * (n:num) + 1))
                        ((real_of_num:num->real)(8 * (n:num) + 1)))))
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)8)
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real) (x:real)
                        (8 * (n:num) + 4))
                       ((real_of_num:num->real)(8 * (n:num) + 4)))))
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)4)
                      ((real_mul:real->real->real)
                       ((sqrt:real->real) ((real_of_num:num->real)2))
                      ((real_div:real->real->real)
                       ((real_pow:real->num->real) (x:real)
                       (8 * (n:num) + 5))
                      ((real_of_num:num->real)(8 * (n:num) + 5))))))
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)8)
                      ((real_div:real->real->real)
                       ((real_pow:real->num->real) (x:real)
                       (8 * (n:num) + 6))
                      ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
            (real_div:real->real->real)
            ((real_sub:real->real->real)
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)4)
               ((sqrt:real->real) ((real_of_num:num->real)2)))
              ((real_mul:real->real->real) ((real_of_num:num->real)8)
              ((real_pow:real->num->real) (x:real) 3)))
             ((real_mul:real->real->real) ((real_of_num:num->real)4)
             ((real_mul:real->real->real)
              ((sqrt:real->real) ((real_of_num:num->real)2))
             ((real_pow:real->num->real) (x:real) 4))))
            ((real_mul:real->real->real) ((real_of_num:num->real)8)
            ((real_pow:real->num->real) (x:real) 5)))
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
            ((real_pow:real->num->real) (x:real) 8)))
           (x:real))
  ==> (\(n:num).
           (real_mul:real->real->real)
           ((real_inv:real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)16)
           (n:num)))
           ((real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_sub:real->real->real)
              ((real_div:real->real->real) ((real_of_num:num->real)4)
              ((real_of_num:num->real)(8 * (n:num) + 1)))
             ((real_div:real->real->real) ((real_of_num:num->real)2)
             ((real_of_num:num->real)(8 * (n:num) + 4))))
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)(8 * (n:num) + 5))))
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)(8 * (n:num) + 6))))) sums
      (pi:real) [76]
  proof
    assume !(x:real).
               (real_lt:real->real->bool)
               ((real_abs:real->real) (x:real))
               ((real_of_num:num->real)1)
               ==> ((\(x:real).
                         (suminf:(num->real)->real)
                         (\(n:num).
                              (real_sub:real->real->real)
                              ((real_sub:real->real->real)
                               ((real_sub:real->real->real)
                                ((real_mul:real->real->real)
                                 ((real_of_num:num->real)4)
                                ((real_mul:real->real->real)
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)2))
                                ((real_div:real->real->real)
                                 ((real_pow:real->num->real) (x:real)
                                 (8 * (n:num) + 1))
                                ((real_of_num:num->real)
                                (8 * (n:num) +
                                 1)))))
                               ((real_mul:real->real->real)
                                ((real_of_num:num->real)8)
                               ((real_div:real->real->real)
                                ((real_pow:real->num->real) (x:real)
                                (8 * (n:num) + 4))
                               ((real_of_num:num->real)
                               (8 * (n:num) +
                                4)))))
                              ((real_mul:real->real->real)
                               ((real_of_num:num->real)4)
                              ((real_mul:real->real->real)
                               ((sqrt:real->real)
                               ((real_of_num:num->real)2))
                              ((real_div:real->real->real)
                               ((real_pow:real->num->real) (x:real)
                               (8 * (n:num) + 5))
                              ((real_of_num:num->real)
                              (8 * (n:num) + 5))))))
                              ((real_mul:real->real->real)
                               ((real_of_num:num->real)8)
                              ((real_div:real->real->real)
                               ((real_pow:real->num->real) (x:real)
                               (8 * (n:num) + 6))
                              ((real_of_num:num->real)
                              (8 * (n:num) + 6)))))) diffl
                    (real_div:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)4)
                       ((sqrt:real->real) ((real_of_num:num->real)2)))
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)8)
                      ((real_pow:real->num->real) (x:real) 3)))
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_pow:real->num->real) (x:real) 4))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_pow:real->num->real) (x:real) 5)))
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    ((real_pow:real->num->real) (x:real) 8)))
                   (x:real) [77];
    !(x:real).
        (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
        (real_le:real->real->bool) (x:real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
        ==> ((\(x:real).
                  (real_sub:real->real->real)
                  ((suminf:(num->real)->real)
                  (\(n:num).
                       (real_sub:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)4)
                         ((real_mul:real->real->real)
                          ((sqrt:real->real)
                          ((real_of_num:num->real)2))
                         ((real_div:real->real->real)
                          ((real_pow:real->num->real) (x:real)
                          (8 * (n:num) + 1))
                         ((real_of_num:num->real)(8 * (n:num) + 1)))))
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)8)
                        ((real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         (8 * (n:num) + 4))
                        ((real_of_num:num->real)(8 * (n:num) + 4)))))
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)4)
                       ((real_mul:real->real->real)
                        ((sqrt:real->real) ((real_of_num:num->real)2))
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real) (x:real)
                        (8 * (n:num) + 5))
                       ((real_of_num:num->real)(8 * (n:num) + 5))))))
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)8)
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real) (x:real)
                        (8 * (n:num) + 6))
                       ((real_of_num:num->real)(8 * (n:num) + 6))))))
                  ((real_add:real->real->real)
                   ((ln:real->real)
                   ((real_pow:real->num->real)
                    ((real_sub:real->real->real) (x:real)
                    ((real_of_num:num->real)1))
                   2))
                  ((real_add:real->real->real)
                   ((ln:real->real)
                   ((real_pow:real->num->real)
                    ((real_add:real->real->real) (x:real)
                    ((real_of_num:num->real)1))
                   2))
                  ((real_add:real->real->real)
                   ((ln:real->real)
                   ((real_div:real->real->real)
                    ((real_add:real->real->real)
                     ((real_pow:real->num->real) (x:real) 2)
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real) (x:real)
                     ((sqrt:real->real) ((real_of_num:num->real)2)))
                    ((real_of_num:num->real)1)))
                   ((real_add:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_pow:real->num->real) (x:real) 2)
                    ((real_mul:real->real->real) (x:real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))))
                   ((real_of_num:num->real)1))))
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((atn:real->real)
                   ((real_add:real->real->real)
                    ((real_mul:real->real->real) (x:real)
                    ((sqrt:real->real) ((real_of_num:num->real)2)))
                   ((real_of_num:num->real)1))))
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((atn:real->real)
                   ((real_sub:real->real->real)
                    ((real_mul:real->real->real) (x:real)
                    ((sqrt:real->real) ((real_of_num:num->real)2)))
                   ((real_of_num:num->real)1))))
                  ((real_sub:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((atn:real->real)
                   ((real_pow:real->num->real) (x:real) 2)))
                  ((ln:real->real)
                  ((real_add:real->real->real)
                   ((real_pow:real->num->real) (x:real) 4)
                  ((real_of_num:num->real)1)))))))))) diffl
             (real_of_num:num->real)0)
            (x:real) [78]
    proof
      let x be real;
      (real_le:real->real->bool) (x:real)
      ((real_inv:real->real)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          (x:real)
      ==> ((\(x:real).
                (real_sub:real->real->real)
                ((suminf:(num->real)->real)
                (\(n:num).
                     (real_sub:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)4)
                       ((real_mul:real->real->real)
                        ((sqrt:real->real) ((real_of_num:num->real)2))
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real) (x:real)
                        (8 * (n:num) + 1))
                       ((real_of_num:num->real)(8 * (n:num) + 1)))))
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)8)
                      ((real_div:real->real->real)
                       ((real_pow:real->num->real) (x:real)
                       (8 * (n:num) + 4))
                      ((real_of_num:num->real)(8 * (n:num) + 4)))))
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 5))
                     ((real_of_num:num->real)(8 * (n:num) + 5))))))
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)8)
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 6))
                     ((real_of_num:num->real)(8 * (n:num) + 6))))))
                ((real_add:real->real->real)
                 ((ln:real->real)
                 ((real_pow:real->num->real)
                  ((real_sub:real->real->real) (x:real)
                  ((real_of_num:num->real)1))
                 2))
                ((real_add:real->real->real)
                 ((ln:real->real)
                 ((real_pow:real->num->real)
                  ((real_add:real->real->real) (x:real)
                  ((real_of_num:num->real)1))
                 2))
                ((real_add:real->real->real)
                 ((ln:real->real)
                 ((real_div:real->real->real)
                  ((real_add:real->real->real)
                   ((real_pow:real->num->real) (x:real) 2)
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real) (x:real)
                   ((sqrt:real->real) ((real_of_num:num->real)2)))
                  ((real_of_num:num->real)1)))
                 ((real_add:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_pow:real->num->real) (x:real) 2)
                  ((real_mul:real->real->real) (x:real)
                  ((sqrt:real->real) ((real_of_num:num->real)2))))
                 ((real_of_num:num->real)1))))
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)2)
                 ((atn:real->real)
                 ((real_add:real->real->real)
                  ((real_mul:real->real->real) (x:real)
                  ((sqrt:real->real) ((real_of_num:num->real)2)))
                 ((real_of_num:num->real)1))))
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)2)
                 ((atn:real->real)
                 ((real_sub:real->real->real)
                  ((real_mul:real->real->real) (x:real)
                  ((sqrt:real->real) ((real_of_num:num->real)2)))
                 ((real_of_num:num->real)1))))
                ((real_sub:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)2)
                 ((atn:real->real)
                 ((real_pow:real->num->real) (x:real) 2)))
                ((ln:real->real)
                ((real_add:real->real->real)
                 ((real_pow:real->num->real) (x:real) 4)
                ((real_of_num:num->real)1)))))))))) diffl
           (real_of_num:num->real)0)
          (x:real) [79]
      proof
        assume (real_le:real->real->bool) (x:real)
               ((real_inv:real->real)
               ((sqrt:real->real) ((real_of_num:num->real)2))) [80];
        assume (real_le:real->real->bool) ((real_of_num:num->real)0)
               (x:real) [81];
        (real_lt:real->real->bool) ((real_of_num:num->real)1)
        ((real_div:real->real->real) ((real_of_num:num->real)5)
        ((real_of_num:num->real)4)) [82]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC REAL_RAT_REDUCE_CONV),77,81,80;
        (real_lt:real->real->bool) ((real_of_num:num->real)1)
        ((sqrt:real->real)
        ((real_pow:real->num->real)
         ((real_div:real->real->real) ((real_of_num:num->real)5)
         ((real_of_num:num->real)4))
        2)) [83]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [POW_2_SQRT; REAL_LE_DIV; REAL_POS]),77,81,80,82;
        (real_le:real->real->bool)
        ((real_pow:real->num->real)
         ((real_div:real->real->real) ((real_of_num:num->real)5)
         ((real_of_num:num->real)4))
        2)
        ((real_of_num:num->real)2) [84]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC REAL_RAT_REDUCE_CONV),77,81,80;
        (real_le:real->real->bool)
        ((sqrt:real->real)
        ((real_pow:real->num->real)
         ((real_div:real->real->real) ((real_of_num:num->real)5)
         ((real_of_num:num->real)4))
        2))
        ((sqrt:real->real) ((real_of_num:num->real)2)) [85]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SQRT_MONO_LE),77,81,80,84;
        (real_lt:real->real->bool) ((real_of_num:num->real)1)
        ((sqrt:real->real)
        ((real_pow:real->num->real)
         ((real_div:real->real->real) ((real_of_num:num->real)5)
         ((real_of_num:num->real)4))
        2)) /\
        (real_le:real->real->bool)
        ((sqrt:real->real)
        ((real_pow:real->num->real)
         ((real_div:real->real->real) ((real_of_num:num->real)5)
         ((real_of_num:num->real)4))
        2))
        ((sqrt:real->real) ((real_of_num:num->real)2)) [86]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),77,81,80,83,85;
        ?(y:real).
            (real_lt:real->real->bool) ((real_of_num:num->real)1)
            (y:real) /\
            (real_le:real->real->bool) (y:real)
            ((sqrt:real->real) ((real_of_num:num->real)2)) [87]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "sqrt((&5 / &4) pow 2)")),77,81,80,86;
        (real_lt:real->real->bool) ((real_of_num:num->real)1)
        ((sqrt:real->real) ((real_of_num:num->real)2)) [88]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LTE_TRANS),77,81,80,87;
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_of_num:num->real)1) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)1)
        ((sqrt:real->real) ((real_of_num:num->real)2)) [89]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_LT_01]),77,81,80,88;
        (real_lt:real->real->bool)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
        ((real_inv:real->real) ((real_of_num:num->real)1)) [90]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_INV2),77,81,80,89;
        (real_lt:real->real->bool)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
        ((real_of_num:num->real)1) [91]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBST1_TAC (SYM (REAL_RAT_REDUCE_CONV (parse_term "inv(&1)")))),77,81,80,90;
        (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
        (real_le:real->real->bool) (x:real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2))) /\
        (real_lt:real->real->bool)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
        ((real_of_num:num->real)1) [92]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),77,81,80,91;
        ?(a:real).
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            (x:real) /\
            (real_le:real->real->bool) (x:real) (a:real) /\
            (real_lt:real->real->bool) (a:real)
            ((real_of_num:num->real)1) [93]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "inv(sqrt(&2))")),77,81,80,92;
        (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
        ((real_of_num:num->real)1) [94]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term "!a. &0 <= x /\\ x <= a /\\ a < &1 ==> abs(x) < &1"))),77,81,80,93;
        ((\(x:real).
              (real_sub:real->real->real)
              ((\(x:real).
                    (suminf:(num->real)->real)
                    (\(n:num).
                         (real_sub:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_mul:real->real->real)
                            ((real_of_num:num->real)4)
                           ((real_mul:real->real->real)
                            ((sqrt:real->real)
                            ((real_of_num:num->real)2))
                           ((real_div:real->real->real)
                            ((real_pow:real->num->real) (x:real)
                            (8 * (n:num) + 1))
                           ((real_of_num:num->real)(8 * (n:num) + 1)))))
                          ((real_mul:real->real->real)
                           ((real_of_num:num->real)8)
                          ((real_div:real->real->real)
                           ((real_pow:real->num->real) (x:real)
                           (8 * (n:num) + 4))
                          ((real_of_num:num->real)(8 * (n:num) + 4)))))
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)4)
                         ((real_mul:real->real->real)
                          ((sqrt:real->real)
                          ((real_of_num:num->real)2))
                         ((real_div:real->real->real)
                          ((real_pow:real->num->real) (x:real)
                          (8 * (n:num) + 5))
                         ((real_of_num:num->real)(8 * (n:num) + 5))))))
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)8)
                         ((real_div:real->real->real)
                          ((real_pow:real->num->real) (x:real)
                          (8 * (n:num) + 6))
                         ((real_of_num:num->real)(8 * (n:num) + 6))))))
              (x:real))
              ((\(x:real).
                    (real_add:real->real->real)
                    ((ln:real->real)
                    ((real_pow:real->num->real)
                     ((real_sub:real->real->real) (x:real)
                     ((real_of_num:num->real)1))
                    2))
                    ((real_add:real->real->real)
                     ((ln:real->real)
                     ((real_pow:real->num->real)
                      ((real_add:real->real->real) (x:real)
                      ((real_of_num:num->real)1))
                     2))
                    ((real_add:real->real->real)
                     ((ln:real->real)
                     ((real_div:real->real->real)
                      ((real_add:real->real->real)
                       ((real_pow:real->num->real) (x:real) 2)
                      ((real_add:real->real->real)
                       ((real_mul:real->real->real) (x:real)
                       ((sqrt:real->real) ((real_of_num:num->real)2)))
                      ((real_of_num:num->real)1)))
                     ((real_add:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_pow:real->num->real) (x:real) 2)
                      ((real_mul:real->real->real) (x:real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))))
                     ((real_of_num:num->real)1))))
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)2)
                     ((atn:real->real)
                     ((real_add:real->real->real)
                      ((real_mul:real->real->real) (x:real)
                      ((sqrt:real->real) ((real_of_num:num->real)2)))
                     ((real_of_num:num->real)1))))
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)2)
                     ((atn:real->real)
                     ((real_sub:real->real->real)
                      ((real_mul:real->real->real) (x:real)
                      ((sqrt:real->real) ((real_of_num:num->real)2)))
                     ((real_of_num:num->real)1))))
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)2)
                     ((atn:real->real)
                     ((real_pow:real->num->real) (x:real) 2)))
                    ((ln:real->real)
                    ((real_add:real->real->real)
                     ((real_pow:real->num->real) (x:real) 4)
                    ((real_of_num:num->real)1)))))))))
              (x:real))) diffl
         (real_sub:real->real->real)
         ((real_div:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real) ((real_of_num:num->real)4)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            ((real_mul:real->real->real) ((real_of_num:num->real)8)
            ((real_pow:real->num->real) (x:real) 3)))
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2))
           ((real_pow:real->num->real) (x:real) 4))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_pow:real->num->real) (x:real) 5)))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8)))
         ((real_div:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real) ((real_of_num:num->real)4)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            ((real_mul:real->real->real) ((real_of_num:num->real)8)
            ((real_pow:real->num->real) (x:real) 3)))
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2))
           ((real_pow:real->num->real) (x:real) 4))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_pow:real->num->real) (x:real) 5)))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8))))
        (x:real)
        ==> ((\(x:real).
                  (real_sub:real->real->real)
                  ((suminf:(num->real)->real)
                  (\(n:num).
                       (real_sub:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)4)
                         ((real_mul:real->real->real)
                          ((sqrt:real->real)
                          ((real_of_num:num->real)2))
                         ((real_div:real->real->real)
                          ((real_pow:real->num->real) (x:real)
                          (8 * (n:num) + 1))
                         ((real_of_num:num->real)(8 * (n:num) + 1)))))
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)8)
                        ((real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         (8 * (n:num) + 4))
                        ((real_of_num:num->real)(8 * (n:num) + 4)))))
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)4)
                       ((real_mul:real->real->real)
                        ((sqrt:real->real) ((real_of_num:num->real)2))
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real) (x:real)
                        (8 * (n:num) + 5))
                       ((real_of_num:num->real)(8 * (n:num) + 5))))))
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)8)
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real) (x:real)
                        (8 * (n:num) + 6))
                       ((real_of_num:num->real)(8 * (n:num) + 6))))))
                  ((real_add:real->real->real)
                   ((ln:real->real)
                   ((real_pow:real->num->real)
                    ((real_sub:real->real->real) (x:real)
                    ((real_of_num:num->real)1))
                   2))
                  ((real_add:real->real->real)
                   ((ln:real->real)
                   ((real_pow:real->num->real)
                    ((real_add:real->real->real) (x:real)
                    ((real_of_num:num->real)1))
                   2))
                  ((real_add:real->real->real)
                   ((ln:real->real)
                   ((real_div:real->real->real)
                    ((real_add:real->real->real)
                     ((real_pow:real->num->real) (x:real) 2)
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real) (x:real)
                     ((sqrt:real->real) ((real_of_num:num->real)2)))
                    ((real_of_num:num->real)1)))
                   ((real_add:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_pow:real->num->real) (x:real) 2)
                    ((real_mul:real->real->real) (x:real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))))
                   ((real_of_num:num->real)1))))
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((atn:real->real)
                   ((real_add:real->real->real)
                    ((real_mul:real->real->real) (x:real)
                    ((sqrt:real->real) ((real_of_num:num->real)2)))
                   ((real_of_num:num->real)1))))
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((atn:real->real)
                   ((real_sub:real->real->real)
                    ((real_mul:real->real->real) (x:real)
                    ((sqrt:real->real) ((real_of_num:num->real)2)))
                   ((real_of_num:num->real)1))))
                  ((real_sub:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((atn:real->real)
                   ((real_pow:real->num->real) (x:real) 2)))
                  ((ln:real->real)
                  ((real_add:real->real->real)
                   ((real_pow:real->num->real) (x:real) 4)
                  ((real_of_num:num->real)1)))))))))) diffl
             (real_of_num:num->real)0)
            (x:real) [95]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [REAL_SUB_REFL])),77,81,80;
        ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((real_mul:real->real->real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
         (real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((real_mul:real->real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2))
          ((real_pow:real->num->real) (x:real) 4))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8)))
        (x:real) /\
        ((\(x:real).
              (real_add:real->real->real)
              ((ln:real->real)
              ((real_pow:real->num->real)
               ((real_sub:real->real->real) (x:real)
               ((real_of_num:num->real)1))
              2))
              ((real_add:real->real->real)
               ((ln:real->real)
               ((real_pow:real->num->real)
                ((real_add:real->real->real) (x:real)
                ((real_of_num:num->real)1))
               2))
              ((real_add:real->real->real)
               ((ln:real->real)
               ((real_div:real->real->real)
                ((real_add:real->real->real)
                 ((real_pow:real->num->real) (x:real) 2)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real) (x:real)
                 ((sqrt:real->real) ((real_of_num:num->real)2)))
                ((real_of_num:num->real)1)))
               ((real_add:real->real->real)
                ((real_sub:real->real->real)
                 ((real_pow:real->num->real) (x:real) 2)
                ((real_mul:real->real->real) (x:real)
                ((sqrt:real->real) ((real_of_num:num->real)2))))
               ((real_of_num:num->real)1))))
              ((real_add:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((atn:real->real)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) (x:real)
                ((sqrt:real->real) ((real_of_num:num->real)2)))
               ((real_of_num:num->real)1))))
              ((real_add:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((atn:real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real) (x:real)
                ((sqrt:real->real) ((real_of_num:num->real)2)))
               ((real_of_num:num->real)1))))
              ((real_sub:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((atn:real->real)
               ((real_pow:real->num->real) (x:real) 2)))
              ((ln:real->real)
              ((real_add:real->real->real)
               ((real_pow:real->num->real) (x:real) 4)
              ((real_of_num:num->real)1))))))))) diffl
         (real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((real_mul:real->real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2))
          ((real_pow:real->num->real) (x:real) 4))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8)))
        (x:real)
        ==> ((\(x:real).
                  (real_sub:real->real->real)
                  ((suminf:(num->real)->real)
                  (\(n:num).
                       (real_sub:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)4)
                         ((real_mul:real->real->real)
                          ((sqrt:real->real)
                          ((real_of_num:num->real)2))
                         ((real_div:real->real->real)
                          ((real_pow:real->num->real) (x:real)
                          (8 * (n:num) + 1))
                         ((real_of_num:num->real)(8 * (n:num) + 1)))))
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)8)
                        ((real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         (8 * (n:num) + 4))
                        ((real_of_num:num->real)(8 * (n:num) + 4)))))
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)4)
                       ((real_mul:real->real->real)
                        ((sqrt:real->real) ((real_of_num:num->real)2))
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real) (x:real)
                        (8 * (n:num) + 5))
                       ((real_of_num:num->real)(8 * (n:num) + 5))))))
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)8)
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real) (x:real)
                        (8 * (n:num) + 6))
                       ((real_of_num:num->real)(8 * (n:num) + 6))))))
                  ((real_add:real->real->real)
                   ((ln:real->real)
                   ((real_pow:real->num->real)
                    ((real_sub:real->real->real) (x:real)
                    ((real_of_num:num->real)1))
                   2))
                  ((real_add:real->real->real)
                   ((ln:real->real)
                   ((real_pow:real->num->real)
                    ((real_add:real->real->real) (x:real)
                    ((real_of_num:num->real)1))
                   2))
                  ((real_add:real->real->real)
                   ((ln:real->real)
                   ((real_div:real->real->real)
                    ((real_add:real->real->real)
                     ((real_pow:real->num->real) (x:real) 2)
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real) (x:real)
                     ((sqrt:real->real) ((real_of_num:num->real)2)))
                    ((real_of_num:num->real)1)))
                   ((real_add:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_pow:real->num->real) (x:real) 2)
                    ((real_mul:real->real->real) (x:real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))))
                   ((real_of_num:num->real)1))))
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((atn:real->real)
                   ((real_add:real->real->real)
                    ((real_mul:real->real->real) (x:real)
                    ((sqrt:real->real) ((real_of_num:num->real)2)))
                   ((real_of_num:num->real)1))))
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((atn:real->real)
                   ((real_sub:real->real->real)
                    ((real_mul:real->real->real) (x:real)
                    ((sqrt:real->real) ((real_of_num:num->real)2)))
                   ((real_of_num:num->real)1))))
                  ((real_sub:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((atn:real->real)
                   ((real_pow:real->num->real) (x:real) 2)))
                  ((ln:real->real)
                  ((real_add:real->real->real)
                   ((real_pow:real->num->real) (x:real) 4)
                  ((real_of_num:num->real)1)))))))))) diffl
             (real_of_num:num->real)0)
            (x:real) [96]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIFF_SUB))),77,81,80,95;
        ((\(x:real).
              (suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((real_mul:real->real->real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6)))))) diffl
         (real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) (x:real) 3)))
          ((real_mul:real->real->real) ((real_of_num:num->real)4)
          ((real_mul:real->real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2))
          ((real_pow:real->num->real) (x:real) 4))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_pow:real->num->real) (x:real) 5)))
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         ((real_pow:real->num->real) (x:real) 8)))
        (x:real)
        ==> ((\(x:real).
                  (real_add:real->real->real)
                  ((ln:real->real)
                  ((real_pow:real->num->real)
                   ((real_sub:real->real->real) (x:real)
                   ((real_of_num:num->real)1))
                  2))
                  ((real_add:real->real->real)
                   ((ln:real->real)
                   ((real_pow:real->num->real)
                    ((real_add:real->real->real) (x:real)
                    ((real_of_num:num->real)1))
                   2))
                  ((real_add:real->real->real)
                   ((ln:real->real)
                   ((real_div:real->real->real)
                    ((real_add:real->real->real)
                     ((real_pow:real->num->real) (x:real) 2)
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real) (x:real)
                     ((sqrt:real->real) ((real_of_num:num->real)2)))
                    ((real_of_num:num->real)1)))
                   ((real_add:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_pow:real->num->real) (x:real) 2)
                    ((real_mul:real->real->real) (x:real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))))
                   ((real_of_num:num->real)1))))
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((atn:real->real)
                   ((real_add:real->real->real)
                    ((real_mul:real->real->real) (x:real)
                    ((sqrt:real->real) ((real_of_num:num->real)2)))
                   ((real_of_num:num->real)1))))
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((atn:real->real)
                   ((real_sub:real->real->real)
                    ((real_mul:real->real->real) (x:real)
                    ((sqrt:real->real) ((real_of_num:num->real)2)))
                   ((real_of_num:num->real)1))))
                  ((real_sub:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((atn:real->real)
                   ((real_pow:real->num->real) (x:real) 2)))
                  ((ln:real->real)
                  ((real_add:real->real->real)
                   ((real_pow:real->num->real) (x:real) 4)
                  ((real_of_num:num->real)1))))))))) diffl
             (real_div:real->real->real)
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((sqrt:real->real) ((real_of_num:num->real)2)))
               ((real_mul:real->real->real) ((real_of_num:num->real)8)
               ((real_pow:real->num->real) (x:real) 3)))
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((real_mul:real->real->real)
               ((sqrt:real->real) ((real_of_num:num->real)2))
              ((real_pow:real->num->real) (x:real) 4))))
             ((real_mul:real->real->real) ((real_of_num:num->real)8)
             ((real_pow:real->num->real) (x:real) 5)))
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             ((real_pow:real->num->real) (x:real) 8)))
            (x:real)
        ==> ((\(x:real).
                  (real_sub:real->real->real)
                  ((suminf:(num->real)->real)
                  (\(n:num).
                       (real_sub:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)4)
                         ((real_mul:real->real->real)
                          ((sqrt:real->real)
                          ((real_of_num:num->real)2))
                         ((real_div:real->real->real)
                          ((real_pow:real->num->real) (x:real)
                          (8 * (n:num) + 1))
                         ((real_of_num:num->real)(8 * (n:num) + 1)))))
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)8)
                        ((real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         (8 * (n:num) + 4))
                        ((real_of_num:num->real)(8 * (n:num) + 4)))))
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)4)
                       ((real_mul:real->real->real)
                        ((sqrt:real->real) ((real_of_num:num->real)2))
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real) (x:real)
                        (8 * (n:num) + 5))
                       ((real_of_num:num->real)(8 * (n:num) + 5))))))
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)8)
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real) (x:real)
                        (8 * (n:num) + 6))
                       ((real_of_num:num->real)(8 * (n:num) + 6))))))
                  ((real_add:real->real->real)
                   ((ln:real->real)
                   ((real_pow:real->num->real)
                    ((real_sub:real->real->real) (x:real)
                    ((real_of_num:num->real)1))
                   2))
                  ((real_add:real->real->real)
                   ((ln:real->real)
                   ((real_pow:real->num->real)
                    ((real_add:real->real->real) (x:real)
                    ((real_of_num:num->real)1))
                   2))
                  ((real_add:real->real->real)
                   ((ln:real->real)
                   ((real_div:real->real->real)
                    ((real_add:real->real->real)
                     ((real_pow:real->num->real) (x:real) 2)
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real) (x:real)
                     ((sqrt:real->real) ((real_of_num:num->real)2)))
                    ((real_of_num:num->real)1)))
                   ((real_add:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_pow:real->num->real) (x:real) 2)
                    ((real_mul:real->real->real) (x:real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))))
                   ((real_of_num:num->real)1))))
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((atn:real->real)
                   ((real_add:real->real->real)
                    ((real_mul:real->real->real) (x:real)
                    ((sqrt:real->real) ((real_of_num:num->real)2)))
                   ((real_of_num:num->real)1))))
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((atn:real->real)
                   ((real_sub:real->real->real)
                    ((real_mul:real->real->real) (x:real)
                    ((sqrt:real->real) ((real_of_num:num->real)2)))
                   ((real_of_num:num->real)1))))
                  ((real_sub:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((atn:real->real)
                   ((real_pow:real->num->real) (x:real) 2)))
                  ((ln:real->real)
                  ((real_add:real->real->real)
                   ((real_pow:real->num->real) (x:real) 4)
                  ((real_of_num:num->real)1)))))))))) diffl
             (real_of_num:num->real)0)
            (x:real) [97]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [IMP_IMP]),77,81,80,96;
        (real_lt:real->real->bool) ((real_abs:real->real) (x:real))
        ((real_of_num:num->real)1)
        ==> ((\(x:real).
                  (real_sub:real->real->real)
                  ((suminf:(num->real)->real)
                  (\(n:num).
                       (real_sub:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)4)
                         ((real_mul:real->real->real)
                          ((sqrt:real->real)
                          ((real_of_num:num->real)2))
                         ((real_div:real->real->real)
                          ((real_pow:real->num->real) (x:real)
                          (8 * (n:num) + 1))
                         ((real_of_num:num->real)(8 * (n:num) + 1)))))
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)8)
                        ((real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         (8 * (n:num) + 4))
                        ((real_of_num:num->real)(8 * (n:num) + 4)))))
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)4)
                       ((real_mul:real->real->real)
                        ((sqrt:real->real) ((real_of_num:num->real)2))
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real) (x:real)
                        (8 * (n:num) + 5))
                       ((real_of_num:num->real)(8 * (n:num) + 5))))))
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)8)
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real) (x:real)
                        (8 * (n:num) + 6))
                       ((real_of_num:num->real)(8 * (n:num) + 6))))))
                  ((real_add:real->real->real)
                   ((ln:real->real)
                   ((real_pow:real->num->real)
                    ((real_sub:real->real->real) (x:real)
                    ((real_of_num:num->real)1))
                   2))
                  ((real_add:real->real->real)
                   ((ln:real->real)
                   ((real_pow:real->num->real)
                    ((real_add:real->real->real) (x:real)
                    ((real_of_num:num->real)1))
                   2))
                  ((real_add:real->real->real)
                   ((ln:real->real)
                   ((real_div:real->real->real)
                    ((real_add:real->real->real)
                     ((real_pow:real->num->real) (x:real) 2)
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real) (x:real)
                     ((sqrt:real->real) ((real_of_num:num->real)2)))
                    ((real_of_num:num->real)1)))
                   ((real_add:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_pow:real->num->real) (x:real) 2)
                    ((real_mul:real->real->real) (x:real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))))
                   ((real_of_num:num->real)1))))
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((atn:real->real)
                   ((real_add:real->real->real)
                    ((real_mul:real->real->real) (x:real)
                    ((sqrt:real->real) ((real_of_num:num->real)2)))
                   ((real_of_num:num->real)1))))
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((atn:real->real)
                   ((real_sub:real->real->real)
                    ((real_mul:real->real->real) (x:real)
                    ((sqrt:real->real) ((real_of_num:num->real)2)))
                   ((real_of_num:num->real)1))))
                  ((real_sub:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((atn:real->real)
                   ((real_pow:real->num->real) (x:real) 2)))
                  ((ln:real->real)
                  ((real_add:real->real->real)
                   ((real_pow:real->num->real) (x:real) 4)
                  ((real_of_num:num->real)1)))))))))) diffl
             (real_of_num:num->real)0)
            (x:real) [98]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     then_ (MP_TAC (MATCH_MP MAGIC_DERIVATIVE th)) (ANTE_RES_THEN MP_TAC th))),77,81,80,97;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "abs(x) < &1") MP_TAC),77,81,80,94,98;
    qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),77,79;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_inv:real->real)
    ((sqrt:real->real) ((real_of_num:num->real)2))) /\
    (!(x:real).
         (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
         (real_le:real->real->bool) (x:real)
         ((real_inv:real->real)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
         ==> ((\(x:real).
                   (real_sub:real->real->real)
                   ((suminf:(num->real)->real)
                   (\(n:num).
                        (real_sub:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_mul:real->real->real)
                           ((real_of_num:num->real)4)
                          ((real_mul:real->real->real)
                           ((sqrt:real->real)
                           ((real_of_num:num->real)2))
                          ((real_div:real->real->real)
                           ((real_pow:real->num->real) (x:real)
                           (8 * (n:num) + 1))
                          ((real_of_num:num->real)(8 * (n:num) + 1)))))
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)8)
                         ((real_div:real->real->real)
                          ((real_pow:real->num->real) (x:real)
                          (8 * (n:num) + 4))
                         ((real_of_num:num->real)(8 * (n:num) + 4)))))
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)4)
                        ((real_mul:real->real->real)
                         ((sqrt:real->real) ((real_of_num:num->real)2))
                        ((real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         (8 * (n:num) + 5))
                        ((real_of_num:num->real)(8 * (n:num) + 5))))))
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)8)
                        ((real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         (8 * (n:num) + 6))
                        ((real_of_num:num->real)(8 * (n:num) + 6))))))
                   ((real_add:real->real->real)
                    ((ln:real->real)
                    ((real_pow:real->num->real)
                     ((real_sub:real->real->real) (x:real)
                     ((real_of_num:num->real)1))
                    2))
                   ((real_add:real->real->real)
                    ((ln:real->real)
                    ((real_pow:real->num->real)
                     ((real_add:real->real->real) (x:real)
                     ((real_of_num:num->real)1))
                    2))
                   ((real_add:real->real->real)
                    ((ln:real->real)
                    ((real_div:real->real->real)
                     ((real_add:real->real->real)
                      ((real_pow:real->num->real) (x:real) 2)
                     ((real_add:real->real->real)
                      ((real_mul:real->real->real) (x:real)
                      ((sqrt:real->real) ((real_of_num:num->real)2)))
                     ((real_of_num:num->real)1)))
                    ((real_add:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_pow:real->num->real) (x:real) 2)
                     ((real_mul:real->real->real) (x:real)
                     ((sqrt:real->real) ((real_of_num:num->real)2))))
                    ((real_of_num:num->real)1))))
                   ((real_add:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)2)
                    ((atn:real->real)
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real) (x:real)
                     ((sqrt:real->real) ((real_of_num:num->real)2)))
                    ((real_of_num:num->real)1))))
                   ((real_add:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)2)
                    ((atn:real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real) (x:real)
                     ((sqrt:real->real) ((real_of_num:num->real)2)))
                    ((real_of_num:num->real)1))))
                   ((real_sub:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)2)
                    ((atn:real->real)
                    ((real_pow:real->num->real) (x:real) 2)))
                   ((ln:real->real)
                   ((real_add:real->real->real)
                    ((real_pow:real->num->real) (x:real) 4)
                   ((real_of_num:num->real)1)))))))))) diffl
              (real_of_num:num->real)0)
             (x:real)) [99]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [SQRT_POS_LT; REAL_LT_INV_EQ; REAL_OF_NUM_LT; ARITH]),77,78;
    ((!(m:num).
          0 <= (m:num)
          ==> (\(n:num). (real_of_num:num->real)0) (m:num) =
              (real_of_num:num->real)0)
     ==> (\(n:num). (real_of_num:num->real)0) sums
         (psum:num#num->(num->real)->real) (0,0)
         (\(n:num). (real_of_num:num->real)0))
    ==> (\(n:num). (real_of_num:num->real)0) sums
        (real_of_num:num->real)0 [100]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [sum])),77;
    (\(n:num). (real_of_num:num->real)0) sums (real_of_num:num->real)0 [101]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPECL [parse_term "\\n:num. &0"; parse_term "0"] SER_0)),77,100;
    (suminf:(num->real)->real) (\(n:num). (real_of_num:num->real)0) =
    (real_of_num:num->real)0 [102]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (GSYM SUM_UNIQ)),77,101;
    (real_pow:real->num->real)
    ((real_inv:real->real)
    ((sqrt:real->real) ((real_of_num:num->real)2)))
    4 =
    (real_pow:real->num->real)
    ((real_pow:real->num->real)
     ((real_inv:real->real)
     ((sqrt:real->real) ((real_of_num:num->real)2)))
    2)
    2 [103]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [REAL_POW_POW; ARITH]),77;
    (real_pow:real->num->real)
    ((sqrt:real->real) ((real_of_num:num->real)2))
    2 =
    (real_of_num:num->real)2 [104]
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [SQRT_POW_2; REAL_POS]),77;
    (real_inv:real->real)
    ((real_pow:real->num->real)
     ((sqrt:real->real) ((real_of_num:num->real)2))
    2) =
    (real_inv:real->real) ((real_of_num:num->real)2) [105]
      by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),77,104;
    (real_pow:real->num->real)
    ((real_inv:real->real)
    ((sqrt:real->real) ((real_of_num:num->real)2)))
    2 =
    (real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2) [106]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_POW_INV; real_div; REAL_MUL_LID]),77,105;
    !(other:real).
        (real_add:real->real->real)
        ((ln:real->real)
        ((real_pow:real->num->real)
         ((real_sub:real->real->real)
          ((real_inv:real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2)))
         ((real_of_num:num->real)1))
        2))
        ((real_add:real->real->real)
         ((ln:real->real)
         ((real_pow:real->num->real)
          ((real_add:real->real->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          ((real_of_num:num->real)1))
         2))
        (other:real)) =
        (real_add:real->real->real)
        ((ln:real->real)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)4)))
        (other:real) [107]
    proof
      let other be real;
      (real_le:real->real->bool)
      ((real_inv:real->real) ((real_of_num:num->real)2))
      ((real_pow:real->num->real)
       ((real_div:real->real->real) ((real_of_num:num->real)4)
       ((real_of_num:num->real)5))
      2) [108]
        by MIZ3_HOL_CONTEXT [""] (CONV_TAC REAL_RAT_REDUCE_CONV),77;
      (real_le:real->real->bool)
      ((sqrt:real->real)
      ((real_inv:real->real) ((real_of_num:num->real)2)))
      ((sqrt:real->real)
      ((real_pow:real->num->real)
       ((real_div:real->real->real) ((real_of_num:num->real)4)
       ((real_of_num:num->real)5))
      2)) [109]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SQRT_MONO_LE),77,108;
      (real_le:real->real->bool)
      ((real_inv:real->real)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((sqrt:real->real)
      ((real_pow:real->num->real)
       ((real_div:real->real->real) ((real_of_num:num->real)4)
       ((real_of_num:num->real)5))
      2)) [110]
        by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [GSYM SQRT_INV; REAL_POS]),77,109;
      (real_lt:real->real->bool)
      ((real_div:real->real->real) ((real_of_num:num->real)4)
      ((real_of_num:num->real)5))
      ((real_of_num:num->real)1) [111]
        by MIZ3_HOL_CONTEXT [""] (CONV_TAC REAL_RAT_REDUCE_CONV),77;
      (real_lt:real->real->bool)
      ((sqrt:real->real)
      ((real_pow:real->num->real)
       ((real_div:real->real->real) ((real_of_num:num->real)4)
       ((real_of_num:num->real)5))
      2))
      ((real_of_num:num->real)1) [112]
        by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [POW_2_SQRT; REAL_LE_DIV; REAL_POS]),77,111;
      (real_le:real->real->bool)
      ((real_inv:real->real)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((sqrt:real->real)
      ((real_pow:real->num->real)
       ((real_div:real->real->real) ((real_of_num:num->real)4)
       ((real_of_num:num->real)5))
      2)) /\
      (real_lt:real->real->bool)
      ((sqrt:real->real)
      ((real_pow:real->num->real)
       ((real_div:real->real->real) ((real_of_num:num->real)4)
       ((real_of_num:num->real)5))
      2))
      ((real_of_num:num->real)1) [113]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),77,110,112;
      ?(y:real).
          (real_le:real->real->bool)
          ((real_inv:real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2)))
          (y:real) /\
          (real_lt:real->real->bool) (y:real)
          ((real_of_num:num->real)1) [114]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "sqrt((&4 / &5) pow 2)")),77,113;
      (real_lt:real->real->bool)
      ((real_inv:real->real)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1) [115]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_LET_TRANS),77,114;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_inv:real->real)
      ((sqrt:real->real) ((real_of_num:num->real)2))) /\
      (real_lt:real->real->bool)
      ((real_inv:real->real)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1) [116]
        by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [REAL_LT_INV_EQ; SQRT_POS_LT; REAL_OF_NUM_LT; ARITH]),77,115;
      ~((real_sub:real->real->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
        ((real_of_num:num->real)1) =
        (real_of_num:num->real)0) /\
      ~((real_add:real->real->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
        ((real_of_num:num->real)1) =
        (real_of_num:num->real)0) [117]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term "&0 < x /\\ x < &1 ==> ~(x - &1 = &0) /\\ ~(x + &1 = &0)"))),77,116;
      ((real_le:real->real->bool) ((real_of_num:num->real)0)
       ((real_pow:real->num->real)
        ((real_sub:real->real->real)
         ((real_inv:real->real)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
        ((real_of_num:num->real)1))
       2) /\
       ~((real_pow:real->num->real)
         ((real_sub:real->real->real)
          ((real_inv:real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2)))
         ((real_of_num:num->real)1))
         2 =
         (real_of_num:num->real)0)) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_pow:real->num->real)
       ((real_add:real->real->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       ((real_of_num:num->real)1))
      2) /\
      ~((real_pow:real->num->real)
        ((real_add:real->real->real)
         ((real_inv:real->real)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
        ((real_of_num:num->real)1))
        2 =
        (real_of_num:num->real)0) [118]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_POW_2; REAL_LE_SQUARE; REAL_ENTIRE]),77,117;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_pow:real->num->real)
       ((real_sub:real->real->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       ((real_of_num:num->real)1))
      2) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_pow:real->num->real)
       ((real_add:real->real->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       ((real_of_num:num->real)1))
      2) [119]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "&0 < x <=> &0 <= x /\\ ~(x = &0)")]),77,118;
      (ln:real->real)
      ((real_pow:real->num->real)
       ((real_sub:real->real->real)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2))
       ((real_of_num:num->real)1))
      2) =
      (ln:real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)4)) [120]
        by MIZ3_HOL_CONTEXT [""] (CONV_TAC REAL_RAT_REDUCE_CONV),77;
      (ln:real->real)
      ((real_pow:real->num->real)
       ((real_sub:real->real->real)
        ((real_pow:real->num->real)
         ((real_inv:real->real)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
        2)
       ((real_of_num:num->real)1))
      2) =
      (ln:real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)4)) [121]
        by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "inv(sqrt(&2)) pow 2 = &1 / &2") SUBST1_TAC),77,106,120;
      (ln:real->real)
      ((real_pow:real->num->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real)
         ((real_inv:real->real)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2))))
       ((real_of_num:num->real)1))
      2) =
      (ln:real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)4)) [122]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_POW_2]),77,121;
      (ln:real->real)
      ((real_pow:real->num->real)
       ((real_mul:real->real->real)
        ((real_sub:real->real->real)
         ((real_inv:real->real)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
        ((real_of_num:num->real)1))
       ((real_add:real->real->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       ((real_of_num:num->real)1)))
      2) =
      (ln:real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)4)) [123]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "(x - &1) * (x + &1) = x * x - &1")]),77,122;
      (ln:real->real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real)
        ((real_sub:real->real->real)
         ((real_inv:real->real)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
        ((real_of_num:num->real)1))
       2)
      ((real_pow:real->num->real)
       ((real_add:real->real->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       ((real_of_num:num->real)1))
      2)) =
      (ln:real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)4)) [124]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_POW_MUL]),77,123;
      (real_add:real->real->real)
      ((ln:real->real)
      ((real_pow:real->num->real)
       ((real_sub:real->real->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       ((real_of_num:num->real)1))
      2))
      ((ln:real->real)
      ((real_pow:real->num->real)
       ((real_add:real->real->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       ((real_of_num:num->real)1))
      2)) =
      (ln:real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)4)) [125] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "&0 < (inv(sqrt(&2)) - &1) pow 2 /\\\n                  &0 < (inv(sqrt (&2)) + &1) pow 2")
  (fun th -> SIMP_TAC [GSYM LN_MUL; th])),77,119,124;
      (real_add:real->real->real)
      ((real_add:real->real->real)
       ((ln:real->real)
       ((real_pow:real->num->real)
        ((real_sub:real->real->real)
         ((real_inv:real->real)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
        ((real_of_num:num->real)1))
       2))
      ((ln:real->real)
      ((real_pow:real->num->real)
       ((real_add:real->real->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       ((real_of_num:num->real)1))
      2))) =
      (real_add:real->real->real)
      ((ln:real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)4))) [126]
        by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),77,125;
      (real_add:real->real->real)
      ((real_add:real->real->real)
       ((ln:real->real)
       ((real_pow:real->num->real)
        ((real_sub:real->real->real)
         ((real_inv:real->real)
         ((sqrt:real->real) ((real_of_num:num->real)2)))
        ((real_of_num:num->real)1))
       2))
      ((ln:real->real)
      ((real_pow:real->num->real)
       ((real_add:real->real->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       ((real_of_num:num->real)1))
      2)))
      (other:real) =
      (real_add:real->real->real)
      ((ln:real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)4)))
      (other:real) [127] by MIZ3_HOL_BRANCHES [""] 1 (AP_THM_TAC),77,126;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_ADD_ASSOC]),77,127;
    !(n:num).
        (real_pow:real->num->real)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)16))
        (n:num) =
        (real_pow:real->num->real)
        ((real_inv:real->real) ((real_of_num:num->real)16))
        (n:num) [128]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [real_div; REAL_MUL_LID]),77;
    !(n:num).
        (real_pow:real->num->real)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)16))
        (n:num) =
        (real_inv:real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)16)
        (n:num)) [129]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_POW_INV]),77,128;
    !(n:num).
        (real_pow:real->num->real)
        ((real_pow:real->num->real)
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)2))
        4)
        (n:num) =
        (real_inv:real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)16)
        (n:num)) [130]
      by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),77,129;
    !(n:num).
        (real_pow:real->num->real)
        ((real_pow:real->num->real)
         ((real_pow:real->num->real)
          ((real_inv:real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2)))
         2)
        4)
        (n:num) =
        (real_inv:real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)16)
        (n:num)) [131]
      by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "inv(sqrt(&2)) pow 2 = &1 / &2") SUBST1_TAC),77,106,130;
    !(n:num).
        (real_pow:real->num->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
        ((2 * 4) * (n:num)) =
        (real_inv:real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)16)
        (n:num)) [132]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_POW_POW]),77,131;
    !(n:num).
        (real_pow:real->num->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
        (8 * (n:num)) =
        (real_inv:real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)16)
        (n:num)) [133]
      by MIZ3_HOL_BRANCHES [""] 1 (SUBST1_TAC (SYM (NUM_REDUCE_CONV (parse_term "2 * 4")))),77,132;
    !(x:real).
        (real_pow:real->num->real) (x:real) 5 =
        (real_mul:real->real->real) (x:real)
        ((real_pow:real->num->real) (x:real) 4) [134]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [GSYM (CONJUNCT2 real_pow); ARITH]),77;
    !(x:real).
        (real_pow:real->num->real) (x:real) 6 =
        (real_pow:real->num->real)
        ((real_pow:real->num->real) (x:real) 2)
        3 [135]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [REAL_POW_POW; ARITH]),77;
    !(x:real).
        (real_pow:real->num->real) (x:real) 4 =
        (real_pow:real->num->real)
        ((real_pow:real->num->real) (x:real) 2)
        2 [136]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [REAL_POW_POW; ARITH]),77;
    (suminf:(num->real)->real)
    (\(n:num).
         (real_mul:real->real->real)
         ((real_inv:real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)16)
         (n:num)))
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_div:real->real->real) ((real_of_num:num->real)4)
            ((real_of_num:num->real)(8 * (n:num) + 1)))
           ((real_div:real->real->real) ((real_of_num:num->real)2)
           ((real_of_num:num->real)(8 * (n:num) + 4))))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)(8 * (n:num) + 5))))
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)(8 * (n:num) + 6))))) =
    (real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_add:real->real->real)
     ((atn:real->real) ((real_of_num:num->real)2))
    ((atn:real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2))))
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)(8 * (n:num) + 1))))
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)(8 * (n:num) + 4)))))
              ((real_mul:real->real->real) ((real_of_num:num->real)1)
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(8 * (n:num) + 5)))))
             ((real_mul:real->real->real) ((real_of_num:num->real)1)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(8 * (n:num) + 6)))))) sums
        (pi:real) [137]
    proof
      assume (suminf:(num->real)->real)
             (\(n:num).
                  (real_mul:real->real->real)
                  ((real_inv:real->real)
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)16)
                  (n:num)))
                  ((real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_div:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_of_num:num->real)(8 * (n:num) + 1)))
                    ((real_div:real->real->real)
                     ((real_of_num:num->real)2)
                    ((real_of_num:num->real)(8 * (n:num) + 4))))
                   ((real_div:real->real->real)
                    ((real_of_num:num->real)1)
                   ((real_of_num:num->real)(8 * (n:num) + 5))))
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)1)
                  ((real_of_num:num->real)(8 * (n:num) + 6))))) =
             (real_mul:real->real->real) ((real_of_num:num->real)2)
             ((real_add:real->real->real)
              ((atn:real->real) ((real_of_num:num->real)2))
             ((atn:real->real)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)2)))) [138];
      !(n:num).
          (n:num) >= 0
          ==> (real_le:real->real->bool)
              ((real_abs:real->real)
              ((\(n:num).
                    (real_mul:real->real->real)
                    ((real_inv:real->real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)16)
                    (n:num)))
                    ((real_sub:real->real->real)
                     ((real_sub:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_div:real->real->real)
                        ((real_of_num:num->real)4)
                       ((real_of_num:num->real)(8 * (n:num) + 1)))
                      ((real_div:real->real->real)
                       ((real_of_num:num->real)2)
                      ((real_of_num:num->real)(8 * (n:num) + 4))))
                     ((real_div:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_of_num:num->real)(8 * (n:num) + 5))))
                    ((real_div:real->real->real)
                     ((real_of_num:num->real)1)
                    ((real_of_num:num->real)(8 * (n:num) + 6)))))
              (n:num)))
              ((\(n:num).
                    (real_div:real->real->real)
                    ((real_of_num:num->real)8)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)16)
                    (n:num)))
              (n:num)) [139]
      proof
        let n be num;
        (n:num) >= 0
        ==> (real_le:real->real->bool)
            ((real_abs:real->real)
            ((\(n:num).
                  (real_mul:real->real->real)
                  ((real_inv:real->real)
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)16)
                  (n:num)))
                  ((real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_div:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_of_num:num->real)(8 * (n:num) + 1)))
                    ((real_div:real->real->real)
                     ((real_of_num:num->real)2)
                    ((real_of_num:num->real)(8 * (n:num) + 4))))
                   ((real_div:real->real->real)
                    ((real_of_num:num->real)1)
                   ((real_of_num:num->real)(8 * (n:num) + 5))))
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)1)
                  ((real_of_num:num->real)(8 * (n:num) + 6)))))
            (n:num)))
            ((\(n:num).
                  (real_div:real->real->real)
                  ((real_of_num:num->real)8)
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)16)
                  (n:num)))
            (n:num)) [140]
        proof
          assume (n:num) >= 0 [141];
          1 <= 8 * (n:num) + 1 [142]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),77,138,141;
          (real_le:real->real->bool) ((real_of_num:num->real)1)
          ((real_of_num:num->real)(8 * (n:num) + 1)) [143]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_LE]),77,138,141,142;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)1) /\
          (real_le:real->real->bool) ((real_of_num:num->real)1)
          ((real_of_num:num->real)(8 * (n:num) + 1)) [144]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),77,138,141,143;
          (real_le:real->real->bool)
          ((real_inv:real->real)
          ((real_of_num:num->real)(8 * (n:num) + 1)))
          ((real_inv:real->real) ((real_of_num:num->real)1)) [145]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),77,138,141,144;
          1 <= 8 * (n:num) + 4 [146]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),77,138,141;
          (real_le:real->real->bool) ((real_of_num:num->real)1)
          ((real_of_num:num->real)(8 * (n:num) + 4)) [147]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_LE]),77,138,141,146;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)1) /\
          (real_le:real->real->bool) ((real_of_num:num->real)1)
          ((real_of_num:num->real)(8 * (n:num) + 4)) [148]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),77,138,141,147;
          (real_le:real->real->bool)
          ((real_inv:real->real)
          ((real_of_num:num->real)(8 * (n:num) + 4)))
          ((real_inv:real->real) ((real_of_num:num->real)1)) [149]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),77,138,141,148;
          1 <= 8 * (n:num) + 5 [150]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),77,138,141;
          (real_le:real->real->bool) ((real_of_num:num->real)1)
          ((real_of_num:num->real)(8 * (n:num) + 5)) [151]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_LE]),77,138,141,150;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)1) /\
          (real_le:real->real->bool) ((real_of_num:num->real)1)
          ((real_of_num:num->real)(8 * (n:num) + 5)) [152]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),77,138,141,151;
          (real_le:real->real->bool)
          ((real_inv:real->real)
          ((real_of_num:num->real)(8 * (n:num) + 5)))
          ((real_inv:real->real) ((real_of_num:num->real)1)) [153]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),77,138,141,152;
          1 <= 8 * (n:num) + 6 [154]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),77,138,141;
          (real_le:real->real->bool) ((real_of_num:num->real)1)
          ((real_of_num:num->real)(8 * (n:num) + 6)) [155]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_LE]),77,138,141,154;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)1) /\
          (real_le:real->real->bool) ((real_of_num:num->real)1)
          ((real_of_num:num->real)(8 * (n:num) + 6)) [156]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),77,138,141,155;
          (real_le:real->real->bool)
          ((real_inv:real->real)
          ((real_of_num:num->real)(8 * (n:num) + 6)))
          ((real_inv:real->real) ((real_of_num:num->real)1)) [157]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),77,138,141,156;
          (real_le:real->real->bool)
          ((real_inv:real->real)
          ((real_of_num:num->real)(8 * (n:num) + 1)))
          ((real_inv:real->real) ((real_of_num:num->real)1)) /\
          (real_le:real->real->bool)
          ((real_inv:real->real)
          ((real_of_num:num->real)(8 * (n:num) + 4)))
          ((real_inv:real->real) ((real_of_num:num->real)1)) /\
          (real_le:real->real->bool)
          ((real_inv:real->real)
          ((real_of_num:num->real)(8 * (n:num) + 5)))
          ((real_inv:real->real) ((real_of_num:num->real)1)) /\
          (real_le:real->real->bool)
          ((real_inv:real->real)
          ((real_of_num:num->real)(8 * (n:num) + 6)))
          ((real_inv:real->real) ((real_of_num:num->real)1)) [158]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 4 (REPEAT CONJ_TAC),77,138,141,145,149,153,157;
          (real_le:real->real->bool)
          ((real_inv:real->real)
          ((real_of_num:num->real)(8 * (n:num) + 1)))
          ((real_of_num:num->real)1) /\
          (real_le:real->real->bool)
          ((real_inv:real->real)
          ((real_of_num:num->real)(8 * (n:num) + 4)))
          ((real_of_num:num->real)1) /\
          (real_le:real->real->bool)
          ((real_inv:real->real)
          ((real_of_num:num->real)(8 * (n:num) + 5)))
          ((real_of_num:num->real)1) /\
          (real_le:real->real->bool)
          ((real_inv:real->real)
          ((real_of_num:num->real)(8 * (n:num) + 6)))
          ((real_of_num:num->real)1) [159]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBST1_TAC (SYM REAL_INV_1)),77,138,141,158;
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_inv:real->real)
          ((real_of_num:num->real)(8 * (n:num) + 1))))
          ((real_of_num:num->real)1) /\
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_inv:real->real)
          ((real_of_num:num->real)(8 * (n:num) + 4))))
          ((real_of_num:num->real)1) /\
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_inv:real->real)
          ((real_of_num:num->real)(8 * (n:num) + 5))))
          ((real_of_num:num->real)1) /\
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_inv:real->real)
          ((real_of_num:num->real)(8 * (n:num) + 6))))
          ((real_of_num:num->real)1) [160]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_INV; REAL_ABS_NUM]),77,138,141,159;
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real) ((real_of_num:num->real)4)
             ((real_inv:real->real)
             ((real_of_num:num->real)(8 * (n:num) + 1))))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_inv:real->real)
            ((real_of_num:num->real)(8 * (n:num) + 4)))))
           ((real_mul:real->real->real) ((real_of_num:num->real)1)
           ((real_inv:real->real)
           ((real_of_num:num->real)(8 * (n:num) + 5)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)1)
          ((real_inv:real->real)
          ((real_of_num:num->real)(8 * (n:num) + 6))))))
          ((real_of_num:num->real)8) [161]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "abs(v) <= &1 /\\ abs(w) <= &1 /\\ abs(x) <= &1 /\\ abs(y) <= &1\n        ==> abs(&4 * v - &2 * w - &1 * x - &1 * y) <= &8"))),77,138,141,160;
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real) ((real_of_num:num->real)4)
             ((real_inv:real->real)
             ((real_of_num:num->real)(8 * (n:num) + 1))))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_inv:real->real)
            ((real_of_num:num->real)(8 * (n:num) + 4)))))
           ((real_mul:real->real->real) ((real_of_num:num->real)1)
           ((real_inv:real->real)
           ((real_of_num:num->real)(8 * (n:num) + 5)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)1)
          ((real_inv:real->real)
          ((real_of_num:num->real)(8 * (n:num) + 6))))))
          ((real_of_num:num->real)8) /\
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_inv:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num))))
          ((real_inv:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num))) [162]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_INV; REAL_ABS_POW; REAL_ABS_NUM; REAL_LE_REFL]),77,138,141,161;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real) ((real_of_num:num->real)4)
             ((real_inv:real->real)
             ((real_of_num:num->real)(8 * (n:num) + 1))))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_inv:real->real)
            ((real_of_num:num->real)(8 * (n:num) + 4)))))
           ((real_mul:real->real->real) ((real_of_num:num->real)1)
           ((real_inv:real->real)
           ((real_of_num:num->real)(8 * (n:num) + 5)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)1)
          ((real_inv:real->real)
          ((real_of_num:num->real)(8 * (n:num) + 6)))))) /\
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real) ((real_of_num:num->real)4)
             ((real_inv:real->real)
             ((real_of_num:num->real)(8 * (n:num) + 1))))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_inv:real->real)
            ((real_of_num:num->real)(8 * (n:num) + 4)))))
           ((real_mul:real->real->real) ((real_of_num:num->real)1)
           ((real_inv:real->real)
           ((real_of_num:num->real)(8 * (n:num) + 5)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)1)
          ((real_inv:real->real)
          ((real_of_num:num->real)(8 * (n:num) + 6))))))
          ((real_of_num:num->real)8) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_abs:real->real)
          ((real_inv:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num)))) /\
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_inv:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num))))
          ((real_inv:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num))) [163]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_POS]),77,138,141,162;
          (real_le:real->real->bool)
          ((real_mul:real->real->real)
           ((real_abs:real->real)
           ((real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_sub:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((real_inv:real->real)
              ((real_of_num:num->real)(8 * (n:num) + 1))))
             ((real_mul:real->real->real) ((real_of_num:num->real)2)
             ((real_inv:real->real)
             ((real_of_num:num->real)(8 * (n:num) + 4)))))
            ((real_mul:real->real->real) ((real_of_num:num->real)1)
            ((real_inv:real->real)
            ((real_of_num:num->real)(8 * (n:num) + 5)))))
           ((real_mul:real->real->real) ((real_of_num:num->real)1)
           ((real_inv:real->real)
           ((real_of_num:num->real)(8 * (n:num) + 6))))))
          ((real_abs:real->real)
          ((real_inv:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_inv:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num)))) [164]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL2),77,138,141,163;
          (real_le:real->real->bool)
          ((real_mul:real->real->real)
           ((real_abs:real->real)
           ((real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_sub:real->real->real)
              ((real_div:real->real->real) ((real_of_num:num->real)4)
              ((real_of_num:num->real)(8 * (n:num) + 1)))
             ((real_div:real->real->real) ((real_of_num:num->real)2)
             ((real_of_num:num->real)(8 * (n:num) + 4))))
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)(8 * (n:num) + 5))))
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)(8 * (n:num) + 6)))))
          ((real_abs:real->real)
          ((real_inv:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num)))))
          ((real_div:real->real->real) ((real_of_num:num->real)8)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num))) [165]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [real_div]),77,138,141,164;
          (real_le:real->real->bool)
          ((real_mul:real->real->real)
           ((real_abs:real->real)
           ((real_inv:real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)16)
           (n:num))))
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_div:real->real->real) ((real_of_num:num->real)4)
             ((real_of_num:num->real)(8 * (n:num) + 1)))
            ((real_div:real->real->real) ((real_of_num:num->real)2)
            ((real_of_num:num->real)(8 * (n:num) + 4))))
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)(8 * (n:num) + 5))))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)(8 * (n:num) + 6))))))
          ((real_div:real->real->real) ((real_of_num:num->real)8)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num))) [166]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM]),77,138,141,165;
        qed
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_MUL; GSYM REAL_ABS_POW; REAL_ABS_NUM])),77,138,141,166;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC)),77,138,140;
      ?(N:num).
          !(n:num).
              (n:num) >= (N:num)
              ==> (real_le:real->real->bool)
                  ((real_abs:real->real)
                  ((\(n:num).
                        (real_mul:real->real->real)
                        ((real_inv:real->real)
                        ((real_pow:real->num->real)
                         ((real_of_num:num->real)16)
                        (n:num)))
                        ((real_sub:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_div:real->real->real)
                            ((real_of_num:num->real)4)
                           ((real_of_num:num->real)(8 * (n:num) + 1)))
                          ((real_div:real->real->real)
                           ((real_of_num:num->real)2)
                          ((real_of_num:num->real)(8 * (n:num) + 4))))
                         ((real_div:real->real->real)
                          ((real_of_num:num->real)1)
                         ((real_of_num:num->real)(8 * (n:num) + 5))))
                        ((real_div:real->real->real)
                         ((real_of_num:num->real)1)
                        ((real_of_num:num->real)(8 * (n:num) + 6)))))
                  (n:num)))
                  ((\(n:num).
                        (real_div:real->real->real)
                        ((real_of_num:num->real)8)
                        ((real_pow:real->num->real)
                         ((real_of_num:num->real)16)
                        (n:num)))
                  (n:num)) [167]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "0"))),77,138,139;
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_inv:real->real) ((real_of_num:num->real)16)))
      ((real_of_num:num->real)1) [168]
        by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC REAL_RAT_REDUCE_CONV),77,138;
      (\(n:num).
           (real_pow:real->num->real)
           ((real_inv:real->real) ((real_of_num:num->real)16))
           (n:num)) sums
      (real_inv:real->real)
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
      ((real_inv:real->real) ((real_of_num:num->real)16))) [169]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GP),77,138,168;
      (\(n:num).
           (real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real)
            ((real_inv:real->real) ((real_of_num:num->real)16))
           (n:num))) sums
      (real_mul:real->real->real) ((real_of_num:num->real)8)
      ((real_inv:real->real)
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
      ((real_inv:real->real) ((real_of_num:num->real)16)))) [170]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SER_CMUL),77,138,169;
      (\(n:num).
           (real_div:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) ((real_of_num:num->real)16)
           (n:num))) sums
      (real_div:real->real->real) ((real_of_num:num->real)8)
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
      ((real_inv:real->real) ((real_of_num:num->real)16))) [171]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [real_div; GSYM REAL_POW_INV]),77,138,170;
      ?(s:real).
          (\(n:num).
               (real_div:real->real->real) ((real_of_num:num->real)8)
               ((real_pow:real->num->real) ((real_of_num:num->real)16)
               (n:num))) sums
          (s:real) [172]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "&8 / (&1 - inv(&16))")),77,138,171;
      (summable:(num->real)->bool)
      (\(n:num).
           (real_div:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) ((real_of_num:num->real)16)
           (n:num))) [173]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [summable]),77,138,172;
      (?(N:num).
           !(n:num).
               (n:num) >= (N:num)
               ==> (real_le:real->real->bool)
                   ((real_abs:real->real)
                   ((\(n:num).
                         (real_mul:real->real->real)
                         ((real_inv:real->real)
                         ((real_pow:real->num->real)
                          ((real_of_num:num->real)16)
                         (n:num)))
                         ((real_sub:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_sub:real->real->real)
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)4)
                            ((real_of_num:num->real)(8 * (n:num) + 1)))
                           ((real_div:real->real->real)
                            ((real_of_num:num->real)2)
                           ((real_of_num:num->real)(8 * (n:num) + 4))))
                          ((real_div:real->real->real)
                           ((real_of_num:num->real)1)
                          ((real_of_num:num->real)(8 * (n:num) + 5))))
                         ((real_div:real->real->real)
                          ((real_of_num:num->real)1)
                         ((real_of_num:num->real)(8 * (n:num) + 6)))))
                   (n:num)))
                   ((\(n:num).
                         (real_div:real->real->real)
                         ((real_of_num:num->real)8)
                         ((real_pow:real->num->real)
                          ((real_of_num:num->real)16)
                         (n:num)))
                   (n:num))) /\
      (summable:(num->real)->bool)
      (\(n:num).
           (real_div:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real) ((real_of_num:num->real)16)
           (n:num))) [174]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC)),77,138,167,173;
      ?(g:num->real).
          (?(N:num).
               !(n:num).
                   (n:num) >= (N:num)
                   ==> (real_le:real->real->bool)
                       ((real_abs:real->real)
                       ((\(n:num).
                             (real_mul:real->real->real)
                             ((real_inv:real->real)
                             ((real_pow:real->num->real)
                              ((real_of_num:num->real)16)
                             (n:num)))
                             ((real_sub:real->real->real)
                              ((real_sub:real->real->real)
                               ((real_sub:real->real->real)
                                ((real_div:real->real->real)
                                 ((real_of_num:num->real)4)
                                ((real_of_num:num->real)
                                (8 * (n:num) +
                                 1)))
                               ((real_div:real->real->real)
                                ((real_of_num:num->real)2)
                               ((real_of_num:num->real)
                               (8 * (n:num) +
                                4))))
                              ((real_div:real->real->real)
                               ((real_of_num:num->real)1)
                              ((real_of_num:num->real)
                              (8 * (n:num) + 5))))
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)1)
                             ((real_of_num:num->real)(8 * (n:num) + 6)))))
                       (n:num)))
                       ((g:num->real) (n:num))) /\
          (summable:(num->real)->bool) (g:num->real) [175]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "\\n. &8 / &16 pow n"))),77,138,174;
      (summable:(num->real)->bool)
      (\(n:num).
           (real_mul:real->real->real)
           ((real_inv:real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)16)
           (n:num)))
           ((real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_sub:real->real->real)
              ((real_div:real->real->real) ((real_of_num:num->real)4)
              ((real_of_num:num->real)(8 * (n:num) + 1)))
             ((real_div:real->real->real) ((real_of_num:num->real)2)
             ((real_of_num:num->real)(8 * (n:num) + 4))))
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)(8 * (n:num) + 5))))
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)(8 * (n:num) + 6))))) [176]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SER_COMPAR),77,138,175;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)) [177]
        by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC REAL_RAT_REDUCE_CONV),77,138;
      (real_lt:real->real->bool)
      ((atn:real->real) ((real_of_num:num->real)0))
      ((atn:real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))) [178]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC ATN_MONO_LT),77,138,177;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((atn:real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))) [179]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SUBST1_TAC (SYM ATN_0)),77,138,178;
      (real_lt:real->real->bool)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))
      ((real_of_num:num->real)1) [180]
        by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC REAL_RAT_REDUCE_CONV),77,138;
      (real_lt:real->real->bool)
      ((atn:real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)))
      ((real_div:real->real->real) (pi:real)
      ((real_of_num:num->real)4)) [181]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC ATN_LT_PI4_POS),77,138,180;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((atn:real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))) /\
      (real_lt:real->real->bool)
      ((atn:real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)))
      ((real_div:real->real->real) (pi:real)
      ((real_of_num:num->real)4)) [182]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),77,138,179,181;
      (real_lt:real->real->bool)
      ((real_neg:real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_div:real->real->real) (pi:real)
      ((real_of_num:num->real)4))))
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((real_div:real->real->real) (pi:real)
       ((real_of_num:num->real)4)))
      ((atn:real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)))) /\
      (real_lt:real->real->bool)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((real_div:real->real->real) (pi:real)
       ((real_of_num:num->real)4)))
      ((atn:real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))))
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_div:real->real->real) (pi:real)
      ((real_of_num:num->real)4))) [183]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "&0 < x /\\ x < p4\n    ==> --(&2 * p4) < &2 * p4 - x /\\ &2 * p4 - x < &2 * p4"))),77,138,182;
      (real_lt:real->real->bool)
      ((real_neg:real->real)
      ((real_div:real->real->real) (pi:real)
      ((real_of_num:num->real)2)))
      ((real_sub:real->real->real)
       ((real_div:real->real->real) (pi:real)
       ((real_of_num:num->real)2))
      ((atn:real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)))) /\
      (real_lt:real->real->bool)
      ((real_sub:real->real->real)
       ((real_div:real->real->real) (pi:real)
       ((real_of_num:num->real)2))
      ((atn:real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))))
      ((real_div:real->real->real) (pi:real)
      ((real_of_num:num->real)2)) [184]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [PI2_PI4]),77,138,183;
      (atn:real->real)
      ((tan:real->real)
      ((real_sub:real->real->real)
       ((real_div:real->real->real) (pi:real)
       ((real_of_num:num->real)2))
      ((atn:real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))))) =
      (real_sub:real->real->real)
      ((real_div:real->real->real) (pi:real)
      ((real_of_num:num->real)2))
      ((atn:real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))) [185]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC TAN_ATN),77,138,184;
      (atn:real->real)
      ((tan:real->real)
      ((real_sub:real->real->real)
       ((real_div:real->real->real) (pi:real)
       ((real_of_num:num->real)2))
      ((atn:real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))))) =
      (atn:real->real) ((real_of_num:num->real)2)
      ==> (real_add:real->real->real)
          ((atn:real->real) ((real_of_num:num->real)2))
          ((atn:real->real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2))) =
          (real_div:real->real->real) (pi:real)
          ((real_of_num:num->real)2) [186]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "(a = d - c) ==> (a = b) ==> (b + c = d)"))),77,138,185;
      (tan:real->real)
      ((real_sub:real->real->real)
       ((real_div:real->real->real) (pi:real)
       ((real_of_num:num->real)2))
      ((atn:real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)))) =
      (real_of_num:num->real)2
      ==> (real_add:real->real->real)
          ((atn:real->real) ((real_of_num:num->real)2))
          ((atn:real->real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2))) =
          (real_div:real->real->real) (pi:real)
          ((real_of_num:num->real)2) [187]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "atn")))),77,138,186;
      (tan:real->real)
      ((real_sub:real->real->real)
       ((real_div:real->real->real) (pi:real)
       ((real_of_num:num->real)2))
      ((atn:real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)))) =
      (real_inv:real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))
      ==> (real_add:real->real->real)
          ((atn:real->real) ((real_of_num:num->real)2))
          ((atn:real->real)
          ((real_inv:real->real) ((real_of_num:num->real)2))) =
          (real_div:real->real->real) (pi:real)
          ((real_of_num:num->real)2) [188]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),77,138,187;
      (tan:real->real)
      ((real_sub:real->real->real)
       ((real_div:real->real->real) (pi:real)
       ((real_of_num:num->real)2))
      ((atn:real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)))) =
      (real_inv:real->real)
      ((tan:real->real)
      ((atn:real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))))
      ==> (real_add:real->real->real)
          ((atn:real->real) ((real_of_num:num->real)2))
          ((atn:real->real)
          ((real_inv:real->real) ((real_of_num:num->real)2))) =
          (real_div:real->real->real) (pi:real)
          ((real_of_num:num->real)2) [189]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ATN_TAN]),77,138,188;
      (real_add:real->real->real)
      ((atn:real->real) ((real_of_num:num->real)2))
      ((atn:real->real)
      ((real_inv:real->real) ((real_of_num:num->real)2))) =
      (real_div:real->real->real) (pi:real) ((real_of_num:num->real)2) [190]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPEC (parse_term "atn(&1 / &2)") TAN_COT)),77,138,189;
      (real_mul:real->real->real)
      ((real_add:real->real->real)
       ((atn:real->real) ((real_of_num:num->real)2))
      ((atn:real->real)
      ((real_inv:real->real) ((real_of_num:num->real)2))))
      ((real_of_num:num->real)2) =
      (pi:real) [191]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [GSYM REAL_EQ_RDIV_EQ; REAL_OF_NUM_LT; ARITH]),77,138,190;
      (real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_add:real->real->real)
       ((atn:real->real) ((real_of_num:num->real)2))
      ((atn:real->real)
      ((real_inv:real->real) ((real_of_num:num->real)2)))) =
      (pi:real) [192]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),77,138,191;
      ((\(n:num).
            (real_mul:real->real->real)
            ((real_inv:real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)16)
            (n:num)))
            ((real_sub:real->real->real)
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)4)
               ((real_inv:real->real)
               ((real_of_num:num->real)(8 * (n:num) + 1))))
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_inv:real->real)
              ((real_of_num:num->real)(8 * (n:num) + 4)))))
             ((real_inv:real->real)
             ((real_of_num:num->real)(8 * (n:num) + 5))))
            ((real_inv:real->real)
            ((real_of_num:num->real)(8 * (n:num) + 6))))) sums
       (real_mul:real->real->real) ((real_of_num:num->real)2)
       ((real_add:real->real->real)
        ((atn:real->real) ((real_of_num:num->real)2))
       ((atn:real->real)
       ((real_inv:real->real) ((real_of_num:num->real)2))))) =
      ((\(n:num).
            (real_mul:real->real->real)
            ((real_inv:real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)16)
            (n:num)))
            ((real_sub:real->real->real)
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)4)
               ((real_inv:real->real)
               ((real_of_num:num->real)(8 * (n:num) + 1))))
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_inv:real->real)
              ((real_of_num:num->real)(8 * (n:num) + 4)))))
             ((real_inv:real->real)
             ((real_of_num:num->real)(8 * (n:num) + 5))))
            ((real_inv:real->real)
            ((real_of_num:num->real)(8 * (n:num) + 6))))) sums
       (pi:real)) [193]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),77,138,192;
      ((\(n:num).
            (real_mul:real->real->real)
            ((real_inv:real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)16)
            (n:num)))
            ((real_sub:real->real->real)
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_div:real->real->real) ((real_of_num:num->real)4)
               ((real_of_num:num->real)(8 * (n:num) + 1)))
              ((real_div:real->real->real) ((real_of_num:num->real)2)
              ((real_of_num:num->real)(8 * (n:num) + 4))))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(8 * (n:num) + 5))))
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)(8 * (n:num) + 6))))) sums
       (real_mul:real->real->real) ((real_of_num:num->real)2)
       ((real_add:real->real->real)
        ((atn:real->real) ((real_of_num:num->real)2))
       ((atn:real->real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2))))) =
      ((\(n:num).
            (real_mul:real->real->real)
            ((real_inv:real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)16)
            (n:num)))
            ((real_sub:real->real->real)
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)4)
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)(8 * (n:num) + 1))))
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(8 * (n:num) + 4)))))
             ((real_mul:real->real->real) ((real_of_num:num->real)1)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(8 * (n:num) + 5)))))
            ((real_mul:real->real->real) ((real_of_num:num->real)1)
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)(8 * (n:num) + 6)))))) sums
       (pi:real)) [194]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [real_div; REAL_MUL_LID]),77,138,193;
      (\(n:num).
           (real_mul:real->real->real)
           ((real_inv:real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)16)
           (n:num)))
           ((real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_sub:real->real->real)
              ((real_div:real->real->real) ((real_of_num:num->real)4)
              ((real_of_num:num->real)(8 * (n:num) + 1)))
             ((real_div:real->real->real) ((real_of_num:num->real)2)
             ((real_of_num:num->real)(8 * (n:num) + 4))))
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)(8 * (n:num) + 5))))
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)(8 * (n:num) + 6))))) sums
      (real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_add:real->real->real)
       ((atn:real->real) ((real_of_num:num->real)2))
      ((atn:real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))))
      ==> (\(n:num).
               (real_mul:real->real->real)
               ((real_inv:real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)16)
               (n:num)))
               ((real_sub:real->real->real)
                ((real_sub:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)4)
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)1)
                  ((real_of_num:num->real)(8 * (n:num) + 1))))
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)2)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)(8 * (n:num) + 4)))))
                ((real_mul:real->real->real) ((real_of_num:num->real)1)
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)(8 * (n:num) + 5)))))
               ((real_mul:real->real->real) ((real_of_num:num->real)1)
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)(8 * (n:num) + 6)))))) sums
          (pi:real) [195]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC EQ_IMP),77,138,194;
      (\(n:num).
           (real_mul:real->real->real)
           ((real_inv:real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)16)
           (n:num)))
           ((real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_sub:real->real->real)
              ((real_div:real->real->real) ((real_of_num:num->real)4)
              ((real_of_num:num->real)(8 * (n:num) + 1)))
             ((real_div:real->real->real) ((real_of_num:num->real)2)
             ((real_of_num:num->real)(8 * (n:num) + 4))))
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)(8 * (n:num) + 5))))
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)(8 * (n:num) + 6))))) sums
      (suminf:(num->real)->real)
      (\(n:num).
           (real_mul:real->real->real)
           ((real_inv:real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)16)
           (n:num)))
           ((real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_sub:real->real->real)
              ((real_div:real->real->real) ((real_of_num:num->real)4)
              ((real_of_num:num->real)(8 * (n:num) + 1)))
             ((real_div:real->real->real) ((real_of_num:num->real)2)
             ((real_of_num:num->real)(8 * (n:num) + 4))))
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)(8 * (n:num) + 5))))
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)(8 * (n:num) + 6)))))
      ==> (\(n:num).
               (real_mul:real->real->real)
               ((real_inv:real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)16)
               (n:num)))
               ((real_sub:real->real->real)
                ((real_sub:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)4)
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)1)
                  ((real_of_num:num->real)(8 * (n:num) + 1))))
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)2)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)(8 * (n:num) + 4)))))
                ((real_mul:real->real->real) ((real_of_num:num->real)1)
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)(8 * (n:num) + 5)))))
               ((real_mul:real->real->real) ((real_of_num:num->real)1)
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)(8 * (n:num) + 6)))))) sums
          (pi:real) [196]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),77,138,195;
      (summable:(num->real)->bool)
      (\(n:num).
           (real_mul:real->real->real)
           ((real_inv:real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)16)
           (n:num)))
           ((real_sub:real->real->real)
            ((real_sub:real->real->real)
             ((real_sub:real->real->real)
              ((real_div:real->real->real) ((real_of_num:num->real)4)
              ((real_of_num:num->real)(8 * (n:num) + 1)))
             ((real_div:real->real->real) ((real_of_num:num->real)2)
             ((real_of_num:num->real)(8 * (n:num) + 4))))
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)(8 * (n:num) + 5))))
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)(8 * (n:num) + 6)))))
      ==> (\(n:num).
               (real_mul:real->real->real)
               ((real_inv:real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)16)
               (n:num)))
               ((real_sub:real->real->real)
                ((real_sub:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)4)
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)1)
                  ((real_of_num:num->real)(8 * (n:num) + 1))))
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)2)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)(8 * (n:num) + 4)))))
                ((real_mul:real->real->real) ((real_of_num:num->real)1)
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)(8 * (n:num) + 5)))))
               ((real_mul:real->real->real) ((real_of_num:num->real)1)
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)(8 * (n:num) + 6)))))) sums
          (pi:real) [197]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP SUMMABLE_SUM))),77,138,196;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "summable\n      (\\n. inv (&16 pow n) *\n           (&4 / &(8 * n + 1) -\n            &2 / &(8 * n + 4) -\n            &1 / &(8 * n + 5) -\n            &1 / &(8 * n + 6)))")
  MP_TAC),77,138,176,197;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_mul:real->real->real)
         ((real_inv:real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)16)
         (n:num)))
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_div:real->real->real) ((real_of_num:num->real)4)
            ((real_of_num:num->real)(8 * (n:num) + 1)))
           ((real_div:real->real->real) ((real_of_num:num->real)2)
           ((real_of_num:num->real)(8 * (n:num) + 4))))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)(8 * (n:num) + 5))))
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)(8 * (n:num) + 6))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_add:real->real->real)
     ((atn:real->real) ((real_of_num:num->real)2))
    ((atn:real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2))))) =
    (real_of_num:num->real)0
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)(8 * (n:num) + 1))))
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)(8 * (n:num) + 4)))))
              ((real_mul:real->real->real) ((real_of_num:num->real)1)
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(8 * (n:num) + 5)))))
             ((real_mul:real->real->real) ((real_of_num:num->real)1)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(8 * (n:num) + 6)))))) sums
        (pi:real) [198]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_SUB_0]),77,137;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_mul:real->real->real)
         ((real_inv:real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)16)
         (n:num)))
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((real_inv:real->real)
            ((real_of_num:num->real)(8 * (n:num) + 1))))
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_inv:real->real)
           ((real_of_num:num->real)(8 * (n:num) + 4)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)1)
          ((real_inv:real->real)
          ((real_of_num:num->real)(8 * (n:num) + 5)))))
         ((real_mul:real->real->real) ((real_of_num:num->real)1)
         ((real_inv:real->real)
         ((real_of_num:num->real)(8 * (n:num) + 6)))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_add:real->real->real)
     ((atn:real->real) ((real_of_num:num->real)2))
    ((atn:real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2))))) =
    (real_of_num:num->real)0
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)(8 * (n:num) + 1))))
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)(8 * (n:num) + 4)))))
              ((real_mul:real->real->real) ((real_of_num:num->real)1)
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(8 * (n:num) + 5)))))
             ((real_mul:real->real->real) ((real_of_num:num->real)1)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(8 * (n:num) + 6)))))) sums
        (pi:real) [199]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM real_div]),77,198;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real)
            ((real_inv:real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)16)
            (n:num)))
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_inv:real->real)
           ((real_of_num:num->real)(8 * (n:num) + 1)))))
          ((real_mul:real->real->real)
           ((real_inv:real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)16)
           (n:num)))
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_inv:real->real)
          ((real_of_num:num->real)(8 * (n:num) + 4))))))
         ((real_mul:real->real->real)
          ((real_inv:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num)))
         ((real_mul:real->real->real) ((real_of_num:num->real)1)
         ((real_inv:real->real)
         ((real_of_num:num->real)(8 * (n:num) + 5))))))
         ((real_mul:real->real->real)
          ((real_inv:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num)))
         ((real_mul:real->real->real) ((real_of_num:num->real)1)
         ((real_inv:real->real)
         ((real_of_num:num->real)(8 * (n:num) + 6)))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_add:real->real->real)
     ((atn:real->real) ((real_of_num:num->real)2))
    ((atn:real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2))))) =
    (real_of_num:num->real)0
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)(8 * (n:num) + 1))))
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)(8 * (n:num) + 4)))))
              ((real_mul:real->real->real) ((real_of_num:num->real)1)
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(8 * (n:num) + 5)))))
             ((real_mul:real->real->real) ((real_of_num:num->real)1)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(8 * (n:num) + 6)))))) sums
        (pi:real) [200]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_SUB_LDISTRIB]),77,199;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real)
            ((real_inv:real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)16)
            (n:num)))
           ((real_inv:real->real)
           ((real_of_num:num->real)(8 * (n:num) + 1)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_mul:real->real->real)
           ((real_inv:real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)16)
           (n:num)))
          ((real_inv:real->real)
          ((real_of_num:num->real)(8 * (n:num) + 4))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)1)
         ((real_mul:real->real->real)
          ((real_inv:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num)))
         ((real_inv:real->real)
         ((real_of_num:num->real)(8 * (n:num) + 5))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)1)
         ((real_mul:real->real->real)
          ((real_inv:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num)))
         ((real_inv:real->real)
         ((real_of_num:num->real)(8 * (n:num) + 6)))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_add:real->real->real)
     ((atn:real->real) ((real_of_num:num->real)2))
    ((atn:real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2))))) =
    (real_of_num:num->real)0
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)(8 * (n:num) + 1))))
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)(8 * (n:num) + 4)))))
              ((real_mul:real->real->real) ((real_of_num:num->real)1)
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(8 * (n:num) + 5)))))
             ((real_mul:real->real->real) ((real_of_num:num->real)1)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(8 * (n:num) + 6)))))) sums
        (pi:real) [201]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [AC REAL_MUL_AC (parse_term "a * b * c = b * a * c")]),77,200;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_inv:real->real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)16)
            (n:num))
           ((real_of_num:num->real)(8 * (n:num) + 1)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_inv:real->real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)16)
           (n:num))
          ((real_of_num:num->real)(8 * (n:num) + 4))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)1)
         ((real_inv:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num))
         ((real_of_num:num->real)(8 * (n:num) + 5))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)1)
         ((real_inv:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num))
         ((real_of_num:num->real)(8 * (n:num) + 6)))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_add:real->real->real)
     ((atn:real->real) ((real_of_num:num->real)2))
    ((atn:real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2))))) =
    (real_of_num:num->real)0
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)(8 * (n:num) + 1))))
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)(8 * (n:num) + 4)))))
              ((real_mul:real->real->real) ((real_of_num:num->real)1)
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(8 * (n:num) + 5)))))
             ((real_mul:real->real->real) ((real_of_num:num->real)1)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(8 * (n:num) + 6)))))) sums
        (pi:real) [202]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_INV_MUL]),77,201;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_inv:real->real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)16)
            (n:num))
           ((real_of_num:num->real)(1 + 8 * (n:num))))))
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_inv:real->real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)16)
           (n:num))
          ((real_of_num:num->real)(4 + 8 * (n:num)))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)1)
         ((real_inv:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num))
         ((real_of_num:num->real)(5 + 8 * (n:num)))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)1)
         ((real_inv:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num))
         ((real_of_num:num->real)(6 + 8 * (n:num))))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_add:real->real->real)
     ((atn:real->real) ((real_of_num:num->real)2))
    ((atn:real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2))))) =
    (real_of_num:num->real)0
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)(1 + 8 * (n:num)))))
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)(4 + 8 * (n:num))))))
              ((real_mul:real->real->real) ((real_of_num:num->real)1)
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(5 + 8 * (n:num))))))
             ((real_mul:real->real->real) ((real_of_num:num->real)1)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(6 + 8 * (n:num))))))) sums
        (pi:real) [203]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),77,202;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)4))
           ((real_inv:real->real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)16)
            (n:num))
           ((real_of_num:num->real)(1 + 8 * (n:num))))))
          ((real_mul:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real)
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)2))
           2))
          ((real_inv:real->real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)16)
           (n:num))
          ((real_of_num:num->real)(4 + 8 * (n:num)))))))
         ((real_mul:real->real->real)
          ((real_mul:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)4))
          ((real_pow:real->num->real)
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)2))
          2))
         ((real_inv:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num))
         ((real_of_num:num->real)(5 + 8 * (n:num)))))))
         ((real_mul:real->real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_pow:real->num->real)
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)2))
          3))
         ((real_inv:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num))
         ((real_of_num:num->real)(6 + 8 * (n:num))))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_add:real->real->real)
     ((atn:real->real) ((real_of_num:num->real)2))
    ((atn:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)1)
    ((real_inv:real->real) ((real_of_num:num->real)2)))))) =
    (real_of_num:num->real)0
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((real_inv:real->real)
                ((real_of_num:num->real)(1 + 8 * (n:num)))))
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_inv:real->real)
               ((real_of_num:num->real)(4 + 8 * (n:num))))))
              ((real_mul:real->real->real) ((real_of_num:num->real)1)
              ((real_inv:real->real)
              ((real_of_num:num->real)(5 + 8 * (n:num))))))
             ((real_mul:real->real->real) ((real_of_num:num->real)1)
             ((real_inv:real->real)
             ((real_of_num:num->real)(6 + 8 * (n:num))))))) sums
        (pi:real) [204]
      by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),77,203;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)1)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_inv:real->real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)16)
            (n:num))
           ((real_of_num:num->real)(1 + 8 * (n:num)))))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)2))
           2)
          ((real_inv:real->real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)16)
           (n:num))
          ((real_of_num:num->real)(4 + 8 * (n:num))))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)1)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)2))
          2)
         ((real_inv:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num))
         ((real_of_num:num->real)(5 + 8 * (n:num)))))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)2))
          3)
         ((real_inv:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num))
         ((real_of_num:num->real)(6 + 8 * (n:num)))))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_add:real->real->real)
     ((atn:real->real) ((real_of_num:num->real)2))
    ((atn:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)1)
    ((real_inv:real->real) ((real_of_num:num->real)2)))))) =
    (real_of_num:num->real)0
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((real_inv:real->real)
                ((real_of_num:num->real)(1 + 8 * (n:num)))))
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_inv:real->real)
               ((real_of_num:num->real)(4 + 8 * (n:num))))))
              ((real_mul:real->real->real) ((real_of_num:num->real)1)
              ((real_inv:real->real)
              ((real_of_num:num->real)(5 + 8 * (n:num))))))
             ((real_mul:real->real->real) ((real_of_num:num->real)1)
             ((real_inv:real->real)
             ((real_of_num:num->real)(6 + 8 * (n:num))))))) sums
        (pi:real) [205]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_MUL_ASSOC]),77,204;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)1)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_inv:real->real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)16)
            (n:num))
           ((real_of_num:num->real)(1 + 8 * (n:num)))))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_pow:real->num->real)
             ((real_inv:real->real)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            2)
           2)
          ((real_inv:real->real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)16)
           (n:num))
          ((real_of_num:num->real)(4 + 8 * (n:num))))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)1)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           2)
          2)
         ((real_inv:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num))
         ((real_of_num:num->real)(5 + 8 * (n:num)))))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           2)
          3)
         ((real_inv:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num))
         ((real_of_num:num->real)(6 + 8 * (n:num)))))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_add:real->real->real)
     ((atn:real->real) ((real_of_num:num->real)2))
    ((atn:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)1)
    ((real_inv:real->real) ((real_of_num:num->real)2)))))) =
    (real_of_num:num->real)0
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((real_inv:real->real)
                ((real_of_num:num->real)(1 + 8 * (n:num)))))
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_inv:real->real)
               ((real_of_num:num->real)(4 + 8 * (n:num))))))
              ((real_mul:real->real->real) ((real_of_num:num->real)1)
              ((real_inv:real->real)
              ((real_of_num:num->real)(5 + 8 * (n:num))))))
             ((real_mul:real->real->real) ((real_of_num:num->real)1)
             ((real_inv:real->real)
             ((real_of_num:num->real)(6 + 8 * (n:num))))))) sums
        (pi:real) [206]
      by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "inv(sqrt(&2)) pow 2 = &1 / &2") SUBST1_TAC),77,106,205;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)1)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_inv:real->real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)16)
            (n:num))
           ((real_of_num:num->real)(1 + 8 * (n:num)))))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           4)
          ((real_inv:real->real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)16)
           (n:num))
          ((real_of_num:num->real)(4 + 8 * (n:num))))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)1)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          4)
         ((real_inv:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num))
         ((real_of_num:num->real)(5 + 8 * (n:num)))))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           2)
          3)
         ((real_inv:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num))
         ((real_of_num:num->real)(6 + 8 * (n:num)))))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_add:real->real->real)
     ((atn:real->real) ((real_of_num:num->real)2))
    ((atn:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)1)
    ((real_inv:real->real) ((real_of_num:num->real)2)))))) =
    (real_of_num:num->real)0
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((real_inv:real->real)
                ((real_of_num:num->real)(1 + 8 * (n:num)))))
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_inv:real->real)
               ((real_of_num:num->real)(4 + 8 * (n:num))))))
              ((real_mul:real->real->real) ((real_of_num:num->real)1)
              ((real_inv:real->real)
              ((real_of_num:num->real)(5 + 8 * (n:num))))))
             ((real_mul:real->real->real) ((real_of_num:num->real)1)
             ((real_inv:real->real)
             ((real_of_num:num->real)(6 + 8 * (n:num))))))) sums
        (pi:real) [207] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "!x. x pow 4 = (x pow 2) pow 2")
  (fun th -> REWRITE_TAC [th])),77,136,206;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)1)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_inv:real->real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)16)
            (n:num))
           ((real_of_num:num->real)(1 + 8 * (n:num)))))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           4)
          ((real_inv:real->real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)16)
           (n:num))
          ((real_of_num:num->real)(4 + 8 * (n:num))))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)1)
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          4)
         ((real_inv:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num))
         ((real_of_num:num->real)(5 + 8 * (n:num)))))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          6)
         ((real_inv:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num))
         ((real_of_num:num->real)(6 + 8 * (n:num)))))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_add:real->real->real)
     ((atn:real->real) ((real_of_num:num->real)2))
    ((atn:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)1)
    ((real_inv:real->real) ((real_of_num:num->real)2)))))) =
    (real_of_num:num->real)0
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((real_inv:real->real)
                ((real_of_num:num->real)(1 + 8 * (n:num)))))
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_inv:real->real)
               ((real_of_num:num->real)(4 + 8 * (n:num))))))
              ((real_mul:real->real->real) ((real_of_num:num->real)1)
              ((real_inv:real->real)
              ((real_of_num:num->real)(5 + 8 * (n:num))))))
             ((real_mul:real->real->real) ((real_of_num:num->real)1)
             ((real_inv:real->real)
             ((real_of_num:num->real)(6 + 8 * (n:num))))))) sums
        (pi:real) [208] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "!x. x pow 6 = (x pow 2) pow 3")
  (fun th -> REWRITE_TAC [th])),77,135,207;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real)
            ((real_mul:real->real->real)
             ((sqrt:real->real) ((real_of_num:num->real)2))
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2))))
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_inv:real->real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)16)
            (n:num))
           ((real_of_num:num->real)(1 + 8 * (n:num)))))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           4)
          ((real_inv:real->real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)16)
           (n:num))
          ((real_of_num:num->real)(4 + 8 * (n:num))))))))
         ((real_mul:real->real->real)
          ((real_mul:real->real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2))
          ((real_inv:real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2))))
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          4)
         ((real_inv:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num))
         ((real_of_num:num->real)(5 + 8 * (n:num)))))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          6)
         ((real_inv:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num))
         ((real_of_num:num->real)(6 + 8 * (n:num)))))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_add:real->real->real)
     ((atn:real->real) ((real_of_num:num->real)2))
    ((atn:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)1)
    ((real_inv:real->real) ((real_of_num:num->real)2)))))) =
    (real_of_num:num->real)0
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((real_inv:real->real)
                ((real_of_num:num->real)(1 + 8 * (n:num)))))
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_inv:real->real)
               ((real_of_num:num->real)(4 + 8 * (n:num))))))
              ((real_mul:real->real->real) ((real_of_num:num->real)1)
              ((real_inv:real->real)
              ((real_of_num:num->real)(5 + 8 * (n:num))))))
             ((real_mul:real->real->real) ((real_of_num:num->real)1)
             ((real_inv:real->real)
             ((real_of_num:num->real)(6 + 8 * (n:num))))))) sums
        (pi:real) [209] by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC
  [REAL_MUL_RINV;
  REAL_LT_IMP_NZ;
  SQRT_POS_LT;
  REAL_OF_NUM_LT;
  ARITH_LT;
  ARITH_LE]),77,208;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2))
           ((real_mul:real->real->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_inv:real->real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)16)
            (n:num))
           ((real_of_num:num->real)(1 + 8 * (n:num))))))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           4)
          ((real_inv:real->real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)16)
           (n:num))
          ((real_of_num:num->real)(4 + 8 * (n:num))))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2))
         ((real_mul:real->real->real)
          ((real_mul:real->real->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          4))
         ((real_inv:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num))
         ((real_of_num:num->real)(5 + 8 * (n:num)))))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          6)
         ((real_inv:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num))
         ((real_of_num:num->real)(6 + 8 * (n:num)))))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_add:real->real->real)
     ((atn:real->real) ((real_of_num:num->real)2))
    ((atn:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)1)
    ((real_inv:real->real) ((real_of_num:num->real)2)))))) =
    (real_of_num:num->real)0
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((real_inv:real->real)
                ((real_of_num:num->real)(1 + 8 * (n:num)))))
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_inv:real->real)
               ((real_of_num:num->real)(4 + 8 * (n:num))))))
              ((real_mul:real->real->real) ((real_of_num:num->real)1)
              ((real_inv:real->real)
              ((real_of_num:num->real)(5 + 8 * (n:num))))))
             ((real_mul:real->real->real) ((real_of_num:num->real)1)
             ((real_inv:real->real)
             ((real_of_num:num->real)(6 + 8 * (n:num))))))) sums
        (pi:real) [210]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "a * s * i * b - c - d * s * (i * e) * f - g =\n    (s * i) * a * b - c - (s * i) * d * e * f - g")]),77,209;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real)
             ((real_inv:real->real)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            1)
           ((real_inv:real->real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)16)
            (n:num))
           ((real_of_num:num->real)(1 + 8 * (n:num))))))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           4)
          ((real_inv:real->real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)16)
           (n:num))
          ((real_of_num:num->real)(4 + 8 * (n:num))))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2))
         ((real_mul:real->real->real)
          ((real_mul:real->real->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          4))
         ((real_inv:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num))
         ((real_of_num:num->real)(5 + 8 * (n:num)))))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          6)
         ((real_inv:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num))
         ((real_of_num:num->real)(6 + 8 * (n:num)))))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_add:real->real->real)
     ((atn:real->real) ((real_of_num:num->real)2))
    ((atn:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)1)
    ((real_inv:real->real) ((real_of_num:num->real)2)))))) =
    (real_of_num:num->real)0
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((real_inv:real->real)
                ((real_of_num:num->real)(1 + 8 * (n:num)))))
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_inv:real->real)
               ((real_of_num:num->real)(4 + 8 * (n:num))))))
              ((real_mul:real->real->real) ((real_of_num:num->real)1)
              ((real_inv:real->real)
              ((real_of_num:num->real)(5 + 8 * (n:num))))))
             ((real_mul:real->real->real) ((real_of_num:num->real)1)
             ((real_inv:real->real)
             ((real_of_num:num->real)(6 + 8 * (n:num))))))) sums
        (pi:real) [211]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_POW_1]),77,210;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real)
             ((real_inv:real->real)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            1)
           ((real_inv:real->real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)16)
            (n:num))
           ((real_of_num:num->real)(1 + 8 * (n:num))))))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           4)
          ((real_inv:real->real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)16)
           (n:num))
          ((real_of_num:num->real)(4 + 8 * (n:num))))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2))
         ((real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          5)
         ((real_inv:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num))
         ((real_of_num:num->real)(5 + 8 * (n:num)))))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          6)
         ((real_inv:real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num))
         ((real_of_num:num->real)(6 + 8 * (n:num)))))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_add:real->real->real)
     ((atn:real->real) ((real_of_num:num->real)2))
    ((atn:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)1)
    ((real_inv:real->real) ((real_of_num:num->real)2)))))) =
    (real_of_num:num->real)0
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((real_inv:real->real)
                ((real_of_num:num->real)(1 + 8 * (n:num)))))
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_inv:real->real)
               ((real_of_num:num->real)(4 + 8 * (n:num))))))
              ((real_mul:real->real->real) ((real_of_num:num->real)1)
              ((real_inv:real->real)
              ((real_of_num:num->real)(5 + 8 * (n:num))))))
             ((real_mul:real->real->real) ((real_of_num:num->real)1)
             ((real_inv:real->real)
             ((real_of_num:num->real)(6 + 8 * (n:num))))))) sums
        (pi:real) [212] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "!x. x pow 5 = x * x pow 4")
  (fun th -> REWRITE_TAC [th])),77,134,211;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real)
            ((real_mul:real->real->real)
             ((real_mul:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
             ((real_pow:real->num->real)
              ((real_inv:real->real)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
             1))
            ((real_inv:real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)16)
            (n:num))))
           ((real_inv:real->real)
           ((real_of_num:num->real)(1 + 8 * (n:num)))))
          ((real_mul:real->real->real)
           ((real_mul:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)8)
            ((real_pow:real->num->real)
             ((real_inv:real->real)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            4))
           ((real_inv:real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)16)
           (n:num))))
          ((real_inv:real->real)
          ((real_of_num:num->real)(4 + 8 * (n:num))))))
         ((real_mul:real->real->real)
          ((real_mul:real->real->real)
           ((real_mul:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           5))
          ((real_inv:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num))))
         ((real_inv:real->real)
         ((real_of_num:num->real)(5 + 8 * (n:num))))))
         ((real_mul:real->real->real)
          ((real_mul:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           6))
          ((real_inv:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)16)
          (n:num))))
         ((real_inv:real->real)
         ((real_of_num:num->real)(6 + 8 * (n:num)))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_add:real->real->real)
     ((atn:real->real) ((real_of_num:num->real)2))
    ((atn:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)1)
    ((real_inv:real->real) ((real_of_num:num->real)2)))))) =
    (real_of_num:num->real)0
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((real_inv:real->real)
                ((real_of_num:num->real)(1 + 8 * (n:num)))))
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_inv:real->real)
               ((real_of_num:num->real)(4 + 8 * (n:num))))))
              ((real_mul:real->real->real) ((real_of_num:num->real)1)
              ((real_inv:real->real)
              ((real_of_num:num->real)(5 + 8 * (n:num))))))
             ((real_mul:real->real->real) ((real_of_num:num->real)1)
             ((real_inv:real->real)
             ((real_of_num:num->real)(6 + 8 * (n:num))))))) sums
        (pi:real) [213]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_MUL_ASSOC; GSYM REAL_INV_MUL]),77,212;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real)
            ((real_mul:real->real->real)
             ((real_mul:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)4)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
             ((real_pow:real->num->real)
              ((real_inv:real->real)
              ((sqrt:real->real) ((real_of_num:num->real)2)))
             1))
            ((real_pow:real->num->real)
             ((real_inv:real->real)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            (8 * (n:num))))
           ((real_inv:real->real)
           ((real_of_num:num->real)(1 + 8 * (n:num)))))
          ((real_mul:real->real->real)
           ((real_mul:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)8)
            ((real_pow:real->num->real)
             ((real_inv:real->real)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            4))
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           (8 * (n:num))))
          ((real_inv:real->real)
          ((real_of_num:num->real)(4 + 8 * (n:num))))))
         ((real_mul:real->real->real)
          ((real_mul:real->real->real)
           ((real_mul:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)4)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           5))
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num))))
         ((real_inv:real->real)
         ((real_of_num:num->real)(5 + 8 * (n:num))))))
         ((real_mul:real->real->real)
          ((real_mul:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)8)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           6))
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num))))
         ((real_inv:real->real)
         ((real_of_num:num->real)(6 + 8 * (n:num)))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_add:real->real->real)
     ((atn:real->real) ((real_of_num:num->real)2))
    ((atn:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)1)
    ((real_inv:real->real) ((real_of_num:num->real)2)))))) =
    (real_of_num:num->real)0
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((real_inv:real->real)
                ((real_of_num:num->real)(1 + 8 * (n:num)))))
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_inv:real->real)
               ((real_of_num:num->real)(4 + 8 * (n:num))))))
              ((real_mul:real->real->real) ((real_of_num:num->real)1)
              ((real_inv:real->real)
              ((real_of_num:num->real)(5 + 8 * (n:num))))))
             ((real_mul:real->real->real) ((real_of_num:num->real)1)
             ((real_inv:real->real)
             ((real_of_num:num->real)(6 + 8 * (n:num))))))) sums
        (pi:real) [214] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "!n. inv(sqrt (&2)) pow (8 * n) = inv(&16 pow n)")
  (fun th -> REWRITE_TAC [th])),77,133,213;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2))
           ((real_div:real->real->real)
            ((real_pow:real->num->real)
             ((real_inv:real->real)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            (1 + 8 * (n:num)))
           ((real_of_num:num->real)(1 + 8 * (n:num))))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_div:real->real->real)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           (4 + 8 * (n:num)))
          ((real_of_num:num->real)(4 + 8 * (n:num))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2))
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (5 + 8 * (n:num)))
         ((real_of_num:num->real)(5 + 8 * (n:num)))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (6 + 8 * (n:num)))
         ((real_of_num:num->real)(6 + 8 * (n:num)))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_add:real->real->real)
     ((atn:real->real) ((real_of_num:num->real)2))
    ((atn:real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2))))) =
    (real_of_num:num->real)0
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_div:real->real->real) ((real_of_num:num->real)4)
                ((real_of_num:num->real)(1 + 8 * (n:num))))
               ((real_div:real->real->real) ((real_of_num:num->real)2)
               ((real_of_num:num->real)(4 + 8 * (n:num)))))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(5 + 8 * (n:num)))))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(6 + 8 * (n:num)))))) sums
        (pi:real) [215]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_POW_ADD; real_div; REAL_MUL_ASSOC]),77,214;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2))
           ((real_div:real->real->real)
            ((real_pow:real->num->real)
             ((real_inv:real->real)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            (8 * (n:num) + 1))
           ((real_of_num:num->real)(8 * (n:num) + 1)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_div:real->real->real)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           (8 * (n:num) + 4))
          ((real_of_num:num->real)(8 * (n:num) + 4)))))
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2))
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 5))
         ((real_of_num:num->real)(8 * (n:num) + 5))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 6))
         ((real_of_num:num->real)(8 * (n:num) + 6))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_add:real->real->real)
     ((atn:real->real) ((real_of_num:num->real)2))
    ((atn:real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2))))) =
    (real_of_num:num->real)0
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_div:real->real->real) ((real_of_num:num->real)4)
                ((real_of_num:num->real)(8 * (n:num) + 1)))
               ((real_div:real->real->real) ((real_of_num:num->real)2)
               ((real_of_num:num->real)(8 * (n:num) + 4))))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(8 * (n:num) + 5))))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(8 * (n:num) + 6))))) sums
        (pi:real) [216]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),77,215;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2))
           ((real_div:real->real->real)
            ((real_pow:real->num->real)
             ((real_inv:real->real)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            (8 * (n:num) + 1))
           ((real_of_num:num->real)(8 * (n:num) + 1)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_div:real->real->real)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           (8 * (n:num) + 4))
          ((real_of_num:num->real)(8 * (n:num) + 4)))))
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2))
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 5))
         ((real_of_num:num->real)(8 * (n:num) + 5))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 6))
         ((real_of_num:num->real)(8 * (n:num) + 6))))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real) ((real_of_num:num->real)2)))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((atn:real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2))))) =
    (real_of_num:num->real)0
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_div:real->real->real) ((real_of_num:num->real)4)
                ((real_of_num:num->real)(8 * (n:num) + 1)))
               ((real_div:real->real->real) ((real_of_num:num->real)2)
               ((real_of_num:num->real)(8 * (n:num) + 4))))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(8 * (n:num) + 5))))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(8 * (n:num) + 6))))) sums
        (pi:real) [217]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_ADD_LDISTRIB]),77,216;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2))
           ((real_div:real->real->real)
            ((real_pow:real->num->real)
             ((real_inv:real->real)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            (8 * (n:num) + 1))
           ((real_of_num:num->real)(8 * (n:num) + 1)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_div:real->real->real)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           (8 * (n:num) + 4))
          ((real_of_num:num->real)(8 * (n:num) + 4)))))
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2))
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 5))
         ((real_of_num:num->real)(8 * (n:num) + 5))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 6))
         ((real_of_num:num->real)(8 * (n:num) + 6))))))
    ((real_add:real->real->real)
     ((ln:real->real) ((real_of_num:num->real)1))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real) ((real_of_num:num->real)2)))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((atn:real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)))))) =
    (real_of_num:num->real)0
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_div:real->real->real) ((real_of_num:num->real)4)
                ((real_of_num:num->real)(8 * (n:num) + 1)))
               ((real_div:real->real->real) ((real_of_num:num->real)2)
               ((real_of_num:num->real)(8 * (n:num) + 4))))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(8 * (n:num) + 5))))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(8 * (n:num) + 6))))) sums
        (pi:real) [218]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LN_1; REAL_ADD_LID]),77,217;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2))
           ((real_div:real->real->real)
            ((real_pow:real->num->real)
             ((real_inv:real->real)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            (8 * (n:num) + 1))
           ((real_of_num:num->real)(8 * (n:num) + 1)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_div:real->real->real)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           (8 * (n:num) + 4))
          ((real_of_num:num->real)(8 * (n:num) + 4)))))
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2))
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 5))
         ((real_of_num:num->real)(8 * (n:num) + 5))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 6))
         ((real_of_num:num->real)(8 * (n:num) + 6))))))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_mul:real->real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)4))
     ((real_div:real->real->real) ((real_of_num:num->real)5)
     ((real_div:real->real->real) ((real_of_num:num->real)5)
     ((real_of_num:num->real)4)))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real) ((real_of_num:num->real)2)))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((atn:real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)))))) =
    (real_of_num:num->real)0
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_div:real->real->real) ((real_of_num:num->real)4)
                ((real_of_num:num->real)(8 * (n:num) + 1)))
               ((real_div:real->real->real) ((real_of_num:num->real)2)
               ((real_of_num:num->real)(8 * (n:num) + 4))))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(8 * (n:num) + 5))))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(8 * (n:num) + 6))))) sums
        (pi:real) [219]
      by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),77,218;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2))
           ((real_div:real->real->real)
            ((real_pow:real->num->real)
             ((real_inv:real->real)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            (8 * (n:num) + 1))
           ((real_of_num:num->real)(8 * (n:num) + 1)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_div:real->real->real)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           (8 * (n:num) + 4))
          ((real_of_num:num->real)(8 * (n:num) + 4)))))
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2))
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 5))
         ((real_of_num:num->real)(8 * (n:num) + 5))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 6))
         ((real_of_num:num->real)(8 * (n:num) + 6))))))
    ((real_add:real->real->real)
     ((real_add:real->real->real)
      ((ln:real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)4)))
     ((real_sub:real->real->real)
      ((ln:real->real) ((real_of_num:num->real)5))
     ((ln:real->real)
     ((real_div:real->real->real) ((real_of_num:num->real)5)
     ((real_of_num:num->real)4)))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real) ((real_of_num:num->real)2)))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((atn:real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)))))) =
    (real_of_num:num->real)0
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_div:real->real->real) ((real_of_num:num->real)4)
                ((real_of_num:num->real)(8 * (n:num) + 1)))
               ((real_div:real->real->real) ((real_of_num:num->real)2)
               ((real_of_num:num->real)(8 * (n:num) + 4))))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(8 * (n:num) + 5))))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(8 * (n:num) + 6))))) sums
        (pi:real) [220] by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC
  [GSYM LN_DIV;
  GSYM LN_MUL;
  REAL_LT_DIV;
  REAL_LT_MUL;
  REAL_OF_NUM_LT;
  ARITH_LE;
  ARITH_LT]),77,219;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2))
           ((real_div:real->real->real)
            ((real_pow:real->num->real)
             ((real_inv:real->real)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            (8 * (n:num) + 1))
           ((real_of_num:num->real)(8 * (n:num) + 1)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_div:real->real->real)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           (8 * (n:num) + 4))
          ((real_of_num:num->real)(8 * (n:num) + 4)))))
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2))
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 5))
         ((real_of_num:num->real)(8 * (n:num) + 5))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 6))
         ((real_of_num:num->real)(8 * (n:num) + 6))))))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)4)))
    ((real_add:real->real->real)
     ((ln:real->real) ((real_of_num:num->real)5))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real) ((real_of_num:num->real)2)))
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)2))))
    ((ln:real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)5)
    ((real_of_num:num->real)4))))))) =
    (real_of_num:num->real)0
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_div:real->real->real) ((real_of_num:num->real)4)
                ((real_of_num:num->real)(8 * (n:num) + 1)))
               ((real_div:real->real->real) ((real_of_num:num->real)2)
               ((real_of_num:num->real)(8 * (n:num) + 4))))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(8 * (n:num) + 5))))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(8 * (n:num) + 6))))) sums
        (pi:real) [221]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC
  [REAL_ARITH (parse_term "l1 + l2 + a + y - l3 = (l1 + l2 - l3) + a + y")]),77,220;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2))
           ((real_div:real->real->real)
            ((real_pow:real->num->real)
             ((real_inv:real->real)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            (8 * (n:num) + 1))
           ((real_of_num:num->real)(8 * (n:num) + 1)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_div:real->real->real)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           (8 * (n:num) + 4))
          ((real_of_num:num->real)(8 * (n:num) + 4)))))
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2))
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 5))
         ((real_of_num:num->real)(8 * (n:num) + 5))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 6))
         ((real_of_num:num->real)(8 * (n:num) + 6))))))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)4)))
    ((real_add:real->real->real)
     ((ln:real->real) ((real_of_num:num->real)5))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real) ((real_of_num:num->real)2)))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real) ((real_of_num:num->real)0)))
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)2))))
    ((ln:real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)5)
    ((real_of_num:num->real)4)))))))) =
    (real_of_num:num->real)0
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_div:real->real->real) ((real_of_num:num->real)4)
                ((real_of_num:num->real)(8 * (n:num) + 1)))
               ((real_div:real->real->real) ((real_of_num:num->real)2)
               ((real_of_num:num->real)(8 * (n:num) + 4))))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(8 * (n:num) + 5))))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(8 * (n:num) + 6))))) sums
        (pi:real) [222]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ATN_0; REAL_MUL_RZERO; REAL_ADD_LID]),77,221;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2))
           ((real_div:real->real->real)
            ((real_pow:real->num->real)
             ((real_inv:real->real)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            (8 * (n:num) + 1))
           ((real_of_num:num->real)(8 * (n:num) + 1)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_div:real->real->real)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           (8 * (n:num) + 4))
          ((real_of_num:num->real)(8 * (n:num) + 4)))))
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2))
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 5))
         ((real_of_num:num->real)(8 * (n:num) + 5))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 6))
         ((real_of_num:num->real)(8 * (n:num) + 6))))))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_sub:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_add:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real) ((real_of_num:num->real)5))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real) ((real_of_num:num->real)2)))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real) ((real_of_num:num->real)0)))
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)2))))
    ((ln:real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)5)
    ((real_of_num:num->real)4))))))))) =
    (real_of_num:num->real)0
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_div:real->real->real) ((real_of_num:num->real)4)
                ((real_of_num:num->real)(8 * (n:num) + 1)))
               ((real_div:real->real->real) ((real_of_num:num->real)2)
               ((real_of_num:num->real)(8 * (n:num) + 4))))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(8 * (n:num) + 5))))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(8 * (n:num) + 6))))) sums
        (pi:real) [223] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "!other. ln((inv (sqrt (&2)) - &1) pow 2) +\n            ln((inv (sqrt (&2)) + &1) pow 2) + other =\n            ln(&1 / &4) + other")
  (fun th -> ONCE_REWRITE_TAC [th])),77,107,222;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2))
           ((real_div:real->real->real)
            ((real_pow:real->num->real)
             ((real_inv:real->real)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            (8 * (n:num) + 1))
           ((real_of_num:num->real)(8 * (n:num) + 1)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_div:real->real->real)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           (8 * (n:num) + 4))
          ((real_of_num:num->real)(8 * (n:num) + 4)))))
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2))
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 5))
         ((real_of_num:num->real)(8 * (n:num) + 5))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 6))
         ((real_of_num:num->real)(8 * (n:num) + 6))))))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_sub:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_add:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2))
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)1)))
     ((real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2))
      ((real_of_num:num->real)1))
     ((real_of_num:num->real)1))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)1))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)1))))
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)2))))
    ((ln:real->real)
    ((real_add:real->real->real)
     ((real_pow:real->num->real)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))
     2)
    ((real_of_num:num->real)1))))))))) =
    (real_of_num:num->real)0
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_div:real->real->real) ((real_of_num:num->real)4)
                ((real_of_num:num->real)(8 * (n:num) + 1)))
               ((real_div:real->real->real) ((real_of_num:num->real)2)
               ((real_of_num:num->real)(8 * (n:num) + 4))))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(8 * (n:num) + 5))))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(8 * (n:num) + 6))))) sums
        (pi:real) [224]
      by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),77,223;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2))
           ((real_div:real->real->real)
            ((real_pow:real->num->real)
             ((real_inv:real->real)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            (8 * (n:num) + 1))
           ((real_of_num:num->real)(8 * (n:num) + 1)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_div:real->real->real)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           (8 * (n:num) + 4))
          ((real_of_num:num->real)(8 * (n:num) + 4)))))
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2))
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 5))
         ((real_of_num:num->real)(8 * (n:num) + 5))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 6))
         ((real_of_num:num->real)(8 * (n:num) + 6))))))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_sub:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_add:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real)
       ((real_pow:real->num->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       2)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)1)))
     ((real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_pow:real->num->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       2)
      ((real_of_num:num->real)1))
     ((real_of_num:num->real)1))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)1))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)1))))
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_pow:real->num->real)
      ((real_inv:real->real)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     2)))
    ((ln:real->real)
    ((real_add:real->real->real)
     ((real_pow:real->num->real)
      ((real_pow:real->num->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      2)
     2)
    ((real_of_num:num->real)1))))))))) =
    (real_of_num:num->real)0
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_div:real->real->real) ((real_of_num:num->real)4)
                ((real_of_num:num->real)(8 * (n:num) + 1)))
               ((real_div:real->real->real) ((real_of_num:num->real)2)
               ((real_of_num:num->real)(8 * (n:num) + 4))))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(8 * (n:num) + 5))))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(8 * (n:num) + 6))))) sums
        (pi:real) [225]
      by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "inv(sqrt(&2)) pow 2 = &1 / &2") SUBST1_TAC),77,106,224;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2))
           ((real_div:real->real->real)
            ((real_pow:real->num->real)
             ((real_inv:real->real)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            (8 * (n:num) + 1))
           ((real_of_num:num->real)(8 * (n:num) + 1)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_div:real->real->real)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           (8 * (n:num) + 4))
          ((real_of_num:num->real)(8 * (n:num) + 4)))))
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2))
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 5))
         ((real_of_num:num->real)(8 * (n:num) + 5))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 6))
         ((real_of_num:num->real)(8 * (n:num) + 6))))))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_sub:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_add:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real)
       ((real_pow:real->num->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       2)
      ((real_add:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)1)))
     ((real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_pow:real->num->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       2)
      ((real_of_num:num->real)1))
     ((real_of_num:num->real)1))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)1))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_sub:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)1))))
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_pow:real->num->real)
      ((real_inv:real->real)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     2)))
    ((ln:real->real)
    ((real_add:real->real->real)
     ((real_pow:real->num->real)
      ((real_inv:real->real)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     4)
    ((real_of_num:num->real)1))))))))) =
    (real_of_num:num->real)0
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_div:real->real->real) ((real_of_num:num->real)4)
                ((real_of_num:num->real)(8 * (n:num) + 1)))
               ((real_div:real->real->real) ((real_of_num:num->real)2)
               ((real_of_num:num->real)(8 * (n:num) + 4))))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(8 * (n:num) + 5))))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(8 * (n:num) + 6))))) sums
        (pi:real) [226] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "inv(sqrt(&2)) pow 4 = inv(sqrt(&2)) pow 2 pow 2")
  SUBST1_TAC),77,103,225;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2))
           ((real_div:real->real->real)
            ((real_pow:real->num->real)
             ((real_inv:real->real)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            (8 * (n:num) + 1))
           ((real_of_num:num->real)(8 * (n:num) + 1)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_div:real->real->real)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           (8 * (n:num) + 4))
          ((real_of_num:num->real)(8 * (n:num) + 4)))))
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2))
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 5))
         ((real_of_num:num->real)(8 * (n:num) + 5))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 6))
         ((real_of_num:num->real)(8 * (n:num) + 6))))))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_sub:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_add:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real)
       ((real_pow:real->num->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       2)
      ((real_add:real->real->real)
       ((real_mul:real->real->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1)))
     ((real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_pow:real->num->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       2)
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((sqrt:real->real) ((real_of_num:num->real)2))))
     ((real_of_num:num->real)1))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     ((real_of_num:num->real)1))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     ((real_of_num:num->real)1))))
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_pow:real->num->real)
      ((real_inv:real->real)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     2)))
    ((ln:real->real)
    ((real_add:real->real->real)
     ((real_pow:real->num->real)
      ((real_inv:real->real)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     4)
    ((real_of_num:num->real)1))))))))) =
    (real_of_num:num->real)0
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_div:real->real->real) ((real_of_num:num->real)4)
                ((real_of_num:num->real)(8 * (n:num) + 1)))
               ((real_div:real->real->real) ((real_of_num:num->real)2)
               ((real_of_num:num->real)(8 * (n:num) + 4))))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(8 * (n:num) + 5))))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(8 * (n:num) + 6))))) sums
        (pi:real) [227] by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC
  [REAL_MUL_LINV;
  REAL_LT_IMP_NZ;
  REAL_LT_INV_EQ;
  SQRT_POS_LT;
  REAL_OF_NUM_LT;
  ARITH_LE;
  ARITH_LT]),77,226;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2))
           ((real_div:real->real->real)
            ((real_pow:real->num->real)
             ((real_inv:real->real)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            (8 * (n:num) + 1))
           ((real_of_num:num->real)(8 * (n:num) + 1)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_div:real->real->real)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           (8 * (n:num) + 4))
          ((real_of_num:num->real)(8 * (n:num) + 4)))))
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2))
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 5))
         ((real_of_num:num->real)(8 * (n:num) + 5))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 6))
         ((real_of_num:num->real)(8 * (n:num) + 6))))))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_sub:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_add:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real)
       ((real_pow:real->num->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       2)
      ((real_add:real->real->real)
       ((real_mul:real->real->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1)))
     ((real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_pow:real->num->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       2)
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((sqrt:real->real) ((real_of_num:num->real)2))))
     ((real_of_num:num->real)1))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     ((real_of_num:num->real)1))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     ((real_of_num:num->real)1))))
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_pow:real->num->real)
      ((real_inv:real->real)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     2)))
    ((ln:real->real)
    ((real_add:real->real->real)
     ((real_pow:real->num->real)
      ((real_inv:real->real)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     4)
    ((real_of_num:num->real)1))))))))) =
    (real_sub:real->real->real) ((real_of_num:num->real)0)
    ((real_add:real->real->real) ((real_of_num:num->real)0)
    ((real_add:real->real->real) ((real_of_num:num->real)0)
    ((real_add:real->real->real) ((real_of_num:num->real)0)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_of_num:num->real)0))
    ((real_of_num:num->real)0)))))
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_div:real->real->real) ((real_of_num:num->real)4)
                ((real_of_num:num->real)(8 * (n:num) + 1)))
               ((real_div:real->real->real) ((real_of_num:num->real)2)
               ((real_of_num:num->real)(8 * (n:num) + 4))))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(8 * (n:num) + 5))))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(8 * (n:num) + 6))))) sums
        (pi:real) [228]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_MUL_RZERO; REAL_ADD_LID; REAL_SUB_REFL]),77,227;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2))
           ((real_div:real->real->real)
            ((real_pow:real->num->real)
             ((real_inv:real->real)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            (8 * (n:num) + 1))
           ((real_of_num:num->real)(8 * (n:num) + 1)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_div:real->real->real)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           (8 * (n:num) + 4))
          ((real_of_num:num->real)(8 * (n:num) + 4)))))
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2))
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 5))
         ((real_of_num:num->real)(8 * (n:num) + 5))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 6))
         ((real_of_num:num->real)(8 * (n:num) + 6))))))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_sub:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_add:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real)
       ((real_pow:real->num->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       2)
      ((real_add:real->real->real)
       ((real_mul:real->real->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1)))
     ((real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_pow:real->num->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       2)
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((sqrt:real->real) ((real_of_num:num->real)2))))
     ((real_of_num:num->real)1))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     ((real_of_num:num->real)1))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     ((real_of_num:num->real)1))))
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_pow:real->num->real)
      ((real_inv:real->real)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     2)))
    ((ln:real->real)
    ((real_add:real->real->real)
     ((real_pow:real->num->real)
      ((real_inv:real->real)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     4)
    ((real_of_num:num->real)1))))))))) =
    (real_sub:real->real->real)
    ((suminf:(num->real)->real) (\(n:num). (real_of_num:num->real)0))
    ((real_add:real->real->real) ((real_of_num:num->real)0)
    ((real_add:real->real->real) ((real_of_num:num->real)0)
    ((real_add:real->real->real) ((real_of_num:num->real)0)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_of_num:num->real)0))
    ((real_of_num:num->real)0)))))
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_div:real->real->real) ((real_of_num:num->real)4)
                ((real_of_num:num->real)(8 * (n:num) + 1)))
               ((real_div:real->real->real) ((real_of_num:num->real)2)
               ((real_of_num:num->real)(8 * (n:num) + 4))))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(8 * (n:num) + 5))))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(8 * (n:num) + 6))))) sums
        (pi:real) [229]
      by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "suminf (\\n. &0) = &0") SUBST1_TAC),77,102,228;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2))
           ((real_div:real->real->real)
            ((real_pow:real->num->real)
             ((real_inv:real->real)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            (8 * (n:num) + 1))
           ((real_of_num:num->real)(8 * (n:num) + 1)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_div:real->real->real)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           (8 * (n:num) + 4))
          ((real_of_num:num->real)(8 * (n:num) + 4)))))
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2))
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 5))
         ((real_of_num:num->real)(8 * (n:num) + 5))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 6))
         ((real_of_num:num->real)(8 * (n:num) + 6))))))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_sub:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_add:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real)
       ((real_pow:real->num->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       2)
      ((real_add:real->real->real)
       ((real_mul:real->real->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1)))
     ((real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_pow:real->num->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       2)
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((sqrt:real->real) ((real_of_num:num->real)2))))
     ((real_of_num:num->real)1))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     ((real_of_num:num->real)1))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     ((real_of_num:num->real)1))))
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_pow:real->num->real)
      ((real_inv:real->real)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     2)))
    ((ln:real->real)
    ((real_add:real->real->real)
     ((real_pow:real->num->real)
      ((real_inv:real->real)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     4)
    ((real_of_num:num->real)1))))))))) =
    (real_sub:real->real->real)
    ((suminf:(num->real)->real) (\(n:num). (real_of_num:num->real)0))
    ((real_add:real->real->real) ((real_of_num:num->real)0)
    ((real_add:real->real->real) ((real_of_num:num->real)0)
    ((real_add:real->real->real) ((real_of_num:num->real)0)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)4)))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_neg:real->real)
     ((real_div:real->real->real) (pi:real) ((real_of_num:num->real)4))))
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_of_num:num->real)0))
    ((real_of_num:num->real)0)))))))
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_div:real->real->real) ((real_of_num:num->real)4)
                ((real_of_num:num->real)(8 * (n:num) + 1)))
               ((real_div:real->real->real) ((real_of_num:num->real)2)
               ((real_of_num:num->real)(8 * (n:num) + 4))))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(8 * (n:num) + 5))))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(8 * (n:num) + 6))))) sums
        (pi:real) [230]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "a * b + a * --b + c = c")]),77,229;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2))
           ((real_div:real->real->real)
            ((real_pow:real->num->real)
             ((real_inv:real->real)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            (8 * (n:num) + 1))
           ((real_of_num:num->real)(8 * (n:num) + 1)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_div:real->real->real)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           (8 * (n:num) + 4))
          ((real_of_num:num->real)(8 * (n:num) + 4)))))
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2))
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 5))
         ((real_of_num:num->real)(8 * (n:num) + 5))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 6))
         ((real_of_num:num->real)(8 * (n:num) + 6))))))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_sub:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_add:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real)
       ((real_pow:real->num->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       2)
      ((real_add:real->real->real)
       ((real_mul:real->real->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1)))
     ((real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_pow:real->num->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       2)
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((sqrt:real->real) ((real_of_num:num->real)2))))
     ((real_of_num:num->real)1))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     ((real_of_num:num->real)1))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     ((real_of_num:num->real)1))))
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_pow:real->num->real)
      ((real_inv:real->real)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     2)))
    ((ln:real->real)
    ((real_add:real->real->real)
     ((real_pow:real->num->real)
      ((real_inv:real->real)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     4)
    ((real_of_num:num->real)1))))))))) =
    (real_sub:real->real->real)
    ((suminf:(num->real)->real) (\(n:num). (real_of_num:num->real)0))
    ((real_add:real->real->real)
     ((ln:real->real) ((real_of_num:num->real)1))
    ((real_add:real->real->real)
     ((ln:real->real) ((real_of_num:num->real)1))
    ((real_add:real->real->real)
     ((ln:real->real) ((real_of_num:num->real)1))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real) ((real_of_num:num->real)1)))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_neg:real->real) ((real_of_num:num->real)1))))
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real) ((real_of_num:num->real)0)))
    ((ln:real->real) ((real_of_num:num->real)1))))))))
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_div:real->real->real) ((real_of_num:num->real)4)
                ((real_of_num:num->real)(8 * (n:num) + 1)))
               ((real_div:real->real->real) ((real_of_num:num->real)2)
               ((real_of_num:num->real)(8 * (n:num) + 4))))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(8 * (n:num) + 5))))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(8 * (n:num) + 6))))) sums
        (pi:real) [231]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_DIV_1; LN_1; ATN_1; ATN_NEG; ATN_0]),77,230;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2))
           ((real_div:real->real->real)
            ((real_pow:real->num->real)
             ((real_inv:real->real)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            (8 * (n:num) + 1))
           ((real_of_num:num->real)(8 * (n:num) + 1)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_div:real->real->real)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           (8 * (n:num) + 4))
          ((real_of_num:num->real)(8 * (n:num) + 4)))))
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2))
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 5))
         ((real_of_num:num->real)(8 * (n:num) + 5))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 6))
         ((real_of_num:num->real)(8 * (n:num) + 6))))))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_sub:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_add:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real)
       ((real_pow:real->num->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       2)
      ((real_add:real->real->real)
       ((real_mul:real->real->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1)))
     ((real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_pow:real->num->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       2)
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((sqrt:real->real) ((real_of_num:num->real)2))))
     ((real_of_num:num->real)1))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     ((real_of_num:num->real)1))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     ((real_of_num:num->real)1))))
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_pow:real->num->real)
      ((real_inv:real->real)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     2)))
    ((ln:real->real)
    ((real_add:real->real->real)
     ((real_pow:real->num->real)
      ((real_inv:real->real)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     4)
    ((real_of_num:num->real)1))))))))) =
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real) ((real_of_num:num->real)0)
          ((real_of_num:num->real)0))
         ((real_of_num:num->real)0))
         ((real_of_num:num->real)0)))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_sub:real->real->real) ((real_of_num:num->real)0)
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)1) 2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_add:real->real->real)
      ((real_sub:real->real->real) ((real_of_num:num->real)0)
      ((real_of_num:num->real)0))
     ((real_of_num:num->real)1))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real) ((real_of_num:num->real)1)))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_sub:real->real->real) ((real_of_num:num->real)0)
     ((real_of_num:num->real)1))))
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real) ((real_of_num:num->real)0)))
    ((ln:real->real) ((real_of_num:num->real)1))))))))
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_div:real->real->real) ((real_of_num:num->real)4)
                ((real_of_num:num->real)(8 * (n:num) + 1)))
               ((real_div:real->real->real) ((real_of_num:num->real)2)
               ((real_of_num:num->real)(8 * (n:num) + 4))))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(8 * (n:num) + 5))))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(8 * (n:num) + 6))))) sums
        (pi:real) [232]
      by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),77,231;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real)
             ((real_inv:real->real)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            (8 * (n:num) + 1))
           ((real_inv:real->real)
           ((real_of_num:num->real)(8 * (n:num) + 1))))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           (8 * (n:num) + 4))
          ((real_inv:real->real)
          ((real_of_num:num->real)(8 * (n:num) + 4))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2))
         ((real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 5))
         ((real_inv:real->real)
         ((real_of_num:num->real)(8 * (n:num) + 5)))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 6))
         ((real_inv:real->real)
         ((real_of_num:num->real)(8 * (n:num) + 6)))))))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_sub:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_add:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_mul:real->real->real)
      ((real_add:real->real->real)
       ((real_pow:real->num->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       2)
      ((real_add:real->real->real)
       ((real_mul:real->real->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1)))
     ((real_inv:real->real)
     ((real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_pow:real->num->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       2)
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((sqrt:real->real) ((real_of_num:num->real)2))))
     ((real_of_num:num->real)1)))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     ((real_of_num:num->real)1))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     ((real_of_num:num->real)1))))
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_pow:real->num->real)
      ((real_inv:real->real)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     2)))
    ((ln:real->real)
    ((real_add:real->real->real)
     ((real_pow:real->num->real)
      ((real_inv:real->real)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     4)
    ((real_of_num:num->real)1))))))))) =
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real) ((real_of_num:num->real)0)
          ((real_of_num:num->real)0))
         ((real_of_num:num->real)0))
         ((real_of_num:num->real)0)))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_sub:real->real->real) ((real_of_num:num->real)0)
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_add:real->real->real) ((real_of_num:num->real)0)
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_mul:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)0)
      ((real_add:real->real->real) ((real_of_num:num->real)0)
      ((real_of_num:num->real)1)))
     ((real_inv:real->real)
     ((real_add:real->real->real)
      ((real_sub:real->real->real) ((real_of_num:num->real)0)
      ((real_of_num:num->real)0))
     ((real_of_num:num->real)1)))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)0)
     ((real_of_num:num->real)1))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_sub:real->real->real) ((real_of_num:num->real)0)
     ((real_of_num:num->real)1))))
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real) ((real_of_num:num->real)0)))
    ((ln:real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)0)
    ((real_of_num:num->real)1)))))))))
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((real_inv:real->real)
                ((real_of_num:num->real)(8 * (n:num) + 1))))
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_inv:real->real)
               ((real_of_num:num->real)(8 * (n:num) + 4)))))
              ((real_mul:real->real->real) ((real_of_num:num->real)1)
              ((real_inv:real->real)
              ((real_of_num:num->real)(8 * (n:num) + 5)))))
             ((real_mul:real->real->real) ((real_of_num:num->real)1)
             ((real_inv:real->real)
             ((real_of_num:num->real)(8 * (n:num) + 6)))))) sums
        (pi:real) [233]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM real_div; REAL_ADD_LID; REAL_ADD_RID]),77,232;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2))
           ((real_div:real->real->real)
            ((real_pow:real->num->real)
             ((real_inv:real->real)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            (8 * (n:num) + 1))
           ((real_of_num:num->real)(8 * (n:num) + 1)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_div:real->real->real)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           (8 * (n:num) + 4))
          ((real_of_num:num->real)(8 * (n:num) + 4)))))
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2))
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 5))
         ((real_of_num:num->real)(8 * (n:num) + 5))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 6))
         ((real_of_num:num->real)(8 * (n:num) + 6))))))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_sub:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_add:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real)
       ((real_pow:real->num->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       2)
      ((real_add:real->real->real)
       ((real_mul:real->real->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1)))
     ((real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_pow:real->num->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       2)
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((sqrt:real->real) ((real_of_num:num->real)2))))
     ((real_of_num:num->real)1))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     ((real_of_num:num->real)1))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     ((real_of_num:num->real)1))))
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_pow:real->num->real)
      ((real_inv:real->real)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     2)))
    ((ln:real->real)
    ((real_add:real->real->real)
     ((real_pow:real->num->real)
      ((real_inv:real->real)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     4)
    ((real_of_num:num->real)1))))))))) =
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2))
           ((real_div:real->real->real) ((real_of_num:num->real)0)
           ((real_of_num:num->real)(8 * (n:num) + 1)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_div:real->real->real) ((real_of_num:num->real)0)
          ((real_of_num:num->real)(8 * (n:num) + 4)))))
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2))
         ((real_div:real->real->real) ((real_of_num:num->real)0)
         ((real_of_num:num->real)(8 * (n:num) + 5))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real) ((real_of_num:num->real)0)
         ((real_of_num:num->real)(8 * (n:num) + 6))))))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_sub:real->real->real) ((real_of_num:num->real)0)
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_add:real->real->real) ((real_of_num:num->real)0)
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)0)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)0)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1)))
     ((real_add:real->real->real)
      ((real_sub:real->real->real) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) ((real_of_num:num->real)0)
      ((sqrt:real->real) ((real_of_num:num->real)2))))
     ((real_of_num:num->real)1))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)0)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     ((real_of_num:num->real)1))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)0)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     ((real_of_num:num->real)1))))
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real) ((real_of_num:num->real)0)))
    ((ln:real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)0)
    ((real_of_num:num->real)1)))))))))
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_div:real->real->real) ((real_of_num:num->real)4)
                ((real_of_num:num->real)(8 * (n:num) + 1)))
               ((real_div:real->real->real) ((real_of_num:num->real)2)
               ((real_of_num:num->real)(8 * (n:num) + 4))))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(8 * (n:num) + 5))))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(8 * (n:num) + 6))))) sums
        (pi:real) [234]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [real_div; REAL_MUL_LZERO; REAL_MUL_RZERO]),77,233;
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2))
           ((real_div:real->real->real)
            ((real_pow:real->num->real)
             ((real_inv:real->real)
             ((sqrt:real->real) ((real_of_num:num->real)2)))
            (8 * (n:num) + 1))
           ((real_of_num:num->real)(8 * (n:num) + 1)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_div:real->real->real)
           ((real_pow:real->num->real)
            ((real_inv:real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2)))
           (8 * (n:num) + 4))
          ((real_of_num:num->real)(8 * (n:num) + 4)))))
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2))
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 5))
         ((real_of_num:num->real)(8 * (n:num) + 5))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real)
           ((real_inv:real->real)
           ((sqrt:real->real) ((real_of_num:num->real)2)))
          (8 * (n:num) + 6))
         ((real_of_num:num->real)(8 * (n:num) + 6))))))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_sub:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_add:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real)
       ((real_pow:real->num->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       2)
      ((real_add:real->real->real)
       ((real_mul:real->real->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1)))
     ((real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_pow:real->num->real)
        ((real_inv:real->real)
        ((sqrt:real->real) ((real_of_num:num->real)2)))
       2)
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((sqrt:real->real) ((real_of_num:num->real)2))))
     ((real_of_num:num->real)1))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     ((real_of_num:num->real)1))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     ((real_of_num:num->real)1))))
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_pow:real->num->real)
      ((real_inv:real->real)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     2)))
    ((ln:real->real)
    ((real_add:real->real->real)
     ((real_pow:real->num->real)
      ((real_inv:real->real)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     4)
    ((real_of_num:num->real)1))))))))) =
    (real_sub:real->real->real)
    ((suminf:(num->real)->real)
    (\(n:num).
         (real_sub:real->real->real)
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)4)
           ((real_mul:real->real->real)
            ((sqrt:real->real) ((real_of_num:num->real)2))
           ((real_div:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)0)
            (8 * (n:num) + 1))
           ((real_of_num:num->real)(8 * (n:num) + 1)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)8)
          ((real_div:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)0)
           (8 * (n:num) + 4))
          ((real_of_num:num->real)(8 * (n:num) + 4)))))
         ((real_mul:real->real->real) ((real_of_num:num->real)4)
         ((real_mul:real->real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2))
         ((real_div:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)0)
          (8 * (n:num) + 5))
         ((real_of_num:num->real)(8 * (n:num) + 5))))))
         ((real_mul:real->real->real) ((real_of_num:num->real)8)
         ((real_div:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)0)
          (8 * (n:num) + 6))
         ((real_of_num:num->real)(8 * (n:num) + 6))))))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_sub:real->real->real) ((real_of_num:num->real)0)
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_pow:real->num->real)
      ((real_add:real->real->real) ((real_of_num:num->real)0)
      ((real_of_num:num->real)1))
     2))
    ((real_add:real->real->real)
     ((ln:real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)0) 2)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)0)
       ((sqrt:real->real) ((real_of_num:num->real)2)))
      ((real_of_num:num->real)1)))
     ((real_add:real->real->real)
      ((real_sub:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)0) 2)
      ((real_mul:real->real->real) ((real_of_num:num->real)0)
      ((sqrt:real->real) ((real_of_num:num->real)2))))
     ((real_of_num:num->real)1))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)0)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     ((real_of_num:num->real)1))))
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)0)
      ((sqrt:real->real) ((real_of_num:num->real)2)))
     ((real_of_num:num->real)1))))
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((atn:real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)0) 2)))
    ((ln:real->real)
    ((real_add:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)0) 4)
    ((real_of_num:num->real)1)))))))))
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_div:real->real->real) ((real_of_num:num->real)4)
                ((real_of_num:num->real)(8 * (n:num) + 1)))
               ((real_div:real->real->real) ((real_of_num:num->real)2)
               ((real_of_num:num->real)(8 * (n:num) + 4))))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(8 * (n:num) + 5))))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(8 * (n:num) + 6))))) sums
        (pi:real) [235] by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC
  [snd (EQ_IMP_RULE (SPEC_ALL REAL_POW_EQ_0));
  ARITH_RULE (parse_term "~(b = 0) ==> ~(a + b = 0)");
  ARITH_EQ]),77,234;
    ((real_lt:real->real->bool) ((real_of_num:num->real)0)
     ((real_inv:real->real)
     ((sqrt:real->real) ((real_of_num:num->real)2))) /\
     (!(x:real).
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          (x:real) /\
          (real_le:real->real->bool) (x:real)
          ((real_inv:real->real)
          ((sqrt:real->real) ((real_of_num:num->real)2)))
          ==> ((\(x:real).
                    (real_sub:real->real->real)
                    ((suminf:(num->real)->real)
                    (\(n:num).
                         (real_sub:real->real->real)
                         ((real_sub:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_mul:real->real->real)
                            ((real_of_num:num->real)4)
                           ((real_mul:real->real->real)
                            ((sqrt:real->real)
                            ((real_of_num:num->real)2))
                           ((real_div:real->real->real)
                            ((real_pow:real->num->real) (x:real)
                            (8 * (n:num) + 1))
                           ((real_of_num:num->real)(8 * (n:num) + 1)))))
                          ((real_mul:real->real->real)
                           ((real_of_num:num->real)8)
                          ((real_div:real->real->real)
                           ((real_pow:real->num->real) (x:real)
                           (8 * (n:num) + 4))
                          ((real_of_num:num->real)(8 * (n:num) + 4)))))
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)4)
                         ((real_mul:real->real->real)
                          ((sqrt:real->real)
                          ((real_of_num:num->real)2))
                         ((real_div:real->real->real)
                          ((real_pow:real->num->real) (x:real)
                          (8 * (n:num) + 5))
                         ((real_of_num:num->real)(8 * (n:num) + 5))))))
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)8)
                         ((real_div:real->real->real)
                          ((real_pow:real->num->real) (x:real)
                          (8 * (n:num) + 6))
                         ((real_of_num:num->real)(8 * (n:num) + 6))))))
                    ((real_add:real->real->real)
                     ((ln:real->real)
                     ((real_pow:real->num->real)
                      ((real_sub:real->real->real) (x:real)
                      ((real_of_num:num->real)1))
                     2))
                    ((real_add:real->real->real)
                     ((ln:real->real)
                     ((real_pow:real->num->real)
                      ((real_add:real->real->real) (x:real)
                      ((real_of_num:num->real)1))
                     2))
                    ((real_add:real->real->real)
                     ((ln:real->real)
                     ((real_div:real->real->real)
                      ((real_add:real->real->real)
                       ((real_pow:real->num->real) (x:real) 2)
                      ((real_add:real->real->real)
                       ((real_mul:real->real->real) (x:real)
                       ((sqrt:real->real) ((real_of_num:num->real)2)))
                      ((real_of_num:num->real)1)))
                     ((real_add:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_pow:real->num->real) (x:real) 2)
                      ((real_mul:real->real->real) (x:real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))))
                     ((real_of_num:num->real)1))))
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)2)
                     ((atn:real->real)
                     ((real_add:real->real->real)
                      ((real_mul:real->real->real) (x:real)
                      ((sqrt:real->real) ((real_of_num:num->real)2)))
                     ((real_of_num:num->real)1))))
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)2)
                     ((atn:real->real)
                     ((real_sub:real->real->real)
                      ((real_mul:real->real->real) (x:real)
                      ((sqrt:real->real) ((real_of_num:num->real)2)))
                     ((real_of_num:num->real)1))))
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)2)
                     ((atn:real->real)
                     ((real_pow:real->num->real) (x:real) 2)))
                    ((ln:real->real)
                    ((real_add:real->real->real)
                     ((real_pow:real->num->real) (x:real) 4)
                    ((real_of_num:num->real)1)))))))))) diffl
               (real_of_num:num->real)0)
              (x:real))
     ==> (\(x:real).
              (real_sub:real->real->real)
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((real_mul:real->real->real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6))))))
              ((real_add:real->real->real)
               ((ln:real->real)
               ((real_pow:real->num->real)
                ((real_sub:real->real->real) (x:real)
                ((real_of_num:num->real)1))
               2))
              ((real_add:real->real->real)
               ((ln:real->real)
               ((real_pow:real->num->real)
                ((real_add:real->real->real) (x:real)
                ((real_of_num:num->real)1))
               2))
              ((real_add:real->real->real)
               ((ln:real->real)
               ((real_div:real->real->real)
                ((real_add:real->real->real)
                 ((real_pow:real->num->real) (x:real) 2)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real) (x:real)
                 ((sqrt:real->real) ((real_of_num:num->real)2)))
                ((real_of_num:num->real)1)))
               ((real_add:real->real->real)
                ((real_sub:real->real->real)
                 ((real_pow:real->num->real) (x:real) 2)
                ((real_mul:real->real->real) (x:real)
                ((sqrt:real->real) ((real_of_num:num->real)2))))
               ((real_of_num:num->real)1))))
              ((real_add:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((atn:real->real)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) (x:real)
                ((sqrt:real->real) ((real_of_num:num->real)2)))
               ((real_of_num:num->real)1))))
              ((real_add:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((atn:real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real) (x:real)
                ((sqrt:real->real) ((real_of_num:num->real)2)))
               ((real_of_num:num->real)1))))
              ((real_sub:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((atn:real->real)
               ((real_pow:real->num->real) (x:real) 2)))
              ((ln:real->real)
              ((real_add:real->real->real)
               ((real_pow:real->num->real) (x:real) 4)
              ((real_of_num:num->real)1))))))))))
         ((real_inv:real->real)
         ((sqrt:real->real) ((real_of_num:num->real)2))) =
         (\(x:real).
              (real_sub:real->real->real)
              ((suminf:(num->real)->real)
              (\(n:num).
                   (real_sub:real->real->real)
                   ((real_sub:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)4)
                     ((real_mul:real->real->real)
                      ((sqrt:real->real) ((real_of_num:num->real)2))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (8 * (n:num) + 1))
                     ((real_of_num:num->real)(8 * (n:num) + 1)))))
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)8)
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (8 * (n:num) + 4))
                    ((real_of_num:num->real)(8 * (n:num) + 4)))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)4)
                   ((real_mul:real->real->real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 5))
                   ((real_of_num:num->real)(8 * (n:num) + 5))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)8)
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real)
                    (8 * (n:num) + 6))
                   ((real_of_num:num->real)(8 * (n:num) + 6))))))
              ((real_add:real->real->real)
               ((ln:real->real)
               ((real_pow:real->num->real)
                ((real_sub:real->real->real) (x:real)
                ((real_of_num:num->real)1))
               2))
              ((real_add:real->real->real)
               ((ln:real->real)
               ((real_pow:real->num->real)
                ((real_add:real->real->real) (x:real)
                ((real_of_num:num->real)1))
               2))
              ((real_add:real->real->real)
               ((ln:real->real)
               ((real_div:real->real->real)
                ((real_add:real->real->real)
                 ((real_pow:real->num->real) (x:real) 2)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real) (x:real)
                 ((sqrt:real->real) ((real_of_num:num->real)2)))
                ((real_of_num:num->real)1)))
               ((real_add:real->real->real)
                ((real_sub:real->real->real)
                 ((real_pow:real->num->real) (x:real) 2)
                ((real_mul:real->real->real) (x:real)
                ((sqrt:real->real) ((real_of_num:num->real)2))))
               ((real_of_num:num->real)1))))
              ((real_add:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((atn:real->real)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) (x:real)
                ((sqrt:real->real) ((real_of_num:num->real)2)))
               ((real_of_num:num->real)1))))
              ((real_add:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((atn:real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real) (x:real)
                ((sqrt:real->real) ((real_of_num:num->real)2)))
               ((real_of_num:num->real)1))))
              ((real_sub:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((atn:real->real)
               ((real_pow:real->num->real) (x:real) 2)))
              ((ln:real->real)
              ((real_add:real->real->real)
               ((real_pow:real->num->real) (x:real) 4)
              ((real_of_num:num->real)1))))))))))
         ((real_of_num:num->real)0))
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_div:real->real->real) ((real_of_num:num->real)4)
                ((real_of_num:num->real)(8 * (n:num) + 1)))
               ((real_div:real->real->real) ((real_of_num:num->real)2)
               ((real_of_num:num->real)(8 * (n:num) + 4))))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(8 * (n:num) + 5))))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(8 * (n:num) + 6))))) sums
        (pi:real) [236] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 2 (W
  ((o) ((o) (C SUBGOAL_THEN (fun th -> REWRITE_TAC [th])) (funpow 2 lhand))
     snd))),77,99,235;
    (!(a:real) (b:real).
         (real_lt:real->real->bool) (a:real) (b:real) /\
         (!(x:real).
              (real_le:real->real->bool) (a:real) (x:real) /\
              (real_le:real->real->bool) (x:real) (b:real)
              ==> ((\(x:real).
                        (real_sub:real->real->real)
                        ((suminf:(num->real)->real)
                        (\(n:num).
                             (real_sub:real->real->real)
                             ((real_sub:real->real->real)
                              ((real_sub:real->real->real)
                               ((real_mul:real->real->real)
                                ((real_of_num:num->real)4)
                               ((real_mul:real->real->real)
                                ((sqrt:real->real)
                                ((real_of_num:num->real)2))
                               ((real_div:real->real->real)
                                ((real_pow:real->num->real) (x:real)
                                (8 * (n:num) + 1))
                               ((real_of_num:num->real)
                               (8 * (n:num) +
                                1)))))
                              ((real_mul:real->real->real)
                               ((real_of_num:num->real)8)
                              ((real_div:real->real->real)
                               ((real_pow:real->num->real) (x:real)
                               (8 * (n:num) + 4))
                              ((real_of_num:num->real)
                              (8 * (n:num) + 4)))))
                             ((real_mul:real->real->real)
                              ((real_of_num:num->real)4)
                             ((real_mul:real->real->real)
                              ((sqrt:real->real)
                              ((real_of_num:num->real)2))
                             ((real_div:real->real->real)
                              ((real_pow:real->num->real) (x:real)
                              (8 * (n:num) + 5))
                             ((real_of_num:num->real)(8 * (n:num) + 5))))))
                             ((real_mul:real->real->real)
                              ((real_of_num:num->real)8)
                             ((real_div:real->real->real)
                              ((real_pow:real->num->real) (x:real)
                              (8 * (n:num) + 6))
                             ((real_of_num:num->real)(8 * (n:num) + 6))))))
                        ((real_add:real->real->real)
                         ((ln:real->real)
                         ((real_pow:real->num->real)
                          ((real_sub:real->real->real) (x:real)
                          ((real_of_num:num->real)1))
                         2))
                        ((real_add:real->real->real)
                         ((ln:real->real)
                         ((real_pow:real->num->real)
                          ((real_add:real->real->real) (x:real)
                          ((real_of_num:num->real)1))
                         2))
                        ((real_add:real->real->real)
                         ((ln:real->real)
                         ((real_div:real->real->real)
                          ((real_add:real->real->real)
                           ((real_pow:real->num->real) (x:real) 2)
                          ((real_add:real->real->real)
                           ((real_mul:real->real->real) (x:real)
                           ((sqrt:real->real)
                           ((real_of_num:num->real)2)))
                          ((real_of_num:num->real)1)))
                         ((real_add:real->real->real)
                          ((real_sub:real->real->real)
                           ((real_pow:real->num->real) (x:real) 2)
                          ((real_mul:real->real->real) (x:real)
                          ((sqrt:real->real)
                          ((real_of_num:num->real)2))))
                         ((real_of_num:num->real)1))))
                        ((real_add:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)2)
                         ((atn:real->real)
                         ((real_add:real->real->real)
                          ((real_mul:real->real->real) (x:real)
                          ((sqrt:real->real)
                          ((real_of_num:num->real)2)))
                         ((real_of_num:num->real)1))))
                        ((real_add:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)2)
                         ((atn:real->real)
                         ((real_sub:real->real->real)
                          ((real_mul:real->real->real) (x:real)
                          ((sqrt:real->real)
                          ((real_of_num:num->real)2)))
                         ((real_of_num:num->real)1))))
                        ((real_sub:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)2)
                         ((atn:real->real)
                         ((real_pow:real->num->real) (x:real) 2)))
                        ((ln:real->real)
                        ((real_add:real->real->real)
                         ((real_pow:real->num->real) (x:real) 4)
                        ((real_of_num:num->real)1)))))))))) diffl
                   (real_of_num:num->real)0)
                  (x:real))
         ==> (\(x:real).
                  (real_sub:real->real->real)
                  ((suminf:(num->real)->real)
                  (\(n:num).
                       (real_sub:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)4)
                         ((real_mul:real->real->real)
                          ((sqrt:real->real)
                          ((real_of_num:num->real)2))
                         ((real_div:real->real->real)
                          ((real_pow:real->num->real) (x:real)
                          (8 * (n:num) + 1))
                         ((real_of_num:num->real)(8 * (n:num) + 1)))))
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)8)
                        ((real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         (8 * (n:num) + 4))
                        ((real_of_num:num->real)(8 * (n:num) + 4)))))
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)4)
                       ((real_mul:real->real->real)
                        ((sqrt:real->real) ((real_of_num:num->real)2))
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real) (x:real)
                        (8 * (n:num) + 5))
                       ((real_of_num:num->real)(8 * (n:num) + 5))))))
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)8)
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real) (x:real)
                        (8 * (n:num) + 6))
                       ((real_of_num:num->real)(8 * (n:num) + 6))))))
                  ((real_add:real->real->real)
                   ((ln:real->real)
                   ((real_pow:real->num->real)
                    ((real_sub:real->real->real) (x:real)
                    ((real_of_num:num->real)1))
                   2))
                  ((real_add:real->real->real)
                   ((ln:real->real)
                   ((real_pow:real->num->real)
                    ((real_add:real->real->real) (x:real)
                    ((real_of_num:num->real)1))
                   2))
                  ((real_add:real->real->real)
                   ((ln:real->real)
                   ((real_div:real->real->real)
                    ((real_add:real->real->real)
                     ((real_pow:real->num->real) (x:real) 2)
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real) (x:real)
                     ((sqrt:real->real) ((real_of_num:num->real)2)))
                    ((real_of_num:num->real)1)))
                   ((real_add:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_pow:real->num->real) (x:real) 2)
                    ((real_mul:real->real->real) (x:real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))))
                   ((real_of_num:num->real)1))))
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((atn:real->real)
                   ((real_add:real->real->real)
                    ((real_mul:real->real->real) (x:real)
                    ((sqrt:real->real) ((real_of_num:num->real)2)))
                   ((real_of_num:num->real)1))))
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((atn:real->real)
                   ((real_sub:real->real->real)
                    ((real_mul:real->real->real) (x:real)
                    ((sqrt:real->real) ((real_of_num:num->real)2)))
                   ((real_of_num:num->real)1))))
                  ((real_sub:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((atn:real->real)
                   ((real_pow:real->num->real) (x:real) 2)))
                  ((ln:real->real)
                  ((real_add:real->real->real)
                   ((real_pow:real->num->real) (x:real) 4)
                  ((real_of_num:num->real)1))))))))))
             (b:real) =
             (\(x:real).
                  (real_sub:real->real->real)
                  ((suminf:(num->real)->real)
                  (\(n:num).
                       (real_sub:real->real->real)
                       ((real_sub:real->real->real)
                        ((real_sub:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)4)
                         ((real_mul:real->real->real)
                          ((sqrt:real->real)
                          ((real_of_num:num->real)2))
                         ((real_div:real->real->real)
                          ((real_pow:real->num->real) (x:real)
                          (8 * (n:num) + 1))
                         ((real_of_num:num->real)(8 * (n:num) + 1)))))
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)8)
                        ((real_div:real->real->real)
                         ((real_pow:real->num->real) (x:real)
                         (8 * (n:num) + 4))
                        ((real_of_num:num->real)(8 * (n:num) + 4)))))
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)4)
                       ((real_mul:real->real->real)
                        ((sqrt:real->real) ((real_of_num:num->real)2))
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real) (x:real)
                        (8 * (n:num) + 5))
                       ((real_of_num:num->real)(8 * (n:num) + 5))))))
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)8)
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real) (x:real)
                        (8 * (n:num) + 6))
                       ((real_of_num:num->real)(8 * (n:num) + 6))))))
                  ((real_add:real->real->real)
                   ((ln:real->real)
                   ((real_pow:real->num->real)
                    ((real_sub:real->real->real) (x:real)
                    ((real_of_num:num->real)1))
                   2))
                  ((real_add:real->real->real)
                   ((ln:real->real)
                   ((real_pow:real->num->real)
                    ((real_add:real->real->real) (x:real)
                    ((real_of_num:num->real)1))
                   2))
                  ((real_add:real->real->real)
                   ((ln:real->real)
                   ((real_div:real->real->real)
                    ((real_add:real->real->real)
                     ((real_pow:real->num->real) (x:real) 2)
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real) (x:real)
                     ((sqrt:real->real) ((real_of_num:num->real)2)))
                    ((real_of_num:num->real)1)))
                   ((real_add:real->real->real)
                    ((real_sub:real->real->real)
                     ((real_pow:real->num->real) (x:real) 2)
                    ((real_mul:real->real->real) (x:real)
                    ((sqrt:real->real) ((real_of_num:num->real)2))))
                   ((real_of_num:num->real)1))))
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((atn:real->real)
                   ((real_add:real->real->real)
                    ((real_mul:real->real->real) (x:real)
                    ((sqrt:real->real) ((real_of_num:num->real)2)))
                   ((real_of_num:num->real)1))))
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((atn:real->real)
                   ((real_sub:real->real->real)
                    ((real_mul:real->real->real) (x:real)
                    ((sqrt:real->real) ((real_of_num:num->real)2)))
                   ((real_of_num:num->real)1))))
                  ((real_sub:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((atn:real->real)
                   ((real_pow:real->num->real) (x:real) 2)))
                  ((ln:real->real)
                  ((real_add:real->real->real)
                   ((real_pow:real->num->real) (x:real) 4)
                  ((real_of_num:num->real)1))))))))))
             (a:real))
    ==> (\(n:num).
             (real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)16)
             (n:num)))
             ((real_sub:real->real->real)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real)
                ((real_div:real->real->real) ((real_of_num:num->real)4)
                ((real_of_num:num->real)(8 * (n:num) + 1)))
               ((real_div:real->real->real) ((real_of_num:num->real)2)
               ((real_of_num:num->real)(8 * (n:num) + 4))))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)(8 * (n:num) + 5))))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(8 * (n:num) + 6))))) sums
        (pi:real) [237]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "&0"; parse_term "inv(sqrt(&2))"])))),77,236;
    (\(n:num).
         (real_mul:real->real->real)
         ((real_inv:real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)16)
         (n:num)))
         ((real_sub:real->real->real)
          ((real_sub:real->real->real)
           ((real_sub:real->real->real)
            ((real_div:real->real->real) ((real_of_num:num->real)4)
            ((real_of_num:num->real)(8 * (n:num) + 1)))
           ((real_div:real->real->real) ((real_of_num:num->real)2)
           ((real_of_num:num->real)(8 * (n:num) + 4))))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)(8 * (n:num) + 5))))
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)(8 * (n:num) + 6))))) sums
    (pi:real) [238] by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPEC
     (parse_term
        "\\x. suminf (\\n. &4 * sqrt (&2) * x pow (8 * n + 1) / &(8 * n + 1) -\n                    &8 * x pow (8 * n + 4) / &(8 * n + 4) -\n                    &4 * sqrt (&2) * x pow (8 * n + 5) / &(8 * n + 5) -\n                    &8 * x pow (8 * n + 6) / &(8 * n + 6)) -\n        (ln ((x - &1) pow 2) +\n         ln((x + &1) pow 2) +\n         ln((x pow 2 + x * sqrt (&2) + &1) /\n            (x pow 2 - x * sqrt (&2) + &1)) +\n         &2 * atn (x * sqrt (&2) + &1) +\n         &2 * atn (x * sqrt (&2) - &1) +\n         &2 * atn (x pow 2) - ln (x pow 4 + &1))")
     DIFF_ISCONST_END_SIMPLE)),77,237;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),77,238;
qed by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN
  (parse_term
     "!x. abs(x) < &1\n        ==> ((\\x. suminf (\\n. &4 * sqrt(&2) * x pow (8 * n + 1) / &(8 * n + 1) -\n                              &8 * x pow (8 * n + 4) / &(8 * n + 4) -\n                              &4 * sqrt(&2) * x pow (8 * n + 5) / &(8 * n + 5) -\n                              &8 * x pow (8 * n + 6) / &(8 * n + 6)))\n             diffl\n              (&4 * sqrt(&2) -\n               &8 * x pow 3 -\n               &4 * sqrt(&2) * x pow 4 -\n               &8 * x pow 5) / (&1 - x pow 8))(x)")
  ASSUME_TAC),2,76;
|miz}));;

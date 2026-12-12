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
  ("@binding:Examples/polylog.ml:247:4:POLYLOG_DERIVATIVE:0", {miz|!a b x.
    ~(a = 0) /\ ~(b = 0) /\ real_lt (real_abs x) (real_of_num 1)
    ==> ((\x.
              suminf
              (\n.
                   real_div (real_pow x (a * n + b))
                   (real_of_num (a * n + b)))) diffl
         real_div (real_pow x (b - 1))
         (real_sub (real_of_num 1) (real_pow x a)))
        x [1]
proof
  !b a x.
      real_lt (real_abs x) (real_of_num 1)
      ==> ~(b = 0)
      ==> ~(a = 0)
      ==> ((\x.
                suminf
                (\n.
                     real_div (real_pow x (a * n + b))
                     (real_of_num (a * n + b)))) diffl
           real_div (real_pow x (b - 1))
           (real_sub (real_of_num 1) (real_pow x a)))
          x [2]
  proof
    let b a be num;
    let x be real;
    assume real_lt (real_abs x) (real_of_num 1) [3];
    assume ~(b = 0) [4];
    assume ~(a = 0) [5];
    ~(a = 0) /\
    real_le (real_of_num 0) (real_abs x) /\
    real_lt (real_abs x) (real_of_num 1) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [REAL_ABS_POS]),5,4,3;
    real_lt (real_pow (real_abs x) a) (real_pow (real_of_num 1) a) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_LT2),5,4,3,6;
    real_lt (real_pow (real_abs x) a) (real_of_num 1) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBST1_TAC (SYM (SPEC (parse_term "a:num") REAL_POW_ONE))),5,4,3,7;
    real_lt (real_abs (real_pow x a)) (real_of_num 1) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_POW]),5,4,3,8;
    real_lt (real_abs (real_pow x a)) (real_of_num 1)
    ==> ((\x.
    suminf
    (\n. real_div (real_pow x (a * n + b)) (real_of_num (a * n + b)))) diffl
    real_div (real_pow x (b - 1)) (real_sub (real_of_num 1) (real_pow x a)))
    x [10]
    proof
      assume real_lt (real_abs (real_pow x a)) (real_of_num 1) [11];
      (\n. real_pow (real_pow x a) n) sums
      real_inv (real_sub (real_of_num 1) (real_pow x a))
      ==> ((\x.
                suminf
                (\n.
                     real_div (real_pow x (a * n + b))
                     (real_of_num (a * n + b)))) diffl
           real_div (real_pow x (b - 1))
           (real_sub (real_of_num 1) (real_pow x a)))
          x [12]
      proof
        assume (\n. real_pow (real_pow x a) n) sums
               real_inv (real_sub (real_of_num 1) (real_pow x a)) [13];
        !k.
            real_div
            (real_add (real_abs (real_pow x a)) (real_of_num 1))
            (real_of_num 2) =
            k
            ==> summable
                (\n.
                     real_mul (real_inv (real_of_num (a * n + b)))
                     (real_pow k n)) /\
                real_lt (real_abs (real_pow x a)) (real_abs k) [14]
        proof
          let k be real;
          assume real_div
                 (real_add (real_abs (real_pow x a)) (real_of_num 1))
                 (real_of_num 2) =
                 k [15];
          real_lt (real_abs (real_pow x a)) (real_of_num 1)
          ==> real_lt
              (real_mul (real_abs (real_pow x a)) (real_of_num 2))
              (real_abs
              (real_add (real_abs (real_pow x a)) (real_of_num 1))) /\
              real_lt
              (real_abs
              (real_add (real_abs (real_pow x a)) (real_of_num 1)))
              (real_mul (real_of_num 1) (real_of_num 2)) [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,3,13,15;
          real_lt (real_mul (real_abs (real_pow x a)) (real_of_num 2))
          (real_abs
          (real_add (real_abs (real_pow x a)) (real_of_num 1))) /\
          real_lt
          (real_abs
          (real_add (real_abs (real_pow x a)) (real_of_num 1)))
          (real_mul (real_of_num 1) (real_of_num 2)) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "abs(x pow a) < &1")),5,4,3,11,13,15,16;
          real_lt (real_abs (real_pow x a))
          (real_abs
          (real_div
           (real_add (real_abs (real_pow x a)) (real_of_num 1))
          (real_of_num 2))) /\
          real_lt
          (real_abs
          (real_div
           (real_add (real_abs (real_pow x a)) (real_of_num 1))
          (real_of_num 2)))
          (real_of_num 1) [18] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [REAL_ABS_DIV;
  REAL_ABS_NUM;
  REAL_LT_RDIV_EQ;
  REAL_LT_LDIV_EQ;
  REAL_OF_NUM_LT;
  ARITH]),5,4,3,11,13,15,17;
          real_lt (real_abs (real_pow x a)) (real_abs k) /\
          real_lt (real_abs k) (real_of_num 1) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "k"),5,4,3,11,13,15,18;
          real_lt (real_abs k) (real_of_num 1)
          ==> real_lt (real_abs (real_pow x a)) (real_abs k)
          ==> summable
              (\n.
                   real_mul (real_inv (real_of_num (a * n + b)))
                   (real_pow k n)) /\
              real_lt (real_abs (real_pow x a)) (real_abs k) [20]
          proof
            assume real_lt (real_abs k) (real_of_num 1) [21];
            assume real_lt (real_abs (real_pow x a)) (real_abs k) [22];
            !n.
                n >= 0
                ==> real_le
                    (real_abs
                    ((\n.
                          real_mul (real_inv (real_of_num (a * n + b)))
                          (real_pow k n))
                    n))
                    ((\n. real_pow (real_abs k) n) n) [23]
            proof
              let n be num;
              n >= 0
              ==> real_le
                  (real_abs
                  ((\n.
                        real_mul (real_inv (real_of_num (a * n + b)))
                        (real_pow k n))
                  n))
                  ((\n. real_pow (real_abs k) n) n) [24]
              proof
                assume n >= 0 [25];
                real_le (real_of_num 1) (real_of_num (a * n + b)) [26]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [REAL_OF_NUM_LE; ARITH_RULE (parse_term "~(b = 0) ==> 1 <= a + b")]),5,4,3,11,13,15,22,21,25;
                real_le (real_of_num 0) (real_abs (real_pow k n)) /\
                real_le (real_of_num 1) (real_of_num (a * n + b)) [27]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_POS]),5,4,3,11,13,15,22,21,25,26;
                real_le
                (real_mul (real_abs (real_pow k n)) (real_of_num 1))
                (real_mul (real_abs (real_pow k n))
                (real_of_num (a * n + b))) [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),5,4,3,11,13,15,22,21,25,27;
                real_le (real_abs (real_pow k n))
                (real_mul (real_abs (real_pow k n))
                (real_of_num (a * n + b))) [29]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID]),5,4,3,11,13,15,22,21,25,28;
                real_le
                (real_div (real_abs (real_pow k n))
                (real_of_num (a * n + b)))
                (real_abs (real_pow k n)) [30]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_LE_LDIV_EQ;
  REAL_OF_NUM_LT;
  ARITH_RULE (parse_term "~(b = 0) ==> 0 < a + b")]),5,4,3,11,13,15,22,21,25,29;
                real_le
                (real_abs
                (real_mul (real_pow k n)
                (real_inv (real_of_num (a * n + b)))))
                (real_pow (real_abs k) n) [31]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM real_div; REAL_ABS_DIV; GSYM REAL_ABS_POW; REAL_ABS_NUM]),5,4,3,11,13,15,22,21,25,30;
                real_le
                (real_abs
                (real_mul (real_inv (real_of_num (a * n + b)))
                (real_pow k n)))
                (real_pow (real_abs k) n) [32]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),5,4,3,11,13,15,22,21,25,31;
              qed
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),5,4,3,11,13,15,22,21,25,32;
            qed
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC)),5,4,3,11,13,15,22,21,24;
            ?N.
                !n.
                    n >= N
                    ==> real_le
                        (real_abs
                        ((\n.
                              real_mul
                              (real_inv (real_of_num (a * n + b)))
                              (real_pow k n))
                        n))
                        ((\n. real_pow (real_abs k) n) n) [33]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "0"))),5,4,3,11,13,15,22,21,23;
            (\n. real_pow (real_abs k) n) sums
            real_inv (real_sub (real_of_num 1) (real_abs k)) [34]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [GP; REAL_ABS_ABS]),5,4,3,11,13,15,22,21;
            ?s. (\n. real_pow (real_abs k) n) sums s [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "inv(&1 - abs k)")),5,4,3,11,13,15,22,21,34;
            summable (\n. real_pow (real_abs k) n) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [summable]),5,4,3,11,13,15,22,21,35;
            (?N.
                 !n.
                     n >= N
                     ==> real_le
                         (real_abs
                         ((\n.
                               real_mul
                               (real_inv (real_of_num (a * n + b)))
                               (real_pow k n))
                         n))
                         ((\n. real_pow (real_abs k) n) n)) /\
            summable (\n. real_pow (real_abs k) n) [37]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC)),5,4,3,11,13,15,22,21,33,36;
            ?g.
                (?N.
                     !n.
                         n >= N
                         ==> real_le
                             (real_abs
                             ((\n.
                                   real_mul
                                   (real_inv (real_of_num (a * n + b)))
                                   (real_pow k n))
                             n))
                             (g n)) /\
                summable g [38]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\n. abs(k) pow n"))),5,4,3,11,13,15,22,21,37;
            summable
            (\n.
                 real_mul (real_inv (real_of_num (a * n + b)))
                 (real_pow k n)) [39]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SER_COMPAR),5,4,3,11,13,15,22,21,38;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,11,13,15,22,21,39;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "abs(x pow a) < abs(k) /\\ abs(k) < &1")
  STRIP_ASSUME_TAC),5,4,3,11,13,15,19,20;
        summable
        (\n.
             real_mul (real_inv (real_of_num (a * n + b)))
             (real_pow
              (real_div
               (real_add (real_abs (real_pow x a)) (real_of_num 1))
              (real_of_num 2))
             n)) /\
        real_lt (real_abs (real_pow x a))
        (real_abs
        (real_div (real_add (real_abs (real_pow x a)) (real_of_num 1))
        (real_of_num 2))) [40]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "k = (abs(x pow a) + &1) / &2")),5,4,3,11,13,14;
        ?K.
            summable
            (\n.
                 real_mul (real_inv (real_of_num (a * n + b)))
                 (real_pow K n)) /\
            real_lt (real_abs (real_pow x a)) (real_abs K) [41]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(abs(x pow a) + &1) / &2")),5,4,3,11,13,40;
        ((\x.
              suminf
              (\n.
                   real_mul (real_inv (real_of_num (a * n + b)))
                   (real_pow x n))) diffl
         suminf
         (\n.
              real_mul
              (diffs (\n. real_inv (real_of_num (a * n + b))) n)
              (real_pow (real_pow x a) n)))
        (real_pow x a) [42]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TERMDIFF_STRONG),5,4,3,11,13,41;
        !n.
            n >= 0
            ==> real_le
                (real_abs
                ((\n.
                      real_mul
                      (real_div (real_of_num (SUC n))
                      (real_of_num (a * SUC n + b)))
                      (real_pow (real_pow x a) n))
                n))
                ((\n. real_pow (real_abs (real_pow x a)) n) n) [43]
        proof
          let n be num;
          n >= 0
          ==> real_le
              (real_abs
              ((\n.
                    real_mul
                    (real_div (real_of_num (SUC n))
                    (real_of_num (a * SUC n + b)))
                    (real_pow (real_pow x a) n))
              n))
              ((\n. real_pow (real_abs (real_pow x a)) n) n) [44]
          proof
            assume n >= 0 [45];
            1 * SUC n <= a * SUC n [46]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [LE_MULT_RCANCEL; ARITH_RULE (parse_term "1 <= n <=> ~(n = 0)")]),5,4,3,11,13,45;
            SUC n <= a * SUC n + b [47]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "1 * n <= b ==> n <= b + c"))),5,4,3,11,13,45,46;
            real_le
            (real_abs
            (real_div (real_of_num (SUC n))
            (real_of_num (a * SUC n + b))))
            (real_of_num 1) [48] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_OF_NUM_LE;
  REAL_OF_NUM_LT;
  REAL_ABS_DIV;
  REAL_ABS_NUM;
  ARITH_RULE (parse_term "~(b = 0) ==> 0 < a + b /\\ 1 <= a + b");
  REAL_MUL_LID;
  REAL_LE_LDIV_EQ]),5,4,3,11,13,45,47;
            real_le
            (real_abs
            (real_div (real_of_num (SUC n))
            (real_of_num (a * SUC n + b))))
            (real_of_num 1) /\
            real_le (real_of_num 0)
            (real_abs (real_pow (real_pow x a) n)) [49]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_POS]),5,4,3,11,13,45,48;
            real_le
            (real_mul
             (real_abs
             (real_div (real_of_num (SUC n))
             (real_of_num (a * SUC n + b))))
            (real_abs (real_pow (real_pow x a) n)))
            (real_mul (real_of_num 1)
            (real_abs (real_pow (real_pow x a) n))) [50]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_RMUL),5,4,3,11,13,45,49;
            real_le
            (real_mul
             (real_abs
             (real_div (real_of_num (SUC n))
             (real_of_num (a * SUC n + b))))
            (real_abs (real_pow (real_pow x a) n)))
            (real_abs (real_pow (real_pow x a) n)) [51]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID]),5,4,3,11,13,45,50;
            real_le
            (real_mul
             (real_abs
             (real_div (real_of_num (SUC n))
             (real_of_num (a * SUC n + b))))
            (real_abs (real_pow (real_pow x a) n)))
            (real_pow (real_abs (real_pow x a)) n) [52]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_ABS_POW]),5,4,3,11,13,45,51;
            real_le
            (real_abs
            (real_mul
             (real_div (real_of_num (SUC n))
             (real_of_num (a * SUC n + b)))
            (real_pow (real_pow x a) n)))
            (real_pow (real_abs (real_pow x a)) n) [53]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ABS_MUL]),5,4,3,11,13,45,52;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),5,4,3,11,13,45,53;
        qed
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC)),5,4,3,11,13,44;
        ?N.
            !n.
                n >= N
                ==> real_le
                    (real_abs
                    ((\n.
                          real_mul
                          (real_div (real_of_num (SUC n))
                          (real_of_num (a * SUC n + b)))
                          (real_pow (real_pow x a) n))
                    n))
                    ((\n. real_pow (real_abs (real_pow x a)) n) n) [54]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "0"))),5,4,3,11,13,43;
        (\n. real_pow (real_abs (real_pow x a)) n) sums
        real_inv (real_sub (real_of_num 1) (real_abs (real_pow x a))) [55]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [GP; REAL_ABS_ABS]),5,4,3,11,13;
        ?s. (\n. real_pow (real_abs (real_pow x a)) n) sums s [56]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "inv(&1 - abs(x pow a))")),5,4,3,11,13,55;
        summable (\n. real_pow (real_abs (real_pow x a)) n) [57]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [summable]),5,4,3,11,13,56;
        (?N.
             !n.
                 n >= N
                 ==> real_le
                     (real_abs
                     ((\n.
                           real_mul
                           (real_div (real_of_num (SUC n))
                           (real_of_num (a * SUC n + b)))
                           (real_pow (real_pow x a) n))
                     n))
                     ((\n. real_pow (real_abs (real_pow x a)) n) n)) /\
        summable (\n. real_pow (real_abs (real_pow x a)) n) [58]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC)),5,4,3,11,13,54,57;
        ?g.
            (?N.
                 !n.
                     n >= N
                     ==> real_le
                         (real_abs
                         ((\n.
                               real_mul
                               (real_div (real_of_num (SUC n))
                               (real_of_num (a * SUC n + b)))
                               (real_pow (real_pow x a) n))
                         n))
                         (g n)) /\
            summable g [59]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\n. abs(x pow a) pow n"))),5,4,3,11,13,58;
        summable
        (\n.
             real_mul
             (real_div (real_of_num (SUC n))
             (real_of_num (a * SUC n + b)))
             (real_pow (real_pow x a) n)) [60]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SER_COMPAR),5,4,3,11,13,59;
        summable
        (\n.
             real_mul
             (real_div (real_of_num (SUC n))
             (real_of_num (a * SUC n + b)))
             (real_pow (real_pow x a) (SUC n - 1))) [61]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUC_SUB1]),5,4,3,11,13,60;
        summable
        (\n.
             real_mul
             (real_div (real_of_num (SUC n))
             (real_of_num (a * SUC n + b)))
             (real_pow (real_pow x a) (SUC n - 1)))
        ==> ((\x.
                  real_mul
                  (suminf
                  (\n.
                       real_mul (real_inv (real_of_num (a * n + b)))
                       (real_pow (real_pow x a) n)))
                  (real_pow x b)) diffl
             real_add
             (real_mul
              (real_mul
               (suminf
               (\n.
                    real_mul
                    (real_mul (real_of_num (SUC n))
                    (real_inv (real_of_num (a * SUC n + b))))
                    (real_pow (real_pow x a) n)))
              (real_mul (real_of_num a) (real_pow x (a - 1))))
             (real_pow x b))
             (real_mul (real_mul (real_of_num b) (real_pow x (b - 1)))
             (suminf
             (\n.
                  real_mul (real_inv (real_of_num (a * n + b)))
                  (real_pow (real_pow x a) n)))))
            x
        ==> ((\x.
                  suminf
                  (\n.
                       real_div (real_pow x (a * n + b))
                       (real_of_num (a * n + b)))) diffl
             real_div (real_pow x (b - 1))
             (real_sub (real_of_num 1) (real_pow x a)))
            x [62]
        proof
          assume summable
                 (\n.
                      real_mul
                      (real_div (real_of_num (SUC n))
                      (real_of_num (a * SUC n + b)))
                      (real_pow (real_pow x a) (SUC n - 1))) [63];
          !n.
              n >= 0
              ==> real_le
                  (real_abs
                  ((\n.
                        real_mul (real_inv (real_of_num (a * n + b)))
                        (real_pow (real_pow x a) n))
                  n))
                  ((\n. real_pow (real_abs (real_pow x a)) n) n) [64]
          proof
            let n be num;
            n >= 0
            ==> real_le
                (real_abs
                ((\n.
                      real_mul (real_inv (real_of_num (a * n + b)))
                      (real_pow (real_pow x a) n))
                n))
                ((\n. real_pow (real_abs (real_pow x a)) n) n) [65]
            proof
              assume n >= 0 [66];
              real_le (real_inv (real_of_num (a * n + b)))
              (real_of_num 1) [67] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [REAL_INV_LE_1;
  REAL_OF_NUM_LE;
  ARITH_RULE (parse_term "~(b = 0) ==> 1 <= a + b")]),5,4,3,11,13,63,66;
              real_le (real_abs (real_inv (real_of_num (a * n + b))))
              (real_of_num 1) [68]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_INV; REAL_ABS_NUM]),5,4,3,11,13,63,66,67;
              real_le (real_abs (real_inv (real_of_num (a * n + b))))
              (real_of_num 1) /\
              real_le (real_of_num 0)
              (real_abs (real_pow (real_pow x a) n)) [69]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_POS]),5,4,3,11,13,63,66,68;
              real_le
              (real_mul (real_abs (real_inv (real_of_num (a * n + b))))
              (real_abs (real_pow (real_pow x a) n)))
              (real_mul (real_of_num 1)
              (real_abs (real_pow (real_pow x a) n))) [70]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_RMUL),5,4,3,11,13,63,66,69;
              real_le
              (real_mul (real_abs (real_inv (real_of_num (a * n + b))))
              (real_abs (real_pow (real_pow x a) n)))
              (real_abs (real_pow (real_pow x a) n)) [71]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID]),5,4,3,11,13,63,66,70;
            qed
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_MUL; GSYM REAL_ABS_POW; REAL_ABS_NUM])),5,4,3,11,13,63,66,71;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC)),5,4,3,11,13,63,65;
          ?N.
              !n.
                  n >= N
                  ==> real_le
                      (real_abs
                      ((\n.
                            real_mul
                            (real_inv (real_of_num (a * n + b)))
                            (real_pow (real_pow x a) n))
                      n))
                      ((\n. real_pow (real_abs (real_pow x a)) n) n) [72]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "0"))),5,4,3,11,13,63,64;
          (?N.
               !n.
                   n >= N
                   ==> real_le
                       (real_abs
                       ((\n.
                             real_mul
                             (real_inv (real_of_num (a * n + b)))
                             (real_pow (real_pow x a) n))
                       n))
                       ((\n. real_pow (real_abs (real_pow x a)) n) n)) /\
          summable (\n. real_pow (real_abs (real_pow x a)) n) [73]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC)),5,4,3,11,13,63,72,57;
          ?g.
              (?N.
                   !n.
                       n >= N
                       ==> real_le
                           (real_abs
                           ((\n.
                                 real_mul
                                 (real_inv (real_of_num (a * n + b)))
                                 (real_pow (real_pow x a) n))
                           n))
                           (g n)) /\
              summable g [74]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\n. abs(x pow a) pow n"))),5,4,3,11,13,63,73;
          summable
          (\n.
               real_mul (real_inv (real_of_num (a * n + b)))
               (real_pow (real_pow x a) n)) [75]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SER_COMPAR),5,4,3,11,13,63,74;
          summable
          (\n.
               real_mul (real_inv (real_of_num (a * n + b)))
               (real_pow (real_pow x a) n))
          ==> summable
              (\n.
                   real_mul (real_inv (real_of_num (a * n + b)))
                   (real_pow (real_pow x a) n))
          ==> (\n.
                   real_mul
                   (real_mul (real_of_num a)
                   (real_mul (real_pow x (a - 1)) (real_pow x b)))
                   ((\n.
                         real_mul
                         (real_div (real_of_num n)
                         (real_of_num (a * n + b)))
                         (real_pow (real_pow x a) (n - 1)))
                   n)) sums
              real_mul
              (real_mul (real_of_num a)
              (real_mul (real_pow x (a - 1)) (real_pow x b)))
              (suminf
              (\n.
                   real_mul
                   (real_div (real_of_num (n + 1))
                   (real_of_num (a * (n + 1) + b)))
                   (real_pow (real_pow x a) n)))
          ==> ((\x.
                    real_mul
                    (suminf
                    (\n.
                         real_mul (real_inv (real_of_num (a * n + b)))
                         (real_pow (real_pow x a) n)))
                    (real_pow x b)) diffl
               real_add
               (real_mul
                (real_mul
                 (suminf
                 (\n.
                      real_mul
                      (real_div (real_of_num (n + 1))
                      (real_of_num (a * (n + 1) + b)))
                      (real_pow (real_pow x a) n)))
                (real_mul (real_of_num a) (real_pow x (a - 1))))
               (real_pow x b))
               (real_mul
                (real_mul (real_of_num b) (real_pow x (b - 1)))
               (suminf
               (\n.
                    real_mul (real_inv (real_of_num (a * n + b)))
                    (real_pow (real_pow x a) n)))))
              x
          ==> ((\x.
                    suminf
                    (\n.
                         real_div (real_pow x (a * n + b))
                         (real_of_num (a * n + b)))) diffl
               real_div (real_pow x (b - 1))
               (real_sub (real_of_num 1) (real_pow x a)))
              x [76]
          proof
            assume summable
                   (\n.
                        real_mul (real_inv (real_of_num (a * n + b)))
                        (real_pow (real_pow x a) n)) [77];
            !n.
                real_add
                (real_mul
                 (real_mul (real_of_num a)
                 (real_mul (real_pow x (a - 1)) (real_pow x b)))
                (real_mul
                 (real_div (real_of_num n) (real_of_num (a * n + b)))
                (real_pow (real_pow x a) (n - 1))))
                (real_mul
                 (real_mul (real_of_num b) (real_pow x (b - 1)))
                (real_mul (real_inv (real_of_num (a * n + b)))
                (real_pow (real_pow x a) n))) =
                real_pow x (a * n + b - 1) [78]
            proof
              let n be num;
              n = 0
              ==> real_add
                  (real_mul
                   (real_mul (real_of_num a)
                   (real_mul (real_pow x (a - 1)) (real_pow x b)))
                  (real_mul
                   (real_div (real_of_num n) (real_of_num (a * n + b)))
                  (real_pow (real_pow x a) (n - 1))))
                  (real_mul
                   (real_mul (real_of_num b) (real_pow x (b - 1)))
                  (real_mul (real_inv (real_of_num (a * n + b)))
                  (real_pow (real_pow x a) n))) =
                  real_pow x (a * n + b - 1) [79]
              proof
                assume n = 0 [80];
                real_mul (real_of_num b)
                (real_mul (real_pow x (b - 1))
                (real_inv (real_of_num b))) =
                real_pow x (b - 1) [81]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [GSYM real_div; REAL_DIV_LMUL; REAL_OF_NUM_EQ]),5,4,3,11,13,63,77,80;
                real_add (real_of_num 0)
                (real_mul
                 (real_mul (real_of_num b) (real_pow x (b - 1)))
                (real_mul (real_inv (real_of_num b)) (real_of_num 1))) =
                real_pow x (b - 1) [82]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ADD_LID; GSYM REAL_MUL_ASSOC; REAL_MUL_RID]),5,4,3,11,13,63,77,80,81;
                real_add
                (real_mul
                 (real_mul (real_of_num a)
                 (real_mul (real_pow x (a - 1)) (real_pow x b)))
                (real_mul (real_div (real_of_num 0) (real_of_num b))
                (real_of_num 1)))
                (real_mul
                 (real_mul (real_of_num b) (real_pow x (b - 1)))
                (real_mul (real_inv (real_of_num b)) (real_of_num 1))) =
                real_pow x (b - 1) [83]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; REAL_MUL_LZERO; REAL_MUL_RZERO]),5,4,3,11,13,63,77,80,82;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SUB_0; real_pow; MULT_CLAUSES; ADD_CLAUSES]),5,4,3,11,13,63,77,80,83;
              ~(n = 0)
              ==> real_add
                  (real_mul
                   (real_mul (real_of_num a)
                   (real_mul (real_pow x (a - 1)) (real_pow x b)))
                  (real_mul
                   (real_div (real_of_num n) (real_of_num (a * n + b)))
                  (real_pow (real_pow x a) (n - 1))))
                  (real_mul
                   (real_mul (real_of_num b) (real_pow x (b - 1)))
                  (real_mul (real_inv (real_of_num (a * n + b)))
                  (real_pow (real_pow x a) n))) =
                  real_pow x (a * n + b - 1) [84]
              proof
                assume ~(n = 0) [85];
                ~(n = 0) ==> n = SUC (n - 1) [86]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),5,4,3,11,13,63,77;
                n = SUC (n - 1) [87]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(n = 0)")),5,4,3,11,13,63,77,85,86;
                real_pow (real_pow x a) n =
                real_pow (real_pow x a) (SUC (n - 1)) [88]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,3,11,13,63,77,85,87;
                real_pow (real_pow x a) n =
                real_mul (real_pow x a)
                (real_pow (real_pow x a) (n - 1)) [89]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM (CONJUNCT2 real_pow)]),5,4,3,11,13,63,77,85,88;
                ~(a = 0) ==> a = SUC (a - 1) [90]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),4,3,11,13,63,77,85;
                a = SUC (a - 1) [91]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(a = 0)")),5,4,3,11,13,63,77,85,90;
                real_pow x a = real_pow x (SUC (a - 1)) [92]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,3,11,13,63,77,85,91;
                real_pow x a = real_mul x (real_pow x (a - 1)) [93]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM (CONJUNCT2 real_pow)]),5,4,3,11,13,63,77,85,92;
                ~(b = 0) ==> b = SUC (b - 1) [94]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),5,3,11,13,63,77,85;
                b = SUC (b - 1) [95]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(b = 0)")),5,4,3,11,13,63,77,85,94;
                real_pow x b = real_pow x (SUC (b - 1)) [96]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,3,11,13,63,77,85,95;
                real_pow x b = real_mul x (real_pow x (b - 1)) [97]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM (CONJUNCT2 real_pow)]),5,4,3,11,13,63,77,85,96;
                real_mul x
                (real_mul (real_pow x (a - 1))
                (real_mul (real_pow x (a * (n - 1)))
                (real_mul (real_pow x (b - 1))
                (real_div (real_of_num (a * n + b))
                (real_of_num (a * n + b)))))) =
                real_mul x
                (real_mul (real_pow x (a - 1))
                (real_mul (real_pow x (a * (n - 1)))
                (real_pow x (b - 1)))) [98]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [REAL_DIV_REFL;
  REAL_MUL_RID;
  REAL_OF_NUM_EQ;
  ARITH_RULE (parse_term "~(b = 0) ==> ~(a + b = 0)")]),5,4,3,11,13,63,77,85;
                real_mul x
                (real_mul (real_pow x (a - 1))
                (real_mul (real_pow x (a * (n - 1)))
                (real_mul (real_pow x (b - 1))
                (real_mul
                 (real_add (real_mul (real_of_num a) (real_of_num n))
                 (real_of_num b))
                (real_inv (real_of_num (a * n + b))))))) =
                real_mul x
                (real_mul (real_pow x (a - 1))
                (real_mul (real_pow x (a * (n - 1)))
                (real_pow x (b - 1)))) [99]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM real_div; REAL_OF_NUM_MUL; REAL_OF_NUM_ADD]),5,4,3,11,13,63,77,85,98;
                real_add
                (real_mul (real_of_num a)
                (real_mul (real_pow x (a - 1))
                (real_mul x
                (real_mul (real_pow x (b - 1))
                (real_mul (real_of_num n)
                (real_mul (real_inv (real_of_num (a * n + b)))
                (real_pow x (a * (n - 1)))))))))
                (real_mul (real_of_num b)
                (real_mul (real_pow x (b - 1))
                (real_mul (real_inv (real_of_num (a * n + b)))
                (real_mul x
                (real_mul (real_pow x (a - 1))
                (real_pow x (a * (n - 1)))))))) =
                real_mul x
                (real_mul (real_pow x (a - 1))
                (real_mul (real_pow x (a * (n - 1)))
                (real_pow x (b - 1)))) [100]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "a * xa1 * x * xb1 * n * i * xan1 + b * xb1 * i * x * xa1 * xan1 =\n      x * xa1 * xan1 * xb1 * (a * n + b) * i")]),5,4,3,11,13,63,77,85,99;
                real_add
                (real_mul
                 (real_mul (real_of_num a)
                 (real_mul (real_pow x (a - 1))
                 (real_mul x (real_pow x (b - 1)))))
                (real_mul
                 (real_div (real_of_num n) (real_of_num (a * n + b)))
                (real_pow x (a * (n - 1)))))
                (real_mul
                 (real_mul (real_of_num b) (real_pow x (b - 1)))
                (real_mul (real_inv (real_of_num (a * n + b)))
                (real_mul (real_mul x (real_pow x (a - 1)))
                (real_pow x (a * (n - 1)))))) =
                real_mul
                (real_mul (real_mul x (real_pow x (a - 1)))
                (real_pow x (a * (n - 1))))
                (real_pow x (b - 1)) [101]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; GSYM REAL_MUL_ASSOC]),5,4,3,11,13,63,77,85,100;
                real_add
                (real_mul
                 (real_mul (real_of_num a)
                 (real_mul (real_pow x (a - 1)) (real_pow x b)))
                (real_mul
                 (real_div (real_of_num n) (real_of_num (a * n + b)))
                (real_pow x (a * (n - 1)))))
                (real_mul
                 (real_mul (real_of_num b) (real_pow x (b - 1)))
                (real_mul (real_inv (real_of_num (a * n + b)))
                (real_mul (real_mul x (real_pow x (a - 1)))
                (real_pow x (a * (n - 1)))))) =
                real_mul
                (real_mul (real_mul x (real_pow x (a - 1)))
                (real_pow x (a * (n - 1))))
                (real_pow x (b - 1)) [102]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "x pow b = x * x pow (b - 1)") SUBST1_TAC),5,4,3,11,13,63,77,85,97,101;
                real_add
                (real_mul
                 (real_mul (real_of_num a)
                 (real_mul (real_pow x (a - 1)) (real_pow x b)))
                (real_mul
                 (real_div (real_of_num n) (real_of_num (a * n + b)))
                (real_pow x (a * (n - 1)))))
                (real_mul
                 (real_mul (real_of_num b) (real_pow x (b - 1)))
                (real_mul (real_inv (real_of_num (a * n + b)))
                (real_mul (real_pow x a) (real_pow x (a * (n - 1)))))) =
                real_mul
                (real_mul (real_pow x a) (real_pow x (a * (n - 1))))
                (real_pow x (b - 1)) [103]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "x pow a = x * x pow (a - 1)") SUBST1_TAC),5,4,3,11,13,63,77,85,93,102;
                real_add
                (real_mul
                 (real_mul (real_of_num a)
                 (real_mul (real_pow x (a - 1)) (real_pow x b)))
                (real_mul
                 (real_div (real_of_num n) (real_of_num (a * n + b)))
                (real_pow (real_pow x a) (n - 1))))
                (real_mul
                 (real_mul (real_of_num b) (real_pow x (b - 1)))
                (real_mul (real_inv (real_of_num (a * n + b)))
                (real_mul (real_pow x a)
                (real_pow (real_pow x a) (n - 1))))) =
                real_mul
                (real_mul (real_pow x a)
                (real_pow (real_pow x a) (n - 1)))
                (real_pow x (b - 1)) [104]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POW_POW]),5,4,3,11,13,63,77,85,103;
                real_add
                (real_mul
                 (real_mul (real_of_num a)
                 (real_mul (real_pow x (a - 1)) (real_pow x b)))
                (real_mul
                 (real_div (real_of_num n) (real_of_num (a * n + b)))
                (real_pow (real_pow x a) (n - 1))))
                (real_mul
                 (real_mul (real_of_num b) (real_pow x (b - 1)))
                (real_mul (real_inv (real_of_num (a * n + b)))
                (real_pow (real_pow x a) n))) =
                real_mul (real_pow (real_pow x a) n)
                (real_pow x (b - 1)) [105] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(x pow a) pow n = x pow a * (x pow a) pow (n - 1)")
  SUBST1_TAC),5,4,3,11,13,63,77,85,89,104;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POW_ADD; GSYM REAL_POW_POW]),5,4,3,11,13,63,77,85,105;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n = 0")),5,4,3,11,13,63,77,79,84;
            (\n. real_pow x (a * n)) sums
            real_inv (real_sub (real_of_num 1) (real_pow x a)) [106]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [GSYM REAL_POW_POW; GP]),5,4,3,11,13,63,77;
            (\n. real_mul (real_pow x (b - 1)) (real_pow x (a * n))) sums
            real_mul (real_pow x (b - 1))
            (real_inv (real_sub (real_of_num 1) (real_pow x a))) [107]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SER_CMUL),5,4,3,11,13,63,77,106;
            (\n. real_pow x (b - 1 + a * n)) sums
            real_div (real_pow x (b - 1))
            (real_sub (real_of_num 1) (real_pow x a)) [108]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POW_ADD; real_div]),5,4,3,11,13,63,77,107;
            (\n. real_pow x (a * n + b - 1)) sums
            real_div (real_pow x (b - 1))
            (real_sub (real_of_num 1) (real_pow x a)) [109]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),5,4,3,11,13,63,77,108;
            real_div (real_pow x (b - 1))
            (real_sub (real_of_num 1) (real_pow x a)) =
            suminf (\n. real_pow x (a * n + b - 1)) [110]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_UNIQ),5,4,3,11,13,63,77,109;
            !e.
                real_lt (real_of_num 0) e
                ==> (?d.
                         real_lt (real_of_num 0) d /\
                         (!x'.
                              real_lt (real_of_num 0)
                              (real_abs (real_sub x' (real_of_num 0))) /\
                              real_lt
                              (real_abs (real_sub x' (real_of_num 0)))
                              d
                              ==> real_lt
                                  (real_abs
                                  (real_sub
                                   (real_sub
                                    (real_div
                                     (real_sub
                                      (suminf
                                      (\n.
                                           real_div
                                           (real_pow (real_add x x')
                                           (a * n + b))
                                           (real_of_num (a * n + b))))
                                     (suminf
                                     (\n.
                                          real_div
                                          (real_pow x (a * n + b))
                                          (real_of_num (a * n + b)))))
                                    x')
                                   (real_div
                                    (real_sub
                                     (real_mul
                                      (real_pow (real_add x x') b)
                                     (suminf
                                     (\n.
                                          real_mul
                                          (real_inv
                                          (real_of_num (a * n + b)))
                                          (real_pow
                                           (real_pow (real_add x x') a)
                                          n))))
                                    (real_mul (real_pow x b)
                                    (suminf
                                    (\n.
                                         real_mul
                                         (real_inv
                                         (real_of_num (a * n + b)))
                                         (real_pow (real_pow x a) n)))))
                                   x'))
                                  (real_of_num 0)))
                                  e)) [111]
            proof
              let e be real;
              real_lt (real_of_num 0) e
              ==> (?d.
                       real_lt (real_of_num 0) d /\
                       (!x'.
                            real_lt (real_of_num 0)
                            (real_abs (real_sub x' (real_of_num 0))) /\
                            real_lt
                            (real_abs (real_sub x' (real_of_num 0)))
                            d
                            ==> real_lt
                                (real_abs
                                (real_sub
                                 (real_sub
                                  (real_div
                                   (real_sub
                                    (suminf
                                    (\n.
                                         real_div
                                         (real_pow (real_add x x')
                                         (a * n + b))
                                         (real_of_num (a * n + b))))
                                   (suminf
                                   (\n.
                                        real_div
                                        (real_pow x (a * n + b))
                                        (real_of_num (a * n + b)))))
                                  x')
                                 (real_div
                                  (real_sub
                                   (real_mul
                                    (real_pow (real_add x x') b)
                                   (suminf
                                   (\n.
                                        real_mul
                                        (real_inv
                                        (real_of_num (a * n + b)))
                                        (real_pow
                                         (real_pow (real_add x x') a)
                                        n))))
                                  (real_mul (real_pow x b)
                                  (suminf
                                  (\n.
                                       real_mul
                                       (real_inv
                                       (real_of_num (a * n + b)))
                                       (real_pow (real_pow x a) n)))))
                                 x'))
                                (real_of_num 0)))
                                e)) [112]
              proof
                assume real_lt (real_of_num 0) e [113];
                !h.
                    real_lt (real_of_num 0) (real_abs h) /\
                    real_lt (real_abs h)
                    (real_sub (real_of_num 1) (real_abs x))
                    ==> real_lt
                        (real_abs
                        (real_sub
                         (real_div
                          (real_sub
                           (suminf
                           (\n.
                                real_div
                                (real_pow (real_add x h) (a * n + b))
                                (real_of_num (a * n + b))))
                          (suminf
                          (\n.
                               real_div (real_pow x (a * n + b))
                               (real_of_num (a * n + b)))))
                         h)
                        (real_div
                         (real_sub
                          (real_mul (real_pow (real_add x h) b)
                          (suminf
                          (\n.
                               real_mul
                               (real_inv (real_of_num (a * n + b)))
                               (real_pow (real_pow (real_add x h) a) n))))
                         (real_mul (real_pow x b)
                         (suminf
                         (\n.
                              real_mul
                              (real_inv (real_of_num (a * n + b)))
                              (real_pow (real_pow x a) n)))))
                        h)))
                        e [114]
                proof
                  let h be real;
                  real_lt (real_abs h)
                  (real_sub (real_of_num 1) (real_abs x))
                  ==> real_lt (real_of_num 0) (real_abs h)
                  ==> real_lt
                      (real_abs
                      (real_sub
                       (real_div
                        (real_sub
                         (suminf
                         (\n.
                              real_div
                              (real_pow (real_add x h) (a * n + b))
                              (real_of_num (a * n + b))))
                        (suminf
                        (\n.
                             real_div (real_pow x (a * n + b))
                             (real_of_num (a * n + b)))))
                       h)
                      (real_div
                       (real_sub
                        (real_mul (real_pow (real_add x h) b)
                        (suminf
                        (\n.
                             real_mul
                             (real_inv (real_of_num (a * n + b)))
                             (real_pow (real_pow (real_add x h) a) n))))
                       (real_mul (real_pow x b)
                       (suminf
                       (\n.
                            real_mul
                            (real_inv (real_of_num (a * n + b)))
                            (real_pow (real_pow x a) n)))))
                      h)))
                      e [115]
                  proof
                    assume real_lt (real_abs h)
                           (real_sub (real_of_num 1) (real_abs x)) [116];
                    assume real_lt (real_of_num 0) (real_abs h) [117];
                    real_lt (real_abs h)
                    (real_sub (real_of_num 1) (real_abs x))
                    ==> real_lt (real_abs (real_add x h))
                        (real_of_num 1) [118]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,3,11,13,63,77,113,117;
                    real_lt (real_abs (real_add x h)) (real_of_num 1) [119]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "abs(h) < &1 - abs(x)")),5,4,3,11,13,63,77,113,117,116,118;
                    real_lt (real_abs (real_add x h)) (real_of_num 1)
                    ==> real_sub
                        (suminf
                        (\n.
                             real_div
                             (real_pow (real_add x h) (a * n + b))
                             (real_of_num (a * n + b))))
                        (suminf
                        (\n.
                             real_div (real_pow x (a * n + b))
                             (real_of_num (a * n + b)))) =
                        real_sub
                        (real_mul (real_pow (real_add x h) b)
                        (suminf
                        (\n.
                             real_mul
                             (real_inv (real_of_num (a * n + b)))
                             (real_pow (real_pow (real_add x h) a) n))))
                        (real_mul (real_pow x b)
                        (suminf
                        (\n.
                             real_mul
                             (real_inv (real_of_num (a * n + b)))
                             (real_pow (real_pow x a) n)))) [120]
                    proof
                      assume real_lt (real_abs (real_add x h))
                             (real_of_num 1) [121];
                      !z.
                          real_lt (real_abs z) (real_of_num 1)
                          ==> suminf
                              (\n.
                                   real_div (real_pow z (a * n + b))
                                   (real_of_num (a * n + b))) =
                              real_mul (real_pow z b)
                              (suminf
                              (\n.
                                   real_mul
                                   (real_inv (real_of_num (a * n + b)))
                                   (real_pow (real_pow z a) n))) [122]
                      proof
                        let z be real;
                        real_lt (real_abs z) (real_of_num 1)
                        ==> suminf
                            (\n.
                                 real_div (real_pow z (a * n + b))
                                 (real_of_num (a * n + b))) =
                            real_mul (real_pow z b)
                            (suminf
                            (\n.
                                 real_mul
                                 (real_inv (real_of_num (a * n + b)))
                                 (real_pow (real_pow z a) n))) [123]
                        proof
                          assume real_lt (real_abs z) (real_of_num 1) [124];
                          !n.
                              n >= 0
                              ==> real_le
                                  (real_abs
                                  ((\n.
                                        real_mul
                                        (real_inv
                                        (real_of_num (a * n + b)))
                                        (real_pow (real_pow z a) n))
                                  n))
                                  ((\n.
                                        real_pow
                                        (real_abs (real_pow z a))
                                        n)
                                  n) [125]
                          proof
                            let n be num;
                            n >= 0
                            ==> real_le
                                (real_abs
                                ((\n.
                                      real_mul
                                      (real_inv
                                      (real_of_num (a * n + b)))
                                      (real_pow (real_pow z a) n))
                                n))
                                ((\n.
                                      real_pow
                                      (real_abs (real_pow z a))
                                      n)
                                n) [126]
                            proof
                              assume n >= 0 [127];
                              real_le
                              (real_inv (real_of_num (a * n + b)))
                              (real_of_num 1) [128]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [REAL_INV_LE_1;
  REAL_OF_NUM_LE;
  ARITH_RULE (parse_term "~(b = 0) ==> 1 <= a + b")]),5,4,3,11,13,63,77,113,117,116,121,124,127;
                              real_le
                              (real_abs
                              (real_inv (real_of_num (a * n + b))))
                              (real_of_num 1) [129]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_INV; REAL_ABS_NUM]),5,4,3,11,13,63,77,113,117,116,121,124,127,128;
                              real_le
                              (real_abs
                              (real_inv (real_of_num (a * n + b))))
                              (real_of_num 1) /\
                              real_le (real_of_num 0)
                              (real_abs (real_pow (real_pow z a) n)) [130]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_POS]),5,4,3,11,13,63,77,113,117,116,121,124,127,129;
                              real_le
                              (real_mul
                               (real_abs
                               (real_inv (real_of_num (a * n + b))))
                              (real_abs (real_pow (real_pow z a) n)))
                              (real_mul (real_of_num 1)
                              (real_abs (real_pow (real_pow z a) n))) [131]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_RMUL),5,4,3,11,13,63,77,113,117,116,121,124,127,130;
                              real_le
                              (real_mul
                               (real_abs
                               (real_inv (real_of_num (a * n + b))))
                              (real_abs (real_pow (real_pow z a) n)))
                              (real_abs (real_pow (real_pow z a) n)) [132]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID]),5,4,3,11,13,63,77,113,117,116,121,124,127,131;
                            qed
                              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_MUL; GSYM REAL_ABS_POW; REAL_ABS_NUM])),5,4,3,11,13,63,77,113,117,116,121,124,127,132;
                          qed
                            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC)),5,4,3,11,13,63,77,113,117,116,121,124,126;
                          ?N.
                              !n.
                                  n >= N
                                  ==> real_le
                                      (real_abs
                                      ((\n.
                                            real_mul
                                            (real_inv
                                            (real_of_num (a * n + b)))
                                            (real_pow (real_pow z a) n))
                                      n))
                                      ((\n.
                                            real_pow
                                            (real_abs (real_pow z a))
                                            n)
                                      n) [133]
                            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "0"))),5,4,3,11,13,63,77,113,117,116,121,124,125;
                          ~(a = 0) /\
                          real_le (real_of_num 0) (real_abs z) /\
                          real_lt (real_abs z) (real_of_num 1) [134]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_ABS_POS]),5,4,3,11,13,63,77,113,117,116,121,124;
                          real_lt (real_pow (real_abs z) a)
                          (real_pow (real_of_num 1) a) [135]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_LT2),5,4,3,11,13,63,77,113,117,116,121,124,134;
                          real_lt (real_pow (real_abs z) a)
                          (real_of_num 1) [136]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBST1_TAC (SYM (SPEC (parse_term "a:num") REAL_POW_ONE))),5,4,3,11,13,63,77,113,117,116,121,124,135;
                          real_lt (real_abs (real_abs (real_pow z a)))
                          (real_of_num 1) [137]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_ABS; REAL_ABS_POW]),5,4,3,11,13,63,77,113,117,116,121,124,136;
                          (\n. real_pow (real_abs (real_pow z a)) n) sums
                          real_inv
                          (real_sub (real_of_num 1)
                          (real_abs (real_pow z a))) [138]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC GP),5,4,3,11,13,63,77,113,117,116,121,124,137;
                          ?s.
                              (\n.
                                   real_pow (real_abs (real_pow z a)) n) sums
                              s [139]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "inv(&1 - abs(z pow a))")),5,4,3,11,13,63,77,113,117,116,121,124,138;
                          summable
                          (\n. real_pow (real_abs (real_pow z a)) n) [140]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [summable]),5,4,3,11,13,63,77,113,117,116,121,124,139;
                          (?N.
                               !n.
                                   n >= N
                                   ==> real_le
                                       (real_abs
                                       ((\n.
                                             real_mul
                                             (real_inv
                                             (real_of_num (a * n + b)))
                                             (real_pow (real_pow z a)
                                             n))
                                       n))
                                       ((\n.
                                             real_pow
                                             (real_abs (real_pow z a))
                                             n)
                                       n)) /\
                          summable
                          (\n. real_pow (real_abs (real_pow z a)) n) [141]
                            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC)),5,4,3,11,13,63,77,113,117,116,121,124,133,140;
                          ?g.
                              (?N.
                                   !n.
                                       n >= N
                                       ==> real_le
                                           (real_abs
                                           ((\n.
                                                 real_mul
                                                 (real_inv
                                                 (real_of_num (
                                                 a * n +
                                                 b)))
                                                 (real_pow
                                                  (real_pow z a)
                                                 n))
                                           n))
                                           (g n)) /\
                              summable g [142]
                            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\n. abs(z pow a) pow n"))),5,4,3,11,13,63,77,113,117,116,121,124,141;
                          summable
                          (\n.
                               real_mul
                               (real_inv (real_of_num (a * n + b)))
                               (real_pow (real_pow z a) n)) [143]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SER_COMPAR),5,4,3,11,13,63,77,113,117,116,121,124,142;
                          summable
                          (\n.
                               real_mul
                               (real_inv (real_of_num (b + a * n)))
                               (real_pow (real_pow z a) n)) [144]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),5,4,3,11,13,63,77,113,117,116,121,124,143;
                          (\n.
                               real_mul
                               (real_inv (real_of_num (b + a * n)))
                               (real_pow (real_pow z a) n)) sums
                          suminf
                          (\n.
                               real_mul
                               (real_inv (real_of_num (b + a * n)))
                               (real_pow (real_pow z a) n)) [145]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUMMABLE_SUM),5,4,3,11,13,63,77,113,117,116,121,124,144;
                          (\n.
                               real_mul
                               (real_inv (real_of_num (b + a * n)))
                               (real_pow z (a * n))) sums
                          suminf
                          (\n.
                               real_mul
                               (real_inv (real_of_num (b + a * n)))
                               (real_pow (real_pow z a) n)) [146]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_POW_POW]),5,4,3,11,13,63,77,113,117,116,121,124,145;
                          (\n.
                               real_mul (real_pow z (a * n))
                               (real_inv (real_of_num (b + a * n)))) sums
                          suminf
                          (\n.
                               real_mul
                               (real_inv (real_of_num (b + a * n)))
                               (real_pow (real_pow z a) n)) [147]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [REAL_MUL_SYM]),5,4,3,11,13,63,77,113,117,116,121,124,146;
                          (\n.
                               real_mul (real_pow z b)
                               (real_mul (real_pow z (a * n))
                               (real_inv (real_of_num (b + a * n))))) sums
                          real_mul (real_pow z b)
                          (suminf
                          (\n.
                               real_mul
                               (real_inv (real_of_num (b + a * n)))
                               (real_pow (real_pow z a) n))) [148]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SER_CMUL),5,4,3,11,13,63,77,113,117,116,121,124,147;
                          (\n.
                               real_div (real_pow z (b + a * n))
                               (real_of_num (b + a * n))) sums
                          real_mul (real_pow z b)
                          (suminf
                          (\n.
                               real_mul
                               (real_inv (real_of_num (b + a * n)))
                               (real_pow (real_pow z a) n))) [149]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POW_ADD; real_div; GSYM REAL_MUL_ASSOC]),5,4,3,11,13,63,77,113,117,116,121,124,148;
                          (\n.
                               real_div (real_pow z (a * n + b))
                               (real_of_num (a * n + b))) sums
                          real_mul (real_pow z b)
                          (suminf
                          (\n.
                               real_mul
                               (real_inv (real_of_num (a * n + b)))
                               (real_pow (real_pow z a) n))) [150]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),5,4,3,11,13,63,77,113,117,116,121,124,149;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (GSYM SUM_UNIQ)),5,4,3,11,13,63,77,113,117,116,121,124,150;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,3,11,13,63,77,113,117,116,121,123;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "!z. abs(z) < &1\n        ==> (suminf (\\n. z pow (a * n + b) / &(a * n + b)) =\n             z pow b * suminf (\\n. inv (&(a * n + b)) * z pow a pow n))")
  (fun th -> ASM_SIMP_TAC [th])),5,4,3,11,13,63,77,113,117,116,121,122;
                    real_sub
                    (suminf
                    (\n.
                         real_div (real_pow (real_add x h) (a * n + b))
                         (real_of_num (a * n + b))))
                    (suminf
                    (\n.
                         real_div (real_pow x (a * n + b))
                         (real_of_num (a * n + b)))) =
                    real_sub
                    (real_mul (real_pow (real_add x h) b)
                    (suminf
                    (\n.
                         real_mul (real_inv (real_of_num (a * n + b)))
                         (real_pow (real_pow (real_add x h) a) n))))
                    (real_mul (real_pow x b)
                    (suminf
                    (\n.
                         real_mul (real_inv (real_of_num (a * n + b)))
                         (real_pow (real_pow x a) n)))) [151]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "abs(x + h) < &1") ASSUME_TAC),5,4,3,11,13,63,77,113,117,116,119,120;
                    real_div
                    (real_sub
                     (suminf
                     (\n.
                          real_div
                          (real_pow (real_add x h) (a * n + b))
                          (real_of_num (a * n + b))))
                    (suminf
                    (\n.
                         real_div (real_pow x (a * n + b))
                         (real_of_num (a * n + b))))) =
                    real_div
                    (real_sub
                     (real_mul (real_pow (real_add x h) b)
                     (suminf
                     (\n.
                          real_mul (real_inv (real_of_num (a * n + b)))
                          (real_pow (real_pow (real_add x h) a) n))))
                    (real_mul (real_pow x b)
                    (suminf
                    (\n.
                         real_mul (real_inv (real_of_num (a * n + b)))
                         (real_pow (real_pow x a) n))))) [152]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,3,11,13,63,77,113,117,116,151;
                    real_div
                    (real_sub
                     (suminf
                     (\n.
                          real_div
                          (real_pow (real_add x h) (a * n + b))
                          (real_of_num (a * n + b))))
                    (suminf
                    (\n.
                         real_div (real_pow x (a * n + b))
                         (real_of_num (a * n + b)))))
                    h =
                    real_div
                    (real_sub
                     (real_mul (real_pow (real_add x h) b)
                     (suminf
                     (\n.
                          real_mul (real_inv (real_of_num (a * n + b)))
                          (real_pow (real_pow (real_add x h) a) n))))
                    (real_mul (real_pow x b)
                    (suminf
                    (\n.
                         real_mul (real_inv (real_of_num (a * n + b)))
                         (real_pow (real_pow x a) n)))))
                    h [153]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_THM_TAC),5,4,3,11,13,63,77,113,117,116,152;
                    real_div
                    (real_sub
                     (suminf
                     (\n.
                          real_div
                          (real_pow (real_add x h) (a * n + b))
                          (real_of_num (a * n + b))))
                    (suminf
                    (\n.
                         real_div (real_pow x (a * n + b))
                         (real_of_num (a * n + b)))))
                    h =
                    real_div
                    (real_sub
                     (real_mul (real_pow (real_add x h) b)
                     (suminf
                     (\n.
                          real_mul (real_inv (real_of_num (a * n + b)))
                          (real_pow (real_pow (real_add x h) a) n))))
                    (real_mul (real_pow x b)
                    (suminf
                    (\n.
                         real_mul (real_inv (real_of_num (a * n + b)))
                         (real_pow (real_pow x a) n)))))
                    h /\
                    real_lt (real_of_num 0) e [154]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,11,13,63,77,113,117,116,153;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "(a = a') /\\ &0 < b ==> abs(a - a') < b"))),5,4,3,11,13,63,77,113,117,116,154;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,11,13,63,77,113,115;
                !x'.
                    real_lt (real_of_num 0) (real_abs x') /\
                    real_lt (real_abs x')
                    (real_sub (real_of_num 1) (real_abs x))
                    ==> real_lt
                        (real_abs
                        (real_sub
                         (real_div
                          (real_sub
                           (suminf
                           (\n.
                                real_div
                                (real_pow (real_add x x') (a * n + b))
                                (real_of_num (a * n + b))))
                          (suminf
                          (\n.
                               real_div (real_pow x (a * n + b))
                               (real_of_num (a * n + b)))))
                         x')
                        (real_div
                         (real_sub
                          (real_mul (real_pow (real_add x x') b)
                          (suminf
                          (\n.
                               real_mul
                               (real_inv (real_of_num (a * n + b)))
                               (real_pow (real_pow (real_add x x') a)
                               n))))
                         (real_mul (real_pow x b)
                         (suminf
                         (\n.
                              real_mul
                              (real_inv (real_of_num (a * n + b)))
                              (real_pow (real_pow x a) n)))))
                        x')))
                        e [155]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "h:real")),5,4,3,11,13,63,77,113,114;
                real_lt (real_of_num 0)
                (real_sub (real_of_num 1) (real_abs x)) /\
                (!x'.
                     real_lt (real_of_num 0)
                     (real_abs (real_sub x' (real_of_num 0))) /\
                     real_lt (real_abs (real_sub x' (real_of_num 0)))
                     (real_sub (real_of_num 1) (real_abs x))
                     ==> real_lt
                         (real_abs
                         (real_sub
                          (real_sub
                           (real_div
                            (real_sub
                             (suminf
                             (\n.
                                  real_div
                                  (real_pow (real_add x x')
                                  (a * n + b))
                                  (real_of_num (a * n + b))))
                            (suminf
                            (\n.
                                 real_div (real_pow x (a * n + b))
                                 (real_of_num (a * n + b)))))
                           x')
                          (real_div
                           (real_sub
                            (real_mul (real_pow (real_add x x') b)
                            (suminf
                            (\n.
                                 real_mul
                                 (real_inv (real_of_num (a * n + b)))
                                 (real_pow (real_pow (real_add x x') a)
                                 n))))
                           (real_mul (real_pow x b)
                           (suminf
                           (\n.
                                real_mul
                                (real_inv (real_of_num (a * n + b)))
                                (real_pow (real_pow x a) n)))))
                          x'))
                         (real_of_num 0)))
                         e) [156]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_SUB_LT; REAL_SUB_RZERO]),5,4,3,11,13,63,77,113,155;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&1 - abs(x)")),5,4,3,11,13,63,77,113,156;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,3,11,13,63,77,112;
            ((\x'.
                  real_sub
                  ((\h.
                        real_div
                        (real_sub
                         (suminf
                         (\n.
                              real_div
                              (real_pow (real_add x h) (a * n + b))
                              (real_of_num (a * n + b))))
                        (suminf
                        (\n.
                             real_div (real_pow x (a * n + b))
                             (real_of_num (a * n + b)))))
                        h)
                  x')
                  ((\h.
                        real_div
                        (real_sub
                         (real_mul (real_pow (real_add x h) b)
                         (suminf
                         (\n.
                              real_mul
                              (real_inv (real_of_num (a * n + b)))
                              (real_pow (real_pow (real_add x h) a) n))))
                        (real_mul (real_pow x b)
                        (suminf
                        (\n.
                             real_mul
                             (real_inv (real_of_num (a * n + b)))
                             (real_pow (real_pow x a) n)))))
                        h)
                  x')) tends_real_real
             (real_of_num 0))
            (real_of_num 0) [157]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LIM])),5,4,3,11,13,63,77,111;
            ((\h.
                  real_div
                  (real_sub
                   (real_mul (real_pow (real_add x h) b)
                   (suminf
                   (\n.
                        real_mul (real_inv (real_of_num (a * n + b)))
                        (real_pow (real_pow (real_add x h) a) n))))
                  (real_mul (real_pow x b)
                  (suminf
                  (\n.
                       real_mul (real_inv (real_of_num (a * n + b)))
                       (real_pow (real_pow x a) n)))))
                  h) tends_real_real
             real_div (real_pow x (b - 1))
             (real_sub (real_of_num 1) (real_pow x a)))
            (real_of_num 0)
            ==> ((\h.
                      real_div
                      (real_sub
                       (suminf
                       (\n.
                            real_div
                            (real_pow (real_add x h) (a * n + b))
                            (real_of_num (a * n + b))))
                      (suminf
                      (\n.
                           real_div (real_pow x (a * n + b))
                           (real_of_num (a * n + b)))))
                      h) tends_real_real
                 real_div (real_pow x (b - 1))
                 (real_sub (real_of_num 1) (real_pow x a)))
                (real_of_num 0) [158]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ONCE_REWRITE_RULE [IMP_CONJ] LIM_TRANSFORM)),5,4,3,11,13,63,77,157;
            ((\x.
                  real_mul (real_pow x b)
                  (suminf
                  (\n.
                       real_mul (real_inv (real_of_num (a * n + b)))
                       (real_pow (real_pow x a) n)))) diffl
             real_div (real_pow x (b - 1))
             (real_sub (real_of_num 1) (real_pow x a)))
            x
            ==> ((\x.
                      suminf
                      (\n.
                           real_div (real_pow x (a * n + b))
                           (real_of_num (a * n + b)))) diffl
                 real_div (real_pow x (b - 1))
                 (real_sub (real_of_num 1) (real_pow x a)))
                x [159]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [diffl]),5,4,3,11,13,63,77,158;
            real_add
            (real_mul (real_of_num a)
            (real_mul (real_pow x b)
            (real_mul (real_pow x (a - 1))
            (suminf
            (\n.
                 real_mul
                 (real_div (real_of_num (n + 1))
                 (real_of_num (a * (n + 1) + b)))
                 (real_pow (real_pow x a) n))))))
            (real_mul (real_of_num b)
            (real_mul (real_pow x (b - 1))
            (suminf
            (\n.
                 real_mul (real_inv (real_of_num (a * n + b)))
                 (real_pow (real_pow x a) n))))) =
            real_div (real_pow x (b - 1))
            (real_sub (real_of_num 1) (real_pow x a))
            ==> ((\x.
                      real_mul (real_pow x b)
                      (suminf
                      (\n.
                           real_mul
                           (real_inv (real_of_num (a * n + b)))
                           (real_pow (real_pow x a) n)))) diffl
                 real_div (real_pow x (b - 1))
                 (real_sub (real_of_num 1) (real_pow x a)))
                x
            ==> ((\x.
                      suminf
                      (\n.
                           real_div (real_pow x (a * n + b))
                           (real_of_num (a * n + b)))) diffl
                 real_div (real_pow x (b - 1))
                 (real_sub (real_of_num 1) (real_pow x a)))
                x [160]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),5,4,3,11,13,63,77,159;
            real_add
            (real_mul
             (real_mul (real_of_num a)
             (real_mul (real_pow x (a - 1)) (real_pow x b)))
            (suminf
            (\n.
                 real_mul
                 (real_div (real_of_num (n + 1))
                 (real_of_num (a * (n + 1) + b)))
                 (real_pow (real_pow x a) n))))
            (real_mul (real_mul (real_of_num b) (real_pow x (b - 1)))
            (suminf
            (\n.
                 real_mul (real_inv (real_of_num (a * n + b)))
                 (real_pow (real_pow x a) n)))) =
            real_div (real_pow x (b - 1))
            (real_sub (real_of_num 1) (real_pow x a))
            ==> ((\x.
                      real_mul
                      (suminf
                      (\n.
                           real_mul
                           (real_inv (real_of_num (a * n + b)))
                           (real_pow (real_pow x a) n)))
                      (real_pow x b)) diffl
                 real_add
                 (real_mul
                  (real_mul
                   (suminf
                   (\n.
                        real_mul
                        (real_div (real_of_num (n + 1))
                        (real_of_num (a * (n + 1) + b)))
                        (real_pow (real_pow x a) n)))
                  (real_mul (real_of_num a) (real_pow x (a - 1))))
                 (real_pow x b))
                 (real_mul
                  (real_mul (real_of_num b) (real_pow x (b - 1)))
                 (suminf
                 (\n.
                      real_mul (real_inv (real_of_num (a * n + b)))
                      (real_pow (real_pow x a) n)))))
                x
            ==> ((\x.
                      suminf
                      (\n.
                           real_div (real_pow x (a * n + b))
                           (real_of_num (a * n + b)))) diffl
                 real_div (real_pow x (b - 1))
                 (real_sub (real_of_num 1) (real_pow x a)))
                x [161]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [REAL_MUL_AC]),5,4,3,11,13,63,77,160;
            real_add
            (real_mul
             (real_mul (real_of_num a)
             (real_mul (real_pow x (a - 1)) (real_pow x b)))
            (suminf
            (\n.
                 real_mul
                 (real_div (real_of_num (n + 1))
                 (real_of_num (a * (n + 1) + b)))
                 (real_pow (real_pow x a) n))))
            (real_mul (real_mul (real_of_num b) (real_pow x (b - 1)))
            (suminf
            (\n.
                 real_mul (real_inv (real_of_num (a * n + b)))
                 (real_pow (real_pow x a) n)))) =
            suminf (\n. real_pow x (a * n + b - 1))
            ==> ((\x.
                      real_mul
                      (suminf
                      (\n.
                           real_mul
                           (real_inv (real_of_num (a * n + b)))
                           (real_pow (real_pow x a) n)))
                      (real_pow x b)) diffl
                 real_add
                 (real_mul
                  (real_mul
                   (suminf
                   (\n.
                        real_mul
                        (real_div (real_of_num (n + 1))
                        (real_of_num (a * (n + 1) + b)))
                        (real_pow (real_pow x a) n)))
                  (real_mul (real_of_num a) (real_pow x (a - 1))))
                 (real_pow x b))
                 (real_mul
                  (real_mul (real_of_num b) (real_pow x (b - 1)))
                 (suminf
                 (\n.
                      real_mul (real_inv (real_of_num (a * n + b)))
                      (real_pow (real_pow x a) n)))))
                x
            ==> ((\x.
                      suminf
                      (\n.
                           real_div (real_pow x (a * n + b))
                           (real_of_num (a * n + b)))) diffl
                 real_div (real_pow x (b - 1))
                 (real_sub (real_of_num 1) (real_pow x a)))
                x [162] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "x pow (b - 1) / (&1 - x pow a) = suminf (\\n. x pow (a * n + b - 1))")
  ((o) SUBST1_TAC SYM)),5,4,3,11,13,63,77,110,161;
            (\n. real_pow x (a * n + b - 1)) sums
            real_add
            (real_mul
             (real_mul (real_of_num a)
             (real_mul (real_pow x (a - 1)) (real_pow x b)))
            (suminf
            (\n.
                 real_mul
                 (real_div (real_of_num (n + 1))
                 (real_of_num (a * (n + 1) + b)))
                 (real_pow (real_pow x a) n))))
            (real_mul (real_mul (real_of_num b) (real_pow x (b - 1)))
            (suminf
            (\n.
                 real_mul (real_inv (real_of_num (a * n + b)))
                 (real_pow (real_pow x a) n))))
            ==> ((\x.
                      real_mul
                      (suminf
                      (\n.
                           real_mul
                           (real_inv (real_of_num (a * n + b)))
                           (real_pow (real_pow x a) n)))
                      (real_pow x b)) diffl
                 real_add
                 (real_mul
                  (real_mul
                   (suminf
                   (\n.
                        real_mul
                        (real_div (real_of_num (n + 1))
                        (real_of_num (a * (n + 1) + b)))
                        (real_pow (real_pow x a) n)))
                  (real_mul (real_of_num a) (real_pow x (a - 1))))
                 (real_pow x b))
                 (real_mul
                  (real_mul (real_of_num b) (real_pow x (b - 1)))
                 (suminf
                 (\n.
                      real_mul (real_inv (real_of_num (a * n + b)))
                      (real_pow (real_pow x a) n)))))
                x
            ==> ((\x.
                      suminf
                      (\n.
                           real_div (real_pow x (a * n + b))
                           (real_of_num (a * n + b)))) diffl
                 real_div (real_pow x (b - 1))
                 (real_sub (real_of_num 1) (real_pow x a)))
                x [163]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP SUM_UNIQ))),5,4,3,11,13,63,77,162;
            (\n.
                 real_add
                 (real_mul
                  (real_mul (real_of_num a)
                  (real_mul (real_pow x (a - 1)) (real_pow x b)))
                 (real_mul
                  (real_div (real_of_num n) (real_of_num (a * n + b)))
                 (real_pow (real_pow x a) (n - 1))))
                 (real_mul
                  (real_mul (real_of_num b) (real_pow x (b - 1)))
                 (real_mul (real_inv (real_of_num (a * n + b)))
                 (real_pow (real_pow x a) n)))) sums
            real_add
            (real_mul
             (real_mul (real_of_num a)
             (real_mul (real_pow x (a - 1)) (real_pow x b)))
            (suminf
            (\n.
                 real_mul
                 (real_div (real_of_num (n + 1))
                 (real_of_num (a * (n + 1) + b)))
                 (real_pow (real_pow x a) n))))
            (real_mul (real_mul (real_of_num b) (real_pow x (b - 1)))
            (suminf
            (\n.
                 real_mul (real_inv (real_of_num (a * n + b)))
                 (real_pow (real_pow x a) n))))
            ==> ((\x.
                      real_mul
                      (suminf
                      (\n.
                           real_mul
                           (real_inv (real_of_num (a * n + b)))
                           (real_pow (real_pow x a) n)))
                      (real_pow x b)) diffl
                 real_add
                 (real_mul
                  (real_mul
                   (suminf
                   (\n.
                        real_mul
                        (real_div (real_of_num (n + 1))
                        (real_of_num (a * (n + 1) + b)))
                        (real_pow (real_pow x a) n)))
                  (real_mul (real_of_num a) (real_pow x (a - 1))))
                 (real_pow x b))
                 (real_mul
                  (real_mul (real_of_num b) (real_pow x (b - 1)))
                 (suminf
                 (\n.
                      real_mul (real_inv (real_of_num (a * n + b)))
                      (real_pow (real_pow x a) n)))))
                x
            ==> ((\x.
                      suminf
                      (\n.
                           real_div (real_pow x (a * n + b))
                           (real_of_num (a * n + b)))) diffl
                 real_div (real_pow x (b - 1))
                 (real_sub (real_of_num 1) (real_pow x a)))
                x [164] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!n. (&a * x pow (a - 1) * x pow b) *\n        &n / &(a * n + b) * x pow a pow (n - 1) +\n        (&b * x pow (b - 1)) * inv(&(a * n + b)) * x pow a pow n =\n        x pow (a * n + b - 1)")
  (fun th -> REWRITE_TAC [th])),5,4,3,11,13,63,77,78,163;
            (\n.
                 real_add
                 ((\n.
                       real_mul
                       (real_mul (real_of_num a)
                       (real_mul (real_pow x (a - 1)) (real_pow x b)))
                       ((\n.
                             real_mul
                             (real_div (real_of_num n)
                             (real_of_num (a * n + b)))
                             (real_pow (real_pow x a) (n - 1)))
                       n))
                 n)
                 ((\n.
                       real_mul
                       (real_mul (real_of_num b) (real_pow x (b - 1)))
                       ((\n.
                             real_mul
                             (real_inv (real_of_num (a * n + b)))
                             (real_pow (real_pow x a) n))
                       n))
                 n)) sums
            real_add
            (real_mul
             (real_mul (real_of_num a)
             (real_mul (real_pow x (a - 1)) (real_pow x b)))
            (suminf
            (\n.
                 real_mul
                 (real_div (real_of_num (n + 1))
                 (real_of_num (a * (n + 1) + b)))
                 (real_pow (real_pow x a) n))))
            (real_mul (real_mul (real_of_num b) (real_pow x (b - 1)))
            (suminf
            (\n.
                 real_mul (real_inv (real_of_num (a * n + b)))
                 (real_pow (real_pow x a) n))))
            ==> ((\x.
                      real_mul
                      (suminf
                      (\n.
                           real_mul
                           (real_inv (real_of_num (a * n + b)))
                           (real_pow (real_pow x a) n)))
                      (real_pow x b)) diffl
                 real_add
                 (real_mul
                  (real_mul
                   (suminf
                   (\n.
                        real_mul
                        (real_div (real_of_num (n + 1))
                        (real_of_num (a * (n + 1) + b)))
                        (real_pow (real_pow x a) n)))
                  (real_mul (real_of_num a) (real_pow x (a - 1))))
                 (real_pow x b))
                 (real_mul
                  (real_mul (real_of_num b) (real_pow x (b - 1)))
                 (suminf
                 (\n.
                      real_mul (real_inv (real_of_num (a * n + b)))
                      (real_pow (real_pow x a) n)))))
                x
            ==> ((\x.
                      suminf
                      (\n.
                           real_div (real_pow x (a * n + b))
                           (real_of_num (a * n + b)))) diffl
                 real_div (real_pow x (b - 1))
                 (real_sub (real_of_num 1) (real_pow x a)))
                x [165]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),5,4,3,11,13,63,77,164;
            (\n.
                 real_mul
                 (real_mul (real_of_num a)
                 (real_mul (real_pow x (a - 1)) (real_pow x b)))
                 ((\n.
                       real_mul
                       (real_div (real_of_num n)
                       (real_of_num (a * n + b)))
                       (real_pow (real_pow x a) (n - 1)))
                 n)) sums
            real_mul
            (real_mul (real_of_num a)
            (real_mul (real_pow x (a - 1)) (real_pow x b)))
            (suminf
            (\n.
                 real_mul
                 (real_div (real_of_num (n + 1))
                 (real_of_num (a * (n + 1) + b)))
                 (real_pow (real_pow x a) n))) /\
            (\n.
                 real_mul
                 (real_mul (real_of_num b) (real_pow x (b - 1)))
                 ((\n.
                       real_mul (real_inv (real_of_num (a * n + b)))
                       (real_pow (real_pow x a) n))
                 n)) sums
            real_mul (real_mul (real_of_num b) (real_pow x (b - 1)))
            (suminf
            (\n.
                 real_mul (real_inv (real_of_num (a * n + b)))
                 (real_pow (real_pow x a) n)))
            ==> ((\x.
                      real_mul
                      (suminf
                      (\n.
                           real_mul
                           (real_inv (real_of_num (a * n + b)))
                           (real_pow (real_pow x a) n)))
                      (real_pow x b)) diffl
                 real_add
                 (real_mul
                  (real_mul
                   (suminf
                   (\n.
                        real_mul
                        (real_div (real_of_num (n + 1))
                        (real_of_num (a * (n + 1) + b)))
                        (real_pow (real_pow x a) n)))
                  (real_mul (real_of_num a) (real_pow x (a - 1))))
                 (real_pow x b))
                 (real_mul
                  (real_mul (real_of_num b) (real_pow x (b - 1)))
                 (suminf
                 (\n.
                      real_mul (real_inv (real_of_num (a * n + b)))
                      (real_pow (real_pow x a) n)))))
                x
            ==> ((\x.
                      suminf
                      (\n.
                           real_div (real_pow x (a * n + b))
                           (real_of_num (a * n + b)))) diffl
                 real_div (real_pow x (b - 1))
                 (real_sub (real_of_num 1) (real_pow x a)))
                x [166]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP SER_ADD)))),5,4,3,11,13,63,77,165;
            (\n.
                 real_mul
                 (real_mul (real_of_num b) (real_pow x (b - 1)))
                 ((\n.
                       real_mul (real_inv (real_of_num (a * n + b)))
                       (real_pow (real_pow x a) n))
                 n)) sums
            real_mul (real_mul (real_of_num b) (real_pow x (b - 1)))
            (suminf
            (\n.
                 real_mul (real_inv (real_of_num (a * n + b)))
                 (real_pow (real_pow x a) n)))
            ==> (\n.
                     real_mul
                     (real_mul (real_of_num a)
                     (real_mul (real_pow x (a - 1)) (real_pow x b)))
                     ((\n.
                           real_mul
                           (real_div (real_of_num n)
                           (real_of_num (a * n + b)))
                           (real_pow (real_pow x a) (n - 1)))
                     n)) sums
                real_mul
                (real_mul (real_of_num a)
                (real_mul (real_pow x (a - 1)) (real_pow x b)))
                (suminf
                (\n.
                     real_mul
                     (real_div (real_of_num (n + 1))
                     (real_of_num (a * (n + 1) + b)))
                     (real_pow (real_pow x a) n)))
            ==> ((\x.
                      real_mul
                      (suminf
                      (\n.
                           real_mul
                           (real_inv (real_of_num (a * n + b)))
                           (real_pow (real_pow x a) n)))
                      (real_pow x b)) diffl
                 real_add
                 (real_mul
                  (real_mul
                   (suminf
                   (\n.
                        real_mul
                        (real_div (real_of_num (n + 1))
                        (real_of_num (a * (n + 1) + b)))
                        (real_pow (real_pow x a) n)))
                  (real_mul (real_of_num a) (real_pow x (a - 1))))
                 (real_pow x b))
                 (real_mul
                  (real_mul (real_of_num b) (real_pow x (b - 1)))
                 (suminf
                 (\n.
                      real_mul (real_inv (real_of_num (a * n + b)))
                      (real_pow (real_pow x a) n)))))
                x
            ==> ((\x.
                      suminf
                      (\n.
                           real_div (real_pow x (a * n + b))
                           (real_of_num (a * n + b)))) diffl
                 real_div (real_pow x (b - 1))
                 (real_sub (real_of_num 1) (real_pow x a)))
                x [167]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "a ==> b ==> c <=> b /\\ a ==> c")])),5,4,3,11,13,63,77,166;
            (!c.
                 (\n.
                      real_mul c
                      ((\n.
                            real_mul
                            (real_inv (real_of_num (a * n + b)))
                            (real_pow (real_pow x a) n))
                      n)) sums
                 real_mul c
                 (suminf
                 (\n.
                      real_mul (real_inv (real_of_num (a * n + b)))
                      (real_pow (real_pow x a) n))))
            ==> (\n.
                     real_mul
                     (real_mul (real_of_num a)
                     (real_mul (real_pow x (a - 1)) (real_pow x b)))
                     ((\n.
                           real_mul
                           (real_div (real_of_num n)
                           (real_of_num (a * n + b)))
                           (real_pow (real_pow x a) (n - 1)))
                     n)) sums
                real_mul
                (real_mul (real_of_num a)
                (real_mul (real_pow x (a - 1)) (real_pow x b)))
                (suminf
                (\n.
                     real_mul
                     (real_div (real_of_num (n + 1))
                     (real_of_num (a * (n + 1) + b)))
                     (real_pow (real_pow x a) n)))
            ==> ((\x.
                      real_mul
                      (suminf
                      (\n.
                           real_mul
                           (real_inv (real_of_num (a * n + b)))
                           (real_pow (real_pow x a) n)))
                      (real_pow x b)) diffl
                 real_add
                 (real_mul
                  (real_mul
                   (suminf
                   (\n.
                        real_mul
                        (real_div (real_of_num (n + 1))
                        (real_of_num (a * (n + 1) + b)))
                        (real_pow (real_pow x a) n)))
                  (real_mul (real_of_num a) (real_pow x (a - 1))))
                 (real_pow x b))
                 (real_mul
                  (real_mul (real_of_num b) (real_pow x (b - 1)))
                 (suminf
                 (\n.
                      real_mul (real_inv (real_of_num (a * n + b)))
                      (real_pow (real_pow x a) n)))))
                x
            ==> ((\x.
                      suminf
                      (\n.
                           real_div (real_pow x (a * n + b))
                           (real_of_num (a * n + b)))) diffl
                 real_div (real_pow x (b - 1))
                 (real_sub (real_of_num 1) (real_pow x a)))
                x [168]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "&b * x pow (b - 1)"))))),5,4,3,11,13,63,77,167;
            (\n.
                 real_mul (real_inv (real_of_num (a * n + b)))
                 (real_pow (real_pow x a) n)) sums
            suminf
            (\n.
                 real_mul (real_inv (real_of_num (a * n + b)))
                 (real_pow (real_pow x a) n))
            ==> (\n.
                     real_mul
                     (real_mul (real_of_num a)
                     (real_mul (real_pow x (a - 1)) (real_pow x b)))
                     ((\n.
                           real_mul
                           (real_div (real_of_num n)
                           (real_of_num (a * n + b)))
                           (real_pow (real_pow x a) (n - 1)))
                     n)) sums
                real_mul
                (real_mul (real_of_num a)
                (real_mul (real_pow x (a - 1)) (real_pow x b)))
                (suminf
                (\n.
                     real_mul
                     (real_div (real_of_num (n + 1))
                     (real_of_num (a * (n + 1) + b)))
                     (real_pow (real_pow x a) n)))
            ==> ((\x.
                      real_mul
                      (suminf
                      (\n.
                           real_mul
                           (real_inv (real_of_num (a * n + b)))
                           (real_pow (real_pow x a) n)))
                      (real_pow x b)) diffl
                 real_add
                 (real_mul
                  (real_mul
                   (suminf
                   (\n.
                        real_mul
                        (real_div (real_of_num (n + 1))
                        (real_of_num (a * (n + 1) + b)))
                        (real_pow (real_pow x a) n)))
                  (real_mul (real_of_num a) (real_pow x (a - 1))))
                 (real_pow x b))
                 (real_mul
                  (real_mul (real_of_num b) (real_pow x (b - 1)))
                 (suminf
                 (\n.
                      real_mul (real_inv (real_of_num (a * n + b)))
                      (real_pow (real_pow x a) n)))))
                x
            ==> ((\x.
                      suminf
                      (\n.
                           real_div (real_pow x (a * n + b))
                           (real_of_num (a * n + b)))) diffl
                 real_div (real_pow x (b - 1))
                 (real_sub (real_of_num 1) (real_pow x a)))
                x [169]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP SER_CMUL)))),5,4,3,11,13,63,77,168;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP SUMMABLE_SUM)))),5,4,3,11,13,63,77,169;
          summable
          (\n.
               real_mul (real_inv (real_of_num (a * n + b)))
               (real_pow (real_pow x a) n))
          ==> (\n.
                   real_mul
                   (real_mul (real_of_num a)
                   (real_mul (real_pow x (a - 1)) (real_pow x b)))
                   ((\n.
                         real_mul
                         (real_div (real_of_num n)
                         (real_of_num (a * n + b)))
                         (real_pow (real_pow x a) (n - 1)))
                   n)) sums
              real_mul
              (real_mul (real_of_num a)
              (real_mul (real_pow x (a - 1)) (real_pow x b)))
              (suminf
              (\n.
                   real_mul
                   (real_div (real_of_num (n + 1))
                   (real_of_num (a * (n + 1) + b)))
                   (real_pow (real_pow x a) n)))
          ==> ((\x.
                    real_mul
                    (suminf
                    (\n.
                         real_mul (real_inv (real_of_num (a * n + b)))
                         (real_pow (real_pow x a) n)))
                    (real_pow x b)) diffl
               real_add
               (real_mul
                (real_mul
                 (suminf
                 (\n.
                      real_mul
                      (real_div (real_of_num (n + 1))
                      (real_of_num (a * (n + 1) + b)))
                      (real_pow (real_pow x a) n)))
                (real_mul (real_of_num a) (real_pow x (a - 1))))
               (real_pow x b))
               (real_mul
                (real_mul (real_of_num b) (real_pow x (b - 1)))
               (suminf
               (\n.
                    real_mul (real_inv (real_of_num (a * n + b)))
                    (real_pow (real_pow x a) n)))))
              x
          ==> ((\x.
                    suminf
                    (\n.
                         real_div (real_pow x (a * n + b))
                         (real_of_num (a * n + b)))) diffl
               real_div (real_pow x (b - 1))
               (real_sub (real_of_num 1) (real_pow x a)))
              x [170]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (ASSUME_TAC th) (MP_TAC th)))),5,4,3,11,13,63,76;
          (\n.
               real_mul
               (real_mul (real_of_num a)
               (real_mul (real_pow x (a - 1)) (real_pow x b)))
               ((\n.
                     real_mul
                     (real_div (real_of_num n)
                     (real_of_num (a * n + b)))
                     (real_pow (real_pow x a) (n - 1)))
               n)) sums
          real_mul
          (real_mul (real_of_num a)
          (real_mul (real_pow x (a - 1)) (real_pow x b)))
          (suminf
          (\n.
               real_mul
               (real_div (real_of_num (n + 1))
               (real_of_num (a * (n + 1) + b)))
               (real_pow (real_pow x a) n)))
          ==> ((\x.
                    real_mul
                    (suminf
                    (\n.
                         real_mul (real_inv (real_of_num (a * n + b)))
                         (real_pow (real_pow x a) n)))
                    (real_pow x b)) diffl
               real_add
               (real_mul
                (real_mul
                 (suminf
                 (\n.
                      real_mul
                      (real_div (real_of_num (n + 1))
                      (real_of_num (a * (n + 1) + b)))
                      (real_pow (real_pow x a) n)))
                (real_mul (real_of_num a) (real_pow x (a - 1))))
               (real_pow x b))
               (real_mul
                (real_mul (real_of_num b) (real_pow x (b - 1)))
               (suminf
               (\n.
                    real_mul (real_inv (real_of_num (a * n + b)))
                    (real_pow (real_pow x a) n)))))
              x
          ==> ((\x.
                    suminf
                    (\n.
                         real_div (real_pow x (a * n + b))
                         (real_of_num (a * n + b)))) diffl
               real_div (real_pow x (b - 1))
               (real_sub (real_of_num 1) (real_pow x a)))
              x [171] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "summable (\\n. inv(&(a * n + b)) * x pow a pow n)")
  MP_TAC)),5,4,3,11,13,63,75,170;
          (!c.
               (\n.
                    real_mul c
                    ((\n.
                          real_mul
                          (real_div (real_of_num n)
                          (real_of_num (a * n + b)))
                          (real_pow (real_pow x a) (n - 1)))
                    n)) sums
               real_mul c
               (suminf
               (\n.
                    real_mul
                    (real_div (real_of_num (n + 1))
                    (real_of_num (a * (n + 1) + b)))
                    (real_pow (real_pow x a) n))))
          ==> ((\x.
                    real_mul
                    (suminf
                    (\n.
                         real_mul (real_inv (real_of_num (a * n + b)))
                         (real_pow (real_pow x a) n)))
                    (real_pow x b)) diffl
               real_add
               (real_mul
                (real_mul
                 (suminf
                 (\n.
                      real_mul
                      (real_div (real_of_num (n + 1))
                      (real_of_num (a * (n + 1) + b)))
                      (real_pow (real_pow x a) n)))
                (real_mul (real_of_num a) (real_pow x (a - 1))))
               (real_pow x b))
               (real_mul
                (real_mul (real_of_num b) (real_pow x (b - 1)))
               (suminf
               (\n.
                    real_mul (real_inv (real_of_num (a * n + b)))
                    (real_pow (real_pow x a) n)))))
              x
          ==> ((\x.
                    suminf
                    (\n.
                         real_div (real_pow x (a * n + b))
                         (real_of_num (a * n + b)))) diffl
               real_div (real_pow x (b - 1))
               (real_sub (real_of_num 1) (real_pow x a)))
              x [172]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "&a * x pow (a - 1) * x pow b"))))),5,4,3,11,13,63,171;
          (\n.
               real_mul
               (real_div (real_of_num n) (real_of_num (a * n + b)))
               (real_pow (real_pow x a) (n - 1))) sums
          suminf
          (\n.
               real_mul
               (real_div (real_of_num (n + 1))
               (real_of_num (a * (n + 1) + b)))
               (real_pow (real_pow x a) n))
          ==> ((\x.
                    real_mul
                    (suminf
                    (\n.
                         real_mul (real_inv (real_of_num (a * n + b)))
                         (real_pow (real_pow x a) n)))
                    (real_pow x b)) diffl
               real_add
               (real_mul
                (real_mul
                 (suminf
                 (\n.
                      real_mul
                      (real_div (real_of_num (n + 1))
                      (real_of_num (a * (n + 1) + b)))
                      (real_pow (real_pow x a) n)))
                (real_mul (real_of_num a) (real_pow x (a - 1))))
               (real_pow x b))
               (real_mul
                (real_mul (real_of_num b) (real_pow x (b - 1)))
               (suminf
               (\n.
                    real_mul (real_inv (real_of_num (a * n + b)))
                    (real_pow (real_pow x a) n)))))
              x
          ==> ((\x.
                    suminf
                    (\n.
                         real_div (real_pow x (a * n + b))
                         (real_of_num (a * n + b)))) diffl
               real_div (real_pow x (b - 1))
               (real_sub (real_of_num 1) (real_pow x a)))
              x [173]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP SER_CMUL))),5,4,3,11,13,63,172;
          (\n.
               real_mul
               (real_div (real_of_num n) (real_of_num (a * n + b)))
               (real_pow (real_pow x a) (n - 1))) sums
          suminf
          (\n.
               real_mul
               (real_div (real_of_num (n + 1))
               (real_of_num (a * (n + 1) + b)))
               (real_pow (real_pow x a) n))
          ==> ((\x.
                    real_mul
                    (suminf
                    (\n.
                         real_mul (real_inv (real_of_num (a * n + b)))
                         (real_pow (real_pow x a) n)))
                    (real_pow x b)) diffl
               real_add
               (real_mul
                (real_mul
                 (suminf
                 (\n.
                      real_mul
                      (real_div (real_of_num (SUC n))
                      (real_of_num (a * SUC n + b)))
                      (real_pow (real_pow x a) n)))
                (real_mul (real_of_num a) (real_pow x (a - 1))))
               (real_pow x b))
               (real_mul
                (real_mul (real_of_num b) (real_pow x (b - 1)))
               (suminf
               (\n.
                    real_mul (real_inv (real_of_num (a * n + b)))
                    (real_pow (real_pow x a) n)))))
              x
          ==> ((\x.
                    suminf
                    (\n.
                         real_div (real_pow x (a * n + b))
                         (real_of_num (a * n + b)))) diffl
               real_div (real_pow x (b - 1))
               (real_sub (real_of_num 1) (real_pow x a)))
              x [174]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD1]),5,4,3,11,13,63,173;
          (\n.
               real_mul
               (real_div (real_of_num n) (real_of_num (a * n + b)))
               (real_pow (real_pow x a) (n - 1))) sums
          suminf
          (\n.
               real_mul
               (real_div (real_of_num (n + 1))
               (real_of_num (a * (n + 1) + b)))
               (real_pow (real_pow x a) ((n + 1) - 1)))
          ==> ((\x.
                    real_mul
                    (suminf
                    (\n.
                         real_mul (real_inv (real_of_num (a * n + b)))
                         (real_pow (real_pow x a) n)))
                    (real_pow x b)) diffl
               real_add
               (real_mul
                (real_mul
                 (suminf
                 (\n.
                      real_mul
                      (real_div (real_of_num (SUC n))
                      (real_of_num (a * SUC n + b)))
                      (real_pow (real_pow x a) n)))
                (real_mul (real_of_num a) (real_pow x (a - 1))))
               (real_pow x b))
               (real_mul
                (real_mul (real_of_num b) (real_pow x (b - 1)))
               (suminf
               (\n.
                    real_mul (real_inv (real_of_num (a * n + b)))
                    (real_pow (real_pow x a) n)))))
              x
          ==> ((\x.
                    suminf
                    (\n.
                         real_div (real_pow x (a * n + b))
                         (real_of_num (a * n + b)))) diffl
               real_div (real_pow x (b - 1))
               (real_sub (real_of_num 1) (real_pow x a)))
              x [175]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_SUB]),5,4,3,11,13,63,174;
          (\(_148037:num).
               (real_mul:real->real->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real) (_148037:num))
               ((real_of_num:num->real) ((a:num) * (_148037:num) +
                                         (b:num))))
               ((real_pow:real->num->real)
                ((real_pow:real->num->real) (x:real) (a:num))
               ((_148037:num) - 1))) sums
          (suminf:(num->real)->real)
          (\(n:num).
               (real_mul:real->real->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real) ((n:num) + 1))
               ((real_of_num:num->real) ((a:num) * ((n:num) + 1) +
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
                         ((real_of_num:num->real) ((a:num) * (n:num) +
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
                       ((real_of_num:num->real) ((SUC:num->num) (n:num)))
                      ((real_of_num:num->real) ((a:num) *
                                                (SUC:num->num) (n:num) +
                                                (b:num))))
                      ((real_pow:real->num->real)
                       ((real_pow:real->num->real) (x:real) (a:num))
                      (n:num))))
                ((real_mul:real->real->real)
                 ((real_of_num:num->real) (a:num))
                ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
               ((real_pow:real->num->real) (x:real) (b:num)))
               ((real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((real_of_num:num->real) (b:num))
                ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
               ((suminf:(num->real)->real)
               (\(n:num).
                    (real_mul:real->real->real)
                    ((real_inv:real->real)
                    ((real_of_num:num->real) ((a:num) * (n:num) +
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
                         ((real_of_num:num->real) ((a:num) * (n:num) +
                                                   (b:num))))) diffl
               (real_div:real->real->real)
               ((real_pow:real->num->real) (x:real) ((b:num) - 1))
               ((real_sub:real->real->real) ((real_of_num:num->real) 1)
               ((real_pow:real->num->real) (x:real) (a:num))))
              (x:real) [176]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (CONV_TAC (LAND_CONV (ONCE_DEPTH_CONV (ALPHA_CONV (parse_term "n:num"))))),5,4,3,11,13,63,175;
          (\(_148037:num).
               (real_mul:real->real->real)
               ((real_mul:real->real->real)
                ((real_of_num:num->real) (_148037:num))
               ((real_inv:real->real)
               ((real_of_num:num->real) ((a:num) * (_148037:num) +
                                         (b:num)))))
               ((real_pow:real->num->real)
                ((real_pow:real->num->real) (x:real) (a:num))
               ((_148037:num) - 1))) sums
          (suminf:(num->real)->real)
          (\(n:num).
               (real_mul:real->real->real)
               ((real_mul:real->real->real)
                ((real_of_num:num->real) ((n:num) + 1))
               ((real_inv:real->real)
               ((real_of_num:num->real) ((a:num) * ((n:num) + 1) +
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
                         ((real_of_num:num->real) ((a:num) * (n:num) +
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
                       ((real_of_num:num->real) ((SUC:num->num) (n:num)))
                      ((real_inv:real->real)
                      ((real_of_num:num->real) ((a:num) *
                                                (SUC:num->num) (n:num) +
                                                (b:num)))))
                      ((real_pow:real->num->real)
                       ((real_pow:real->num->real) (x:real) (a:num))
                      (n:num))))
                ((real_mul:real->real->real)
                 ((real_of_num:num->real) (a:num))
                ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
               ((real_pow:real->num->real) (x:real) (b:num)))
               ((real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((real_of_num:num->real) (b:num))
                ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
               ((suminf:(num->real)->real)
               (\(n:num).
                    (real_mul:real->real->real)
                    ((real_inv:real->real)
                    ((real_of_num:num->real) ((a:num) * (n:num) +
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
                         ((real_of_num:num->real) ((a:num) * (n:num) +
                                                   (b:num)))))) diffl
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) ((b:num) - 1))
               ((real_inv:real->real)
               ((real_sub:real->real->real) ((real_of_num:num->real) 1)
               ((real_pow:real->num->real) (x:real) (a:num)))))
              (x:real) [177]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM real_div]),5,4,3,11,13,63,176;
          (\(_148037:num).
               (real_mul:real->real->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real) (_148037:num))
               ((real_of_num:num->real) ((a:num) * (_148037:num) +
                                         (b:num))))
               ((real_pow:real->num->real)
                ((real_pow:real->num->real) (x:real) (a:num))
               ((_148037:num) - 1))) sums
          (real_add:real->real->real)
          ((real_mul:real->real->real)
           ((real_div:real->real->real) ((real_of_num:num->real) 0)
           ((real_of_num:num->real) ((a:num) * 0 + (b:num))))
          ((real_pow:real->num->real)
           ((real_pow:real->num->real) (x:real) (a:num))
          (0 - 1)))
          ((suminf:(num->real)->real)
          (\(n:num).
               (real_mul:real->real->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real) ((n:num) + 1))
               ((real_of_num:num->real) ((a:num) * ((n:num) + 1) +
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
                         ((real_of_num:num->real) ((a:num) * (n:num) +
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
                       ((real_of_num:num->real) ((SUC:num->num) (n:num)))
                      ((real_inv:real->real)
                      ((real_of_num:num->real) ((a:num) *
                                                (SUC:num->num) (n:num) +
                                                (b:num)))))
                      ((real_pow:real->num->real)
                       ((real_pow:real->num->real) (x:real) (a:num))
                      (n:num))))
                ((real_mul:real->real->real)
                 ((real_of_num:num->real) (a:num))
                ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
               ((real_pow:real->num->real) (x:real) (b:num)))
               ((real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((real_of_num:num->real) (b:num))
                ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
               ((suminf:(num->real)->real)
               (\(n:num).
                    (real_mul:real->real->real)
                    ((real_inv:real->real)
                    ((real_of_num:num->real) ((a:num) * (n:num) +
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
                         ((real_of_num:num->real) ((a:num) * (n:num) +
                                                   (b:num))))) diffl
               (real_div:real->real->real)
               ((real_pow:real->num->real) (x:real) ((b:num) - 1))
               ((real_sub:real->real->real) ((real_of_num:num->real) 1)
               ((real_pow:real->num->real) (x:real) (a:num))))
              (x:real) [178]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_LID]),5,4,3,11,13,63,177;
          (\(_148037:num).
               (real_mul:real->real->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real) (_148037:num))
               ((real_of_num:num->real) ((a:num) * (_148037:num) +
                                         (b:num))))
               ((real_pow:real->num->real)
                ((real_pow:real->num->real) (x:real) (a:num))
               ((_148037:num) - 1))) sums
          (real_add:real->real->real)
          ((psum:num#num->(num->real)->real) (0,1)
          (\(_148037:num).
               (real_mul:real->real->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real) (_148037:num))
               ((real_of_num:num->real) ((a:num) * (_148037:num) +
                                         (b:num))))
               ((real_pow:real->num->real)
                ((real_pow:real->num->real) (x:real) (a:num))
               ((_148037:num) - 1))))
          ((suminf:(num->real)->real)
          (\(n:num).
               (real_mul:real->real->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real) ((n:num) + 1))
               ((real_of_num:num->real) ((a:num) * ((n:num) + 1) +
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
                         ((real_of_num:num->real) ((a:num) * (n:num) +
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
                       ((real_of_num:num->real) ((SUC:num->num) (n:num)))
                      ((real_inv:real->real)
                      ((real_of_num:num->real) ((a:num) *
                                                (SUC:num->num) (n:num) +
                                                (b:num)))))
                      ((real_pow:real->num->real)
                       ((real_pow:real->num->real) (x:real) (a:num))
                      (n:num))))
                ((real_mul:real->real->real)
                 ((real_of_num:num->real) (a:num))
                ((real_pow:real->num->real) (x:real) ((a:num) - 1))))
               ((real_pow:real->num->real) (x:real) (b:num)))
               ((real_mul:real->real->real)
                ((real_mul:real->real->real)
                 ((real_of_num:num->real) (b:num))
                ((real_pow:real->num->real) (x:real) ((b:num) - 1)))
               ((suminf:(num->real)->real)
               (\(n:num).
                    (real_mul:real->real->real)
                    ((real_inv:real->real)
                    ((real_of_num:num->real) ((a:num) * (n:num) +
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
                         ((real_of_num:num->real) ((a:num) * (n:num) +
                                                   (b:num))))) diffl
               (real_div:real->real->real)
               ((real_pow:real->num->real) (x:real) ((b:num) - 1))
               ((real_sub:real->real->real) ((real_of_num:num->real) 1)
               ((real_pow:real->num->real) (x:real) (a:num))))
              (x:real) [179]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUM_1]),5,4,3,11,13,63,178;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o)
     ((o) MP_TAC
        (MATCH_MP
           (SPECL [parse_term "f:num->real"; parse_term "1"] SER_OFFSET_REV)))
     (REWRITE_RULE [ADD1]))),5,4,3,11,13,63,179;
        ((\x.
              real_mul
              (suminf
              (\n.
                   real_mul (real_inv (real_of_num (a * n + b)))
                   (real_pow (real_pow x a) n)))
              (real_pow x b)) diffl
         real_add
         (real_mul
          (real_mul
           (suminf
           (\n.
                real_mul
                (real_mul (real_of_num (SUC n))
                (real_inv (real_of_num (a * SUC n + b))))
                (real_pow (real_pow x a) n)))
          (real_mul (real_of_num a) (real_pow x (a - 1))))
         (real_pow x b))
         (real_mul (real_mul (real_of_num b) (real_pow x (b - 1)))
         (suminf
         (\n.
              real_mul (real_inv (real_of_num (a * n + b)))
              (real_pow (real_pow x a) n)))))
        x
        ==> ((\x.
                  suminf
                  (\n.
                       real_div (real_pow x (a * n + b))
                       (real_of_num (a * n + b)))) diffl
             real_div (real_pow x (b - 1))
             (real_sub (real_of_num 1) (real_pow x a)))
            x [180] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "summable (\\n. &(SUC n) / &(a * SUC n + b) * (x pow a) pow (SUC n - 1))")
  ASSUME_TAC),5,4,3,11,13,61,62;
        ((\x.
              real_mul
              ((\x.
                    suminf
                    (\n.
                         real_mul (real_inv (real_of_num (a * n + b)))
                         (real_pow (real_pow x a) n)))
              x)
              ((\x. real_pow x b) x)) diffl
         real_add
         (real_mul
          (real_mul
           (suminf
           (\n.
                real_mul
                (real_mul (real_of_num (SUC n))
                (real_inv (real_of_num (a * SUC n + b))))
                (real_pow (real_pow x a) n)))
          (real_mul (real_of_num a) (real_pow x (a - 1))))
         ((\x. real_pow x b) x))
         (real_mul (real_mul (real_of_num b) (real_pow x (b - 1)))
         ((\x.
               suminf
               (\n.
                    real_mul (real_inv (real_of_num (a * n + b)))
                    (real_pow (real_pow x a) n)))
         x)))
        x
        ==> ((\x.
                  suminf
                  (\n.
                       real_div (real_pow x (a * n + b))
                       (real_of_num (a * n + b)))) diffl
             real_div (real_pow x (b - 1))
             (real_sub (real_of_num 1) (real_pow x a)))
            x [181]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),5,4,3,11,13,180;
        ((\x.
              suminf
              (\n.
                   real_mul (real_inv (real_of_num (a * n + b)))
                   (real_pow (real_pow x a) n))) diffl
         real_mul
         (suminf
         (\n.
              real_mul
              (real_mul (real_of_num (SUC n))
              (real_inv (real_of_num (a * SUC n + b))))
              (real_pow (real_pow x a) n)))
         (real_mul (real_of_num a) (real_pow x (a - 1))))
        x /\
        ((\x. real_pow x b) diffl
         real_mul (real_of_num b) (real_pow x (b - 1)))
        x
        ==> ((\x.
                  suminf
                  (\n.
                       real_div (real_pow x (a * n + b))
                       (real_of_num (a * n + b)))) diffl
             real_div (real_pow x (b - 1))
             (real_sub (real_of_num 1) (real_pow x a)))
            x [182]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIFF_MUL))),5,4,3,11,13,181;
        ((\x. real_pow x b) diffl
         real_mul (real_of_num b) (real_pow x (b - 1)))
        x
        ==> ((\x.
                  suminf
                  (\n.
                       real_mul (real_inv (real_of_num (a * n + b)))
                       (real_pow (real_pow x a) n))) diffl
             real_mul
             (suminf
             (\n.
                  real_mul
                  (real_mul (real_of_num (SUC n))
                  (real_inv (real_of_num (a * SUC n + b))))
                  (real_pow (real_pow x a) n)))
             (real_mul (real_of_num a) (real_pow x (a - 1))))
            x
        ==> ((\x.
                  suminf
                  (\n.
                       real_div (real_pow x (a * n + b))
                       (real_of_num (a * n + b)))) diffl
             real_div (real_pow x (b - 1))
             (real_sub (real_of_num 1) (real_pow x a)))
            x [183]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "a ==> b ==> c <=> b /\\ a ==> c")]),5,4,3,11,13,182;
        ((\x.
              suminf
              (\n.
                   real_mul (real_inv (real_of_num (a * n + b)))
                   (real_pow (real_pow x a) n))) diffl
         real_mul
         (suminf
         (\n.
              real_mul
              (real_mul (real_of_num (SUC n))
              (real_inv (real_of_num (a * SUC n + b))))
              (real_pow (real_pow x a) n)))
         (real_mul (real_of_num a) (real_pow x (a - 1))))
        x
        ==> ((\x.
                  suminf
                  (\n.
                       real_div (real_pow x (a * n + b))
                       (real_of_num (a * n + b)))) diffl
             real_div (real_pow x (b - 1))
             (real_sub (real_of_num 1) (real_pow x a)))
            x [184]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "b:num"; parse_term "x:real"] DIFF_POW)),5,4,3,11,13,183;
        ((\x.
              (\x.
                   suminf
                   (\n.
                        real_mul (real_inv (real_of_num (a * n + b)))
                        (real_pow x n)))
              (real_pow x a)) diffl
         real_mul
         (suminf
         (\n.
              real_mul
              (real_mul (real_of_num (SUC n))
              (real_inv (real_of_num (a * SUC n + b))))
              (real_pow (real_pow x a) n)))
         (real_mul (real_of_num a) (real_pow x (a - 1))))
        x
        ==> ((\x.
                  suminf
                  (\n.
                       real_div (real_pow x (a * n + b))
                       (real_of_num (a * n + b)))) diffl
             real_div (real_pow x (b - 1))
             (real_sub (real_of_num 1) (real_pow x a)))
            x [185]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),5,4,3,11,13,184;
        ((\x.
              suminf
              (\n.
                   real_mul (real_inv (real_of_num (a * n + b)))
                   (real_pow x n))) diffl
         suminf
         (\n.
              real_mul
              (real_mul (real_of_num (SUC n))
              (real_inv (real_of_num (a * SUC n + b))))
              (real_pow (real_pow x a) n)))
        (real_pow x a) /\
        ((\x. real_pow x a) diffl
         real_mul (real_of_num a) (real_pow x (a - 1)))
        x
        ==> ((\x.
                  suminf
                  (\n.
                       real_div (real_pow x (a * n + b))
                       (real_of_num (a * n + b)))) diffl
             real_div (real_pow x (b - 1))
             (real_sub (real_of_num 1) (real_pow x a)))
            x [186]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIFF_CHAIN))),5,4,3,11,13,185;
        ((\x. real_pow x a) diffl
         real_mul (real_of_num a) (real_pow x (a - 1)))
        x
        ==> ((\x.
                  suminf
                  (\n.
                       real_mul (real_inv (real_of_num (a * n + b)))
                       (real_pow x n))) diffl
             suminf
             (\n.
                  real_mul
                  (real_mul (real_of_num (SUC n))
                  (real_inv (real_of_num (a * SUC n + b))))
                  (real_pow (real_pow x a) n)))
            (real_pow x a)
        ==> ((\x.
                  suminf
                  (\n.
                       real_div (real_pow x (a * n + b))
                       (real_of_num (a * n + b)))) diffl
             real_div (real_pow x (b - 1))
             (real_sub (real_of_num 1) (real_pow x a)))
            x [187]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "a ==> b ==> c <=> b /\\ a ==> c")]),5,4,3,11,13,186;
        ((\x.
              suminf
              (\n.
                   real_mul (real_inv (real_of_num (a * n + b)))
                   (real_pow x n))) diffl
         suminf
         (\n.
              real_mul
              (real_mul (real_of_num (SUC n))
              (real_inv (real_of_num (a * SUC n + b))))
              (real_pow (real_pow x a) n)))
        (real_pow x a)
        ==> ((\x.
                  suminf
                  (\n.
                       real_div (real_pow x (a * n + b))
                       (real_of_num (a * n + b)))) diffl
             real_div (real_pow x (b - 1))
             (real_sub (real_of_num 1) (real_pow x a)))
            x [188]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "a:num"; parse_term "x:real"] DIFF_POW)),5,4,3,11,13,187;
        ((\x.
              suminf
              (\n.
                   real_mul (real_inv (real_of_num (a * n + b)))
                   (real_pow x n))) diffl
         suminf
         (\n.
              real_mul
              (diffs (\n. real_inv (real_of_num (a * n + b))) n)
              (real_pow (real_pow x a) n)))
        (real_pow x a)
        ==> ((\x.
                  suminf
                  (\n.
                       real_div (real_pow x (a * n + b))
                       (real_of_num (a * n + b)))) diffl
             real_div (real_pow x (b - 1))
             (real_sub (real_of_num 1) (real_pow x a)))
            x [189]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [diffs]),5,4,3,11,13,188;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "((\\x. suminf (\\n. inv(&(a * n + b)) * x pow n)) diffl\n     (suminf (\\n. diffs (\\n. inv(&(a * n + b))) n * (x pow a) pow n)))(x pow a)")
  MP_TAC),5,4,3,11,13,42,189;
      (real_lt (real_abs (real_pow x a)) (real_of_num 1)
       ==> (\n. real_pow (real_pow x a) n) sums
           real_inv (real_sub (real_of_num 1) (real_pow x a)))
      ==> ((\x.
                suminf
                (\n.
                     real_div (real_pow x (a * n + b))
                     (real_of_num (a * n + b)))) diffl
           real_div (real_pow x (b - 1))
           (real_sub (real_of_num 1) (real_pow x a)))
          x [190]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,11,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "x pow a") GP)),5,4,3,11,190;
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
  ("@binding:Examples/polylog.ml:427:4:POLYLOG_THM:0", {miz|(\n.
     real_mul (real_inv (real_pow (real_of_num 16) n))
     (real_sub
      (real_sub
       (real_sub (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
       (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
      (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
     (real_div (real_of_num 1) (real_of_num (8 * n + 6))))) sums
pi [1]
proof
  !x.
      real_lt (real_abs x) (real_of_num 1)
      ==> ((\x.
                suminf
                (\n.
                     real_sub
                     (real_sub
                      (real_sub
                       (real_mul (real_of_num 4)
                       (real_mul (sqrt (real_of_num 2))
                       (real_div (real_pow x (8 * n + 1))
                       (real_of_num (8 * n + 1)))))
                      (real_mul (real_of_num 8)
                      (real_div (real_pow x (8 * n + 4))
                      (real_of_num (8 * n + 4)))))
                     (real_mul (real_of_num 4)
                     (real_mul (sqrt (real_of_num 2))
                     (real_div (real_pow x (8 * n + 5))
                     (real_of_num (8 * n + 5))))))
                     (real_mul (real_of_num 8)
                     (real_div (real_pow x (8 * n + 6))
                     (real_of_num (8 * n + 6)))))) diffl
           real_div
           (real_sub
            (real_sub
             (real_sub
              (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
             (real_mul (real_of_num 8) (real_pow x 3)))
            (real_mul (real_of_num 4)
            (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
           (real_mul (real_of_num 8) (real_pow x 5)))
           (real_sub (real_of_num 1) (real_pow x 8)))
          x [2]
  proof
    let x be real;
    assume real_lt (real_abs x) (real_of_num 1) [3];
    !e.
    real_lt (real_of_num 0) e
    ==> (?d.
       real_lt (real_of_num 0) d /\
       (!x'.
            real_lt (real_of_num 0)
            (real_abs (real_sub x' (real_of_num 0))) /\
            real_lt (real_abs (real_sub x' (real_of_num 0))) d
            ==> real_lt
                (real_abs
                (real_sub
                 (real_sub
                  (real_div
                   (real_sub
                    (suminf
                    (\n.
                         real_sub
                         (real_sub
                          (real_sub
                           (real_mul
                            (real_mul (real_of_num 4)
                            (sqrt (real_of_num 2)))
                           (real_div
                            (real_pow (real_add x x') (8 * n + 1))
                           (real_of_num (8 * n + 1))))
                          (real_mul (real_of_num 8)
                          (real_div
                           (real_pow (real_add x x') (8 * n + 4))
                          (real_of_num (8 * n + 4)))))
                         (real_mul
                          (real_mul (real_of_num 4)
                          (sqrt (real_of_num 2)))
                         (real_div
                          (real_pow (real_add x x') (8 * n + 5))
                         (real_of_num (8 * n + 5)))))
                         (real_mul (real_of_num 8)
                         (real_div
                          (real_pow (real_add x x') (8 * n + 6))
                         (real_of_num (8 * n + 6))))))
                   (suminf
                   (\n.
                        real_sub
                        (real_sub
                         (real_sub
                          (real_mul
                           (real_mul (real_of_num 4)
                           (sqrt (real_of_num 2)))
                          (real_div (real_pow x (8 * n + 1))
                          (real_of_num (8 * n + 1))))
                         (real_mul (real_of_num 8)
                         (real_div (real_pow x (8 * n + 4))
                         (real_of_num (8 * n + 4)))))
                        (real_mul
                         (real_mul (real_of_num 4)
                         (sqrt (real_of_num 2)))
                        (real_div (real_pow x (8 * n + 5))
                        (real_of_num (8 * n + 5)))))
                        (real_mul (real_of_num 8)
                        (real_div (real_pow x (8 * n + 6))
                        (real_of_num (8 * n + 6)))))))
                  x')
                 (real_div
                  (real_sub
                   (real_sub
                    (real_sub
                     (real_sub
                      (real_mul
                       (real_mul (real_of_num 4)
                       (sqrt (real_of_num 2)))
                      (suminf
                      (\n.
                           real_div
                           (real_pow (real_add x x') (8 * n + 1))
                           (real_of_num (8 * n + 1)))))
                     (real_mul (real_of_num 8)
                     (suminf
                     (\n.
                          real_div
                          (real_pow (real_add x x') (8 * n + 4))
                          (real_of_num (8 * n + 4))))))
                    (real_mul
                     (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                    (suminf
                    (\n.
                         real_div
                         (real_pow (real_add x x') (8 * n + 5))
                         (real_of_num (8 * n + 5))))))
                   (real_mul (real_of_num 8)
                   (suminf
                   (\n.
                        real_div (real_pow (real_add x x') (8 * n + 6))
                        (real_of_num (8 * n + 6))))))
                  (real_sub
                   (real_sub
                    (real_sub
                     (real_mul
                      (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                     (suminf
                     (\n.
                          real_div (real_pow x (8 * n + 1))
                          (real_of_num (8 * n + 1)))))
                    (real_mul (real_of_num 8)
                    (suminf
                    (\n.
                         real_div (real_pow x (8 * n + 4))
                         (real_of_num (8 * n + 4))))))
                   (real_mul
                    (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                   (suminf
                   (\n.
                        real_div (real_pow x (8 * n + 5))
                        (real_of_num (8 * n + 5))))))
                  (real_mul (real_of_num 8)
                  (suminf
                  (\n.
                       real_div (real_pow x (8 * n + 6))
                       (real_of_num (8 * n + 6)))))))
                 x'))
                (real_of_num 0)))
                e)) [4]
    proof
      let e be real;
      real_lt (real_of_num 0) e
      ==> (?d.
               real_lt (real_of_num 0) d /\
               (!x'.
                    real_lt (real_of_num 0)
                    (real_abs (real_sub x' (real_of_num 0))) /\
                    real_lt (real_abs (real_sub x' (real_of_num 0))) d
                    ==> real_lt
                        (real_abs
                        (real_sub
                         (real_sub
                          (real_div
                           (real_sub
                            (suminf
                            (\n.
                                 real_sub
                                 (real_sub
                                  (real_sub
                                   (real_mul
                                    (real_mul (real_of_num 4)
                                    (sqrt (real_of_num 2)))
                                   (real_div
                                    (real_pow (real_add x x')
                                    (8 * n + 1))
                                   (real_of_num (8 * n + 1))))
                                  (real_mul (real_of_num 8)
                                  (real_div
                                   (real_pow (real_add x x')
                                   (8 * n + 4))
                                  (real_of_num (8 * n + 4)))))
                                 (real_mul
                                  (real_mul (real_of_num 4)
                                  (sqrt (real_of_num 2)))
                                 (real_div
                                  (real_pow (real_add x x')
                                  (8 * n + 5))
                                 (real_of_num (8 * n + 5)))))
                                 (real_mul (real_of_num 8)
                                 (real_div
                                  (real_pow (real_add x x')
                                  (8 * n + 6))
                                 (real_of_num (8 * n + 6))))))
                           (suminf
                           (\n.
                                real_sub
                                (real_sub
                                 (real_sub
                                  (real_mul
                                   (real_mul (real_of_num 4)
                                   (sqrt (real_of_num 2)))
                                  (real_div (real_pow x (8 * n + 1))
                                  (real_of_num (8 * n + 1))))
                                 (real_mul (real_of_num 8)
                                 (real_div (real_pow x (8 * n + 4))
                                 (real_of_num (8 * n + 4)))))
                                (real_mul
                                 (real_mul (real_of_num 4)
                                 (sqrt (real_of_num 2)))
                                (real_div (real_pow x (8 * n + 5))
                                (real_of_num (8 * n + 5)))))
                                (real_mul (real_of_num 8)
                                (real_div (real_pow x (8 * n + 6))
                                (real_of_num (8 * n + 6)))))))
                          x')
                         (real_div
                          (real_sub
                           (real_sub
                            (real_sub
                             (real_sub
                              (real_mul
                               (real_mul (real_of_num 4)
                               (sqrt (real_of_num 2)))
                              (suminf
                              (\n.
                                   real_div
                                   (real_pow (real_add x x')
                                   (8 * n + 1))
                                   (real_of_num (8 * n + 1)))))
                             (real_mul (real_of_num 8)
                             (suminf
                             (\n.
                                  real_div
                                  (real_pow (real_add x x')
                                  (8 * n + 4))
                                  (real_of_num (8 * n + 4))))))
                            (real_mul
                             (real_mul (real_of_num 4)
                             (sqrt (real_of_num 2)))
                            (suminf
                            (\n.
                                 real_div
                                 (real_pow (real_add x x') (8 * n + 5))
                                 (real_of_num (8 * n + 5))))))
                           (real_mul (real_of_num 8)
                           (suminf
                           (\n.
                                real_div
                                (real_pow (real_add x x') (8 * n + 6))
                                (real_of_num (8 * n + 6))))))
                          (real_sub
                           (real_sub
                            (real_sub
                             (real_mul
                              (real_mul (real_of_num 4)
                              (sqrt (real_of_num 2)))
                             (suminf
                             (\n.
                                  real_div (real_pow x (8 * n + 1))
                                  (real_of_num (8 * n + 1)))))
                            (real_mul (real_of_num 8)
                            (suminf
                            (\n.
                                 real_div (real_pow x (8 * n + 4))
                                 (real_of_num (8 * n + 4))))))
                           (real_mul
                            (real_mul (real_of_num 4)
                            (sqrt (real_of_num 2)))
                           (suminf
                           (\n.
                                real_div (real_pow x (8 * n + 5))
                                (real_of_num (8 * n + 5))))))
                          (real_mul (real_of_num 8)
                          (suminf
                          (\n.
                               real_div (real_pow x (8 * n + 6))
                               (real_of_num (8 * n + 6)))))))
                         x'))
                        (real_of_num 0)))
                        e)) [5]
      proof
        assume real_lt (real_of_num 0) e [6];
        !h.
            real_lt (real_of_num 0) (real_abs h) /\
            real_lt (real_abs h)
            (real_sub (real_of_num 1) (real_abs x))
            ==> real_lt
                (real_abs
                (real_sub
                 (real_div
                  (real_sub
                   (suminf
                   (\n.
                        real_sub
                        (real_sub
                         (real_sub
                          (real_mul
                           (real_mul (real_of_num 4)
                           (sqrt (real_of_num 2)))
                          (real_div
                           (real_pow (real_add x h) (8 * n + 1))
                          (real_of_num (8 * n + 1))))
                         (real_mul (real_of_num 8)
                         (real_div
                          (real_pow (real_add x h) (8 * n + 4))
                         (real_of_num (8 * n + 4)))))
                        (real_mul
                         (real_mul (real_of_num 4)
                         (sqrt (real_of_num 2)))
                        (real_div (real_pow (real_add x h) (8 * n + 5))
                        (real_of_num (8 * n + 5)))))
                        (real_mul (real_of_num 8)
                        (real_div (real_pow (real_add x h) (8 * n + 6))
                        (real_of_num (8 * n + 6))))))
                  (suminf
                  (\n.
                       real_sub
                       (real_sub
                        (real_sub
                         (real_mul
                          (real_mul (real_of_num 4)
                          (sqrt (real_of_num 2)))
                         (real_div (real_pow x (8 * n + 1))
                         (real_of_num (8 * n + 1))))
                        (real_mul (real_of_num 8)
                        (real_div (real_pow x (8 * n + 4))
                        (real_of_num (8 * n + 4)))))
                       (real_mul
                        (real_mul (real_of_num 4)
                        (sqrt (real_of_num 2)))
                       (real_div (real_pow x (8 * n + 5))
                       (real_of_num (8 * n + 5)))))
                       (real_mul (real_of_num 8)
                       (real_div (real_pow x (8 * n + 6))
                       (real_of_num (8 * n + 6)))))))
                 h)
                (real_div
                 (real_sub
                  (real_sub
                   (real_sub
                    (real_sub
                     (real_mul
                      (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                     (suminf
                     (\n.
                          real_div
                          (real_pow (real_add x h) (8 * n + 1))
                          (real_of_num (8 * n + 1)))))
                    (real_mul (real_of_num 8)
                    (suminf
                    (\n.
                         real_div (real_pow (real_add x h) (8 * n + 4))
                         (real_of_num (8 * n + 4))))))
                   (real_mul
                    (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                   (suminf
                   (\n.
                        real_div (real_pow (real_add x h) (8 * n + 5))
                        (real_of_num (8 * n + 5))))))
                  (real_mul (real_of_num 8)
                  (suminf
                  (\n.
                       real_div (real_pow (real_add x h) (8 * n + 6))
                       (real_of_num (8 * n + 6))))))
                 (real_sub
                  (real_sub
                   (real_sub
                    (real_mul
                     (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                    (suminf
                    (\n.
                         real_div (real_pow x (8 * n + 1))
                         (real_of_num (8 * n + 1)))))
                   (real_mul (real_of_num 8)
                   (suminf
                   (\n.
                        real_div (real_pow x (8 * n + 4))
                        (real_of_num (8 * n + 4))))))
                  (real_mul
                   (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                  (suminf
                  (\n.
                       real_div (real_pow x (8 * n + 5))
                       (real_of_num (8 * n + 5))))))
                 (real_mul (real_of_num 8)
                 (suminf
                 (\n.
                      real_div (real_pow x (8 * n + 6))
                      (real_of_num (8 * n + 6)))))))
                h)))
                e [7]
        proof
          let h be real;
          real_lt (real_abs h) (real_sub (real_of_num 1) (real_abs x))
          ==> real_lt (real_of_num 0) (real_abs h)
          ==> real_lt
              (real_abs
              (real_sub
               (real_div
                (real_sub
                 (suminf
                 (\n.
                      real_sub
                      (real_sub
                       (real_sub
                        (real_mul
                         (real_mul (real_of_num 4)
                         (sqrt (real_of_num 2)))
                        (real_div (real_pow (real_add x h) (8 * n + 1))
                        (real_of_num (8 * n + 1))))
                       (real_mul (real_of_num 8)
                       (real_div (real_pow (real_add x h) (8 * n + 4))
                       (real_of_num (8 * n + 4)))))
                      (real_mul
                       (real_mul (real_of_num 4)
                       (sqrt (real_of_num 2)))
                      (real_div (real_pow (real_add x h) (8 * n + 5))
                      (real_of_num (8 * n + 5)))))
                      (real_mul (real_of_num 8)
                      (real_div (real_pow (real_add x h) (8 * n + 6))
                      (real_of_num (8 * n + 6))))))
                (suminf
                (\n.
                     real_sub
                     (real_sub
                      (real_sub
                       (real_mul
                        (real_mul (real_of_num 4)
                        (sqrt (real_of_num 2)))
                       (real_div (real_pow x (8 * n + 1))
                       (real_of_num (8 * n + 1))))
                      (real_mul (real_of_num 8)
                      (real_div (real_pow x (8 * n + 4))
                      (real_of_num (8 * n + 4)))))
                     (real_mul
                      (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                     (real_div (real_pow x (8 * n + 5))
                     (real_of_num (8 * n + 5)))))
                     (real_mul (real_of_num 8)
                     (real_div (real_pow x (8 * n + 6))
                     (real_of_num (8 * n + 6)))))))
               h)
              (real_div
               (real_sub
                (real_sub
                 (real_sub
                  (real_sub
                   (real_mul
                    (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                   (suminf
                   (\n.
                        real_div (real_pow (real_add x h) (8 * n + 1))
                        (real_of_num (8 * n + 1)))))
                  (real_mul (real_of_num 8)
                  (suminf
                  (\n.
                       real_div (real_pow (real_add x h) (8 * n + 4))
                       (real_of_num (8 * n + 4))))))
                 (real_mul
                  (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                 (suminf
                 (\n.
                      real_div (real_pow (real_add x h) (8 * n + 5))
                      (real_of_num (8 * n + 5))))))
                (real_mul (real_of_num 8)
                (suminf
                (\n.
                     real_div (real_pow (real_add x h) (8 * n + 6))
                     (real_of_num (8 * n + 6))))))
               (real_sub
                (real_sub
                 (real_sub
                  (real_mul
                   (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                  (suminf
                  (\n.
                       real_div (real_pow x (8 * n + 1))
                       (real_of_num (8 * n + 1)))))
                 (real_mul (real_of_num 8)
                 (suminf
                 (\n.
                      real_div (real_pow x (8 * n + 4))
                      (real_of_num (8 * n + 4))))))
                (real_mul
                 (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                (suminf
                (\n.
                     real_div (real_pow x (8 * n + 5))
                     (real_of_num (8 * n + 5))))))
               (real_mul (real_of_num 8)
               (suminf
               (\n.
                    real_div (real_pow x (8 * n + 6))
                    (real_of_num (8 * n + 6)))))))
              h)))
              e [8]
          proof
            assume real_lt (real_abs h)
                   (real_sub (real_of_num 1) (real_abs x)) [9];
            assume real_lt (real_of_num 0) (real_abs h) [10];
            real_lt (real_abs h)
            (real_sub (real_of_num 1) (real_abs x))
            ==> real_lt (real_abs (real_add x h)) (real_of_num 1) [11]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),3,6,10;
            real_lt (real_abs (real_add x h)) (real_of_num 1) [12]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "abs(h) < &1 - abs(x)")),3,6,10,9,11;
            real_lt (real_abs (real_add x h)) (real_of_num 1)
            ==> real_sub
                (suminf
                (\n.
                     real_sub
                     (real_sub
                      (real_sub
                       (real_mul
                        (real_mul (real_of_num 4)
                        (sqrt (real_of_num 2)))
                       (real_div (real_pow (real_add x h) (8 * n + 1))
                       (real_of_num (8 * n + 1))))
                      (real_mul (real_of_num 8)
                      (real_div (real_pow (real_add x h) (8 * n + 4))
                      (real_of_num (8 * n + 4)))))
                     (real_mul
                      (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                     (real_div (real_pow (real_add x h) (8 * n + 5))
                     (real_of_num (8 * n + 5)))))
                     (real_mul (real_of_num 8)
                     (real_div (real_pow (real_add x h) (8 * n + 6))
                     (real_of_num (8 * n + 6))))))
                (suminf
                (\n.
                     real_sub
                     (real_sub
                      (real_sub
                       (real_mul
                        (real_mul (real_of_num 4)
                        (sqrt (real_of_num 2)))
                       (real_div (real_pow x (8 * n + 1))
                       (real_of_num (8 * n + 1))))
                      (real_mul (real_of_num 8)
                      (real_div (real_pow x (8 * n + 4))
                      (real_of_num (8 * n + 4)))))
                     (real_mul
                      (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                     (real_div (real_pow x (8 * n + 5))
                     (real_of_num (8 * n + 5)))))
                     (real_mul (real_of_num 8)
                     (real_div (real_pow x (8 * n + 6))
                     (real_of_num (8 * n + 6)))))) =
                real_sub
                (real_sub
                 (real_sub
                  (real_sub
                   (real_mul
                    (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                   (suminf
                   (\n.
                        real_div (real_pow (real_add x h) (8 * n + 1))
                        (real_of_num (8 * n + 1)))))
                  (real_mul (real_of_num 8)
                  (suminf
                  (\n.
                       real_div (real_pow (real_add x h) (8 * n + 4))
                       (real_of_num (8 * n + 4))))))
                 (real_mul
                  (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                 (suminf
                 (\n.
                      real_div (real_pow (real_add x h) (8 * n + 5))
                      (real_of_num (8 * n + 5))))))
                (real_mul (real_of_num 8)
                (suminf
                (\n.
                     real_div (real_pow (real_add x h) (8 * n + 6))
                     (real_of_num (8 * n + 6))))))
                (real_sub
                 (real_sub
                  (real_sub
                   (real_mul
                    (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                   (suminf
                   (\n.
                        real_div (real_pow x (8 * n + 1))
                        (real_of_num (8 * n + 1)))))
                  (real_mul (real_of_num 8)
                  (suminf
                  (\n.
                       real_div (real_pow x (8 * n + 4))
                       (real_of_num (8 * n + 4))))))
                 (real_mul
                  (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                 (suminf
                 (\n.
                      real_div (real_pow x (8 * n + 5))
                      (real_of_num (8 * n + 5))))))
                (real_mul (real_of_num 8)
                (suminf
                (\n.
                     real_div (real_pow x (8 * n + 6))
                     (real_of_num (8 * n + 6)))))) [13]
            proof
              assume real_lt (real_abs (real_add x h)) (real_of_num 1) [14];
              !z.
                  real_lt (real_abs z) (real_of_num 1)
                  ==> suminf
                      (\n.
                           real_sub
                           (real_sub
                            (real_sub
                             (real_mul
                              (real_mul (real_of_num 4)
                              (sqrt (real_of_num 2)))
                             (real_div (real_pow z (8 * n + 1))
                             (real_of_num (8 * n + 1))))
                            (real_mul (real_of_num 8)
                            (real_div (real_pow z (8 * n + 4))
                            (real_of_num (8 * n + 4)))))
                           (real_mul
                            (real_mul (real_of_num 4)
                            (sqrt (real_of_num 2)))
                           (real_div (real_pow z (8 * n + 5))
                           (real_of_num (8 * n + 5)))))
                           (real_mul (real_of_num 8)
                           (real_div (real_pow z (8 * n + 6))
                           (real_of_num (8 * n + 6))))) =
                      real_sub
                      (real_sub
                       (real_sub
                        (real_mul
                         (real_mul (real_of_num 4)
                         (sqrt (real_of_num 2)))
                        (suminf
                        (\n.
                             real_div (real_pow z (8 * n + 1))
                             (real_of_num (8 * n + 1)))))
                       (real_mul (real_of_num 8)
                       (suminf
                       (\n.
                            real_div (real_pow z (8 * n + 4))
                            (real_of_num (8 * n + 4))))))
                      (real_mul
                       (real_mul (real_of_num 4)
                       (sqrt (real_of_num 2)))
                      (suminf
                      (\n.
                           real_div (real_pow z (8 * n + 5))
                           (real_of_num (8 * n + 5))))))
                      (real_mul (real_of_num 8)
                      (suminf
                      (\n.
                           real_div (real_pow z (8 * n + 6))
                           (real_of_num (8 * n + 6))))) [15]
              proof
                let z be real;
                real_lt (real_abs z) (real_of_num 1)
                ==> suminf
                    (\n.
                         real_sub
                         (real_sub
                          (real_sub
                           (real_mul
                            (real_mul (real_of_num 4)
                            (sqrt (real_of_num 2)))
                           (real_div (real_pow z (8 * n + 1))
                           (real_of_num (8 * n + 1))))
                          (real_mul (real_of_num 8)
                          (real_div (real_pow z (8 * n + 4))
                          (real_of_num (8 * n + 4)))))
                         (real_mul
                          (real_mul (real_of_num 4)
                          (sqrt (real_of_num 2)))
                         (real_div (real_pow z (8 * n + 5))
                         (real_of_num (8 * n + 5)))))
                         (real_mul (real_of_num 8)
                         (real_div (real_pow z (8 * n + 6))
                         (real_of_num (8 * n + 6))))) =
                    real_sub
                    (real_sub
                     (real_sub
                      (real_mul
                       (real_mul (real_of_num 4)
                       (sqrt (real_of_num 2)))
                      (suminf
                      (\n.
                           real_div (real_pow z (8 * n + 1))
                           (real_of_num (8 * n + 1)))))
                     (real_mul (real_of_num 8)
                     (suminf
                     (\n.
                          real_div (real_pow z (8 * n + 4))
                          (real_of_num (8 * n + 4))))))
                    (real_mul
                     (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                    (suminf
                    (\n.
                         real_div (real_pow z (8 * n + 5))
                         (real_of_num (8 * n + 5))))))
                    (real_mul (real_of_num 8)
                    (suminf
                    (\n.
                         real_div (real_pow z (8 * n + 6))
                         (real_of_num (8 * n + 6))))) [16]
                proof
                  assume real_lt (real_abs z) (real_of_num 1) [17];
                  ~(8 = 0) /\ ~(1 = 0) [18]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (CONV_TAC NUM_REDUCE_CONV),3,6,10,9,14,17;
                  ~(8 = 0) /\
                  ~(1 = 0) /\
                  real_lt (real_abs z) (real_of_num 1) [19]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,10,9,14,17,18;
                  summable
                  (\n.
                       real_div (real_pow z (8 * n + 1))
                       (real_of_num (8 * n + 1))) [20]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC POLYLOG_CONVERGES),3,6,10,9,14,17,19;
                  (\n.
                       real_div (real_pow z (8 * n + 1))
                       (real_of_num (8 * n + 1))) sums
                  suminf
                  (\n.
                       real_div (real_pow z (8 * n + 1))
                       (real_of_num (8 * n + 1))) [21]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUMMABLE_SUM),3,6,10,9,14,17,20;
                  (\n.
                       real_mul
                       (real_mul (real_of_num 4)
                       (sqrt (real_of_num 2)))
                       (real_div (real_pow z (8 * n + 1))
                       (real_of_num (8 * n + 1)))) sums
                  real_mul
                  (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                  (suminf
                  (\n.
                       real_div (real_pow z (8 * n + 1))
                       (real_of_num (8 * n + 1)))) [22]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SER_CMUL),3,6,10,9,14,17,21;
                  ~(8 = 0) /\ ~(4 = 0) [23]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (CONV_TAC NUM_REDUCE_CONV),3,6,10,9,14,17;
                  ~(8 = 0) /\
                  ~(4 = 0) /\
                  real_lt (real_abs z) (real_of_num 1) [24]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,10,9,14,17,23;
                  summable
                  (\n.
                       real_div (real_pow z (8 * n + 4))
                       (real_of_num (8 * n + 4))) [25]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC POLYLOG_CONVERGES),3,6,10,9,14,17,24;
                  (\n.
                       real_div (real_pow z (8 * n + 4))
                       (real_of_num (8 * n + 4))) sums
                  suminf
                  (\n.
                       real_div (real_pow z (8 * n + 4))
                       (real_of_num (8 * n + 4))) [26]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUMMABLE_SUM),3,6,10,9,14,17,25;
                  (\n.
                       real_mul (real_of_num 8)
                       (real_div (real_pow z (8 * n + 4))
                       (real_of_num (8 * n + 4)))) sums
                  real_mul (real_of_num 8)
                  (suminf
                  (\n.
                       real_div (real_pow z (8 * n + 4))
                       (real_of_num (8 * n + 4)))) [27]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SER_CMUL),3,6,10,9,14,17,26;
                  ~(8 = 0) /\ ~(5 = 0) [28]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (CONV_TAC NUM_REDUCE_CONV),3,6,10,9,14,17;
                  ~(8 = 0) /\
                  ~(5 = 0) /\
                  real_lt (real_abs z) (real_of_num 1) [29]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,10,9,14,17,28;
                  summable
                  (\n.
                       real_div (real_pow z (8 * n + 5))
                       (real_of_num (8 * n + 5))) [30]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC POLYLOG_CONVERGES),3,6,10,9,14,17,29;
                  (\n.
                       real_div (real_pow z (8 * n + 5))
                       (real_of_num (8 * n + 5))) sums
                  suminf
                  (\n.
                       real_div (real_pow z (8 * n + 5))
                       (real_of_num (8 * n + 5))) [31]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUMMABLE_SUM),3,6,10,9,14,17,30;
                  (\n.
                       real_mul
                       (real_mul (real_of_num 4)
                       (sqrt (real_of_num 2)))
                       (real_div (real_pow z (8 * n + 5))
                       (real_of_num (8 * n + 5)))) sums
                  real_mul
                  (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                  (suminf
                  (\n.
                       real_div (real_pow z (8 * n + 5))
                       (real_of_num (8 * n + 5)))) [32]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SER_CMUL),3,6,10,9,14,17,31;
                  ~(8 = 0) /\ ~(6 = 0) [33]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (CONV_TAC NUM_REDUCE_CONV),3,6,10,9,14,17;
                  ~(8 = 0) /\
                  ~(6 = 0) /\
                  real_lt (real_abs z) (real_of_num 1) [34]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,10,9,14,17,33;
                  summable
                  (\n.
                       real_div (real_pow z (8 * n + 6))
                       (real_of_num (8 * n + 6))) [35]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC POLYLOG_CONVERGES),3,6,10,9,14,17,34;
                  (\n.
                       real_div (real_pow z (8 * n + 6))
                       (real_of_num (8 * n + 6))) sums
                  suminf
                  (\n.
                       real_div (real_pow z (8 * n + 6))
                       (real_of_num (8 * n + 6))) [36]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUMMABLE_SUM),3,6,10,9,14,17,35;
                  (\n.
                       real_mul (real_of_num 8)
                       (real_div (real_pow z (8 * n + 6))
                       (real_of_num (8 * n + 6)))) sums
                  real_mul (real_of_num 8)
                  (suminf
                  (\n.
                       real_div (real_pow z (8 * n + 6))
                       (real_of_num (8 * n + 6)))) [37]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SER_CMUL),3,6,10,9,14,17,36;
                  (\n.
                       real_sub
                       (real_sub
                        (real_sub
                         (real_mul
                          (real_mul (real_of_num 4)
                          (sqrt (real_of_num 2)))
                         (real_div (real_pow z (8 * n + 1))
                         (real_of_num (8 * n + 1))))
                        (real_mul (real_of_num 8)
                        (real_div (real_pow z (8 * n + 4))
                        (real_of_num (8 * n + 4)))))
                       (real_mul
                        (real_mul (real_of_num 4)
                        (sqrt (real_of_num 2)))
                       (real_div (real_pow z (8 * n + 5))
                       (real_of_num (8 * n + 5)))))
                       (real_mul (real_of_num 8)
                       (real_div (real_pow z (8 * n + 6))
                       (real_of_num (8 * n + 6))))) sums
                  real_sub
                  (real_sub
                   (real_sub
                    (real_mul
                     (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                    (suminf
                    (\n.
                         real_div (real_pow z (8 * n + 1))
                         (real_of_num (8 * n + 1)))))
                   (real_mul (real_of_num 8)
                   (suminf
                   (\n.
                        real_div (real_pow z (8 * n + 4))
                        (real_of_num (8 * n + 4))))))
                  (real_mul
                   (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                  (suminf
                  (\n.
                       real_div (real_pow z (8 * n + 5))
                       (real_of_num (8 * n + 5))))))
                  (real_mul (real_of_num 8)
                  (suminf
                  (\n.
                       real_div (real_pow z (8 * n + 6))
                       (real_of_num (8 * n + 6))))) [38]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 4 (REPEAT (then_ (MATCH_MP_TAC SER_SUB) CONJ_TAC)),3,6,10,9,14,17,22,27,32,37;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (GSYM SUM_UNIQ)),3,6,10,9,14,17,38;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),3,6,10,9,14,16;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "!z. abs(z) < &1\n          ==> (suminf\n                  (\\n. (&4 * sqrt (&2)) * z pow (8 * n + 1) / &(8 * n + 1) -\n                       &8 * z pow (8 * n + 4) / &(8 * n + 4) -\n                       (&4 * sqrt (&2)) * z pow (8 * n + 5) / &(8 * n + 5) -\n                       &8 * z pow (8 * n + 6) / &(8 * n + 6)) =\n            (&4 * sqrt (&2)) * suminf (\\n. z pow (8 * n + 1) / &(8 * n + 1)) -\n             &8 * suminf (\\n. z pow (8 * n + 4) / &(8 * n + 4)) -\n             (&4 * sqrt (&2)) * suminf (\\n. z pow (8 * n + 5) / &(8 * n + 5)) -\n             &8 * suminf (\\n. z pow (8 * n + 6) / &(8 * n + 6)))")
  (fun th -> ASM_SIMP_TAC [th])),3,6,10,9,14,15;
            real_sub
            (suminf
            (\n.
                 real_sub
                 (real_sub
                  (real_sub
                   (real_mul
                    (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                   (real_div (real_pow (real_add x h) (8 * n + 1))
                   (real_of_num (8 * n + 1))))
                  (real_mul (real_of_num 8)
                  (real_div (real_pow (real_add x h) (8 * n + 4))
                  (real_of_num (8 * n + 4)))))
                 (real_mul
                  (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                 (real_div (real_pow (real_add x h) (8 * n + 5))
                 (real_of_num (8 * n + 5)))))
                 (real_mul (real_of_num 8)
                 (real_div (real_pow (real_add x h) (8 * n + 6))
                 (real_of_num (8 * n + 6))))))
            (suminf
            (\n.
                 real_sub
                 (real_sub
                  (real_sub
                   (real_mul
                    (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                   (real_div (real_pow x (8 * n + 1))
                   (real_of_num (8 * n + 1))))
                  (real_mul (real_of_num 8)
                  (real_div (real_pow x (8 * n + 4))
                  (real_of_num (8 * n + 4)))))
                 (real_mul
                  (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                 (real_div (real_pow x (8 * n + 5))
                 (real_of_num (8 * n + 5)))))
                 (real_mul (real_of_num 8)
                 (real_div (real_pow x (8 * n + 6))
                 (real_of_num (8 * n + 6)))))) =
            real_sub
            (real_sub
             (real_sub
              (real_sub
               (real_mul
                (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
               (suminf
               (\n.
                    real_div (real_pow (real_add x h) (8 * n + 1))
                    (real_of_num (8 * n + 1)))))
              (real_mul (real_of_num 8)
              (suminf
              (\n.
                   real_div (real_pow (real_add x h) (8 * n + 4))
                   (real_of_num (8 * n + 4))))))
             (real_mul
              (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
             (suminf
             (\n.
                  real_div (real_pow (real_add x h) (8 * n + 5))
                  (real_of_num (8 * n + 5))))))
            (real_mul (real_of_num 8)
            (suminf
            (\n.
                 real_div (real_pow (real_add x h) (8 * n + 6))
                 (real_of_num (8 * n + 6))))))
            (real_sub
             (real_sub
              (real_sub
               (real_mul
                (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
               (suminf
               (\n.
                    real_div (real_pow x (8 * n + 1))
                    (real_of_num (8 * n + 1)))))
              (real_mul (real_of_num 8)
              (suminf
              (\n.
                   real_div (real_pow x (8 * n + 4))
                   (real_of_num (8 * n + 4))))))
             (real_mul
              (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
             (suminf
             (\n.
                  real_div (real_pow x (8 * n + 5))
                  (real_of_num (8 * n + 5))))))
            (real_mul (real_of_num 8)
            (suminf
            (\n.
                 real_div (real_pow x (8 * n + 6))
                 (real_of_num (8 * n + 6)))))) [39]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "abs(x + h) < &1") ASSUME_TAC),3,6,10,9,12,13;
            real_div
            (real_sub
             (suminf
             (\n.
                  real_sub
                  (real_sub
                   (real_sub
                    (real_mul
                     (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                    (real_div (real_pow (real_add x h) (8 * n + 1))
                    (real_of_num (8 * n + 1))))
                   (real_mul (real_of_num 8)
                   (real_div (real_pow (real_add x h) (8 * n + 4))
                   (real_of_num (8 * n + 4)))))
                  (real_mul
                   (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                  (real_div (real_pow (real_add x h) (8 * n + 5))
                  (real_of_num (8 * n + 5)))))
                  (real_mul (real_of_num 8)
                  (real_div (real_pow (real_add x h) (8 * n + 6))
                  (real_of_num (8 * n + 6))))))
            (suminf
            (\n.
                 real_sub
                 (real_sub
                  (real_sub
                   (real_mul
                    (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                   (real_div (real_pow x (8 * n + 1))
                   (real_of_num (8 * n + 1))))
                  (real_mul (real_of_num 8)
                  (real_div (real_pow x (8 * n + 4))
                  (real_of_num (8 * n + 4)))))
                 (real_mul
                  (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                 (real_div (real_pow x (8 * n + 5))
                 (real_of_num (8 * n + 5)))))
                 (real_mul (real_of_num 8)
                 (real_div (real_pow x (8 * n + 6))
                 (real_of_num (8 * n + 6))))))) =
            real_div
            (real_sub
             (real_sub
              (real_sub
               (real_sub
                (real_mul
                 (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                (suminf
                (\n.
                     real_div (real_pow (real_add x h) (8 * n + 1))
                     (real_of_num (8 * n + 1)))))
               (real_mul (real_of_num 8)
               (suminf
               (\n.
                    real_div (real_pow (real_add x h) (8 * n + 4))
                    (real_of_num (8 * n + 4))))))
              (real_mul
               (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
              (suminf
              (\n.
                   real_div (real_pow (real_add x h) (8 * n + 5))
                   (real_of_num (8 * n + 5))))))
             (real_mul (real_of_num 8)
             (suminf
             (\n.
                  real_div (real_pow (real_add x h) (8 * n + 6))
                  (real_of_num (8 * n + 6))))))
            (real_sub
             (real_sub
              (real_sub
               (real_mul
                (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
               (suminf
               (\n.
                    real_div (real_pow x (8 * n + 1))
                    (real_of_num (8 * n + 1)))))
              (real_mul (real_of_num 8)
              (suminf
              (\n.
                   real_div (real_pow x (8 * n + 4))
                   (real_of_num (8 * n + 4))))))
             (real_mul
              (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
             (suminf
             (\n.
                  real_div (real_pow x (8 * n + 5))
                  (real_of_num (8 * n + 5))))))
            (real_mul (real_of_num 8)
            (suminf
            (\n.
                 real_div (real_pow x (8 * n + 6))
                 (real_of_num (8 * n + 6))))))) [40]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),3,6,10,9,39;
            real_div
            (real_sub
             (suminf
             (\n.
                  real_sub
                  (real_sub
                   (real_sub
                    (real_mul
                     (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                    (real_div (real_pow (real_add x h) (8 * n + 1))
                    (real_of_num (8 * n + 1))))
                   (real_mul (real_of_num 8)
                   (real_div (real_pow (real_add x h) (8 * n + 4))
                   (real_of_num (8 * n + 4)))))
                  (real_mul
                   (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                  (real_div (real_pow (real_add x h) (8 * n + 5))
                  (real_of_num (8 * n + 5)))))
                  (real_mul (real_of_num 8)
                  (real_div (real_pow (real_add x h) (8 * n + 6))
                  (real_of_num (8 * n + 6))))))
            (suminf
            (\n.
                 real_sub
                 (real_sub
                  (real_sub
                   (real_mul
                    (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                   (real_div (real_pow x (8 * n + 1))
                   (real_of_num (8 * n + 1))))
                  (real_mul (real_of_num 8)
                  (real_div (real_pow x (8 * n + 4))
                  (real_of_num (8 * n + 4)))))
                 (real_mul
                  (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                 (real_div (real_pow x (8 * n + 5))
                 (real_of_num (8 * n + 5)))))
                 (real_mul (real_of_num 8)
                 (real_div (real_pow x (8 * n + 6))
                 (real_of_num (8 * n + 6)))))))
            h =
            real_div
            (real_sub
             (real_sub
              (real_sub
               (real_sub
                (real_mul
                 (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                (suminf
                (\n.
                     real_div (real_pow (real_add x h) (8 * n + 1))
                     (real_of_num (8 * n + 1)))))
               (real_mul (real_of_num 8)
               (suminf
               (\n.
                    real_div (real_pow (real_add x h) (8 * n + 4))
                    (real_of_num (8 * n + 4))))))
              (real_mul
               (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
              (suminf
              (\n.
                   real_div (real_pow (real_add x h) (8 * n + 5))
                   (real_of_num (8 * n + 5))))))
             (real_mul (real_of_num 8)
             (suminf
             (\n.
                  real_div (real_pow (real_add x h) (8 * n + 6))
                  (real_of_num (8 * n + 6))))))
            (real_sub
             (real_sub
              (real_sub
               (real_mul
                (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
               (suminf
               (\n.
                    real_div (real_pow x (8 * n + 1))
                    (real_of_num (8 * n + 1)))))
              (real_mul (real_of_num 8)
              (suminf
              (\n.
                   real_div (real_pow x (8 * n + 4))
                   (real_of_num (8 * n + 4))))))
             (real_mul
              (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
             (suminf
             (\n.
                  real_div (real_pow x (8 * n + 5))
                  (real_of_num (8 * n + 5))))))
            (real_mul (real_of_num 8)
            (suminf
            (\n.
                 real_div (real_pow x (8 * n + 6))
                 (real_of_num (8 * n + 6)))))))
            h [41]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_THM_TAC),3,6,10,9,40;
            real_div
            (real_sub
             (suminf
             (\n.
                  real_sub
                  (real_sub
                   (real_sub
                    (real_mul
                     (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                    (real_div (real_pow (real_add x h) (8 * n + 1))
                    (real_of_num (8 * n + 1))))
                   (real_mul (real_of_num 8)
                   (real_div (real_pow (real_add x h) (8 * n + 4))
                   (real_of_num (8 * n + 4)))))
                  (real_mul
                   (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                  (real_div (real_pow (real_add x h) (8 * n + 5))
                  (real_of_num (8 * n + 5)))))
                  (real_mul (real_of_num 8)
                  (real_div (real_pow (real_add x h) (8 * n + 6))
                  (real_of_num (8 * n + 6))))))
            (suminf
            (\n.
                 real_sub
                 (real_sub
                  (real_sub
                   (real_mul
                    (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                   (real_div (real_pow x (8 * n + 1))
                   (real_of_num (8 * n + 1))))
                  (real_mul (real_of_num 8)
                  (real_div (real_pow x (8 * n + 4))
                  (real_of_num (8 * n + 4)))))
                 (real_mul
                  (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                 (real_div (real_pow x (8 * n + 5))
                 (real_of_num (8 * n + 5)))))
                 (real_mul (real_of_num 8)
                 (real_div (real_pow x (8 * n + 6))
                 (real_of_num (8 * n + 6)))))))
            h =
            real_div
            (real_sub
             (real_sub
              (real_sub
               (real_sub
                (real_mul
                 (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                (suminf
                (\n.
                     real_div (real_pow (real_add x h) (8 * n + 1))
                     (real_of_num (8 * n + 1)))))
               (real_mul (real_of_num 8)
               (suminf
               (\n.
                    real_div (real_pow (real_add x h) (8 * n + 4))
                    (real_of_num (8 * n + 4))))))
              (real_mul
               (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
              (suminf
              (\n.
                   real_div (real_pow (real_add x h) (8 * n + 5))
                   (real_of_num (8 * n + 5))))))
             (real_mul (real_of_num 8)
             (suminf
             (\n.
                  real_div (real_pow (real_add x h) (8 * n + 6))
                  (real_of_num (8 * n + 6))))))
            (real_sub
             (real_sub
              (real_sub
               (real_mul
                (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
               (suminf
               (\n.
                    real_div (real_pow x (8 * n + 1))
                    (real_of_num (8 * n + 1)))))
              (real_mul (real_of_num 8)
              (suminf
              (\n.
                   real_div (real_pow x (8 * n + 4))
                   (real_of_num (8 * n + 4))))))
             (real_mul
              (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
             (suminf
             (\n.
                  real_div (real_pow x (8 * n + 5))
                  (real_of_num (8 * n + 5))))))
            (real_mul (real_of_num 8)
            (suminf
            (\n.
                 real_div (real_pow x (8 * n + 6))
                 (real_of_num (8 * n + 6)))))))
            h /\
            real_lt (real_of_num 0) e [42]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,10,9,41;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "(a = a') /\\ &0 < b ==> abs(a - a') < b"))),3,6,10,9,42;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),3,6,8;
        !x'.
            real_lt (real_of_num 0) (real_abs x') /\
            real_lt (real_abs x')
            (real_sub (real_of_num 1) (real_abs x))
            ==> real_lt
                (real_abs
                (real_sub
                 (real_div
                  (real_sub
                   (suminf
                   (\n.
                        real_sub
                        (real_sub
                         (real_sub
                          (real_mul
                           (real_mul (real_of_num 4)
                           (sqrt (real_of_num 2)))
                          (real_div
                           (real_pow (real_add x x') (8 * n + 1))
                          (real_of_num (8 * n + 1))))
                         (real_mul (real_of_num 8)
                         (real_div
                          (real_pow (real_add x x') (8 * n + 4))
                         (real_of_num (8 * n + 4)))))
                        (real_mul
                         (real_mul (real_of_num 4)
                         (sqrt (real_of_num 2)))
                        (real_div
                         (real_pow (real_add x x') (8 * n + 5))
                        (real_of_num (8 * n + 5)))))
                        (real_mul (real_of_num 8)
                        (real_div
                         (real_pow (real_add x x') (8 * n + 6))
                        (real_of_num (8 * n + 6))))))
                  (suminf
                  (\n.
                       real_sub
                       (real_sub
                        (real_sub
                         (real_mul
                          (real_mul (real_of_num 4)
                          (sqrt (real_of_num 2)))
                         (real_div (real_pow x (8 * n + 1))
                         (real_of_num (8 * n + 1))))
                        (real_mul (real_of_num 8)
                        (real_div (real_pow x (8 * n + 4))
                        (real_of_num (8 * n + 4)))))
                       (real_mul
                        (real_mul (real_of_num 4)
                        (sqrt (real_of_num 2)))
                       (real_div (real_pow x (8 * n + 5))
                       (real_of_num (8 * n + 5)))))
                       (real_mul (real_of_num 8)
                       (real_div (real_pow x (8 * n + 6))
                       (real_of_num (8 * n + 6)))))))
                 x')
                (real_div
                 (real_sub
                  (real_sub
                   (real_sub
                    (real_sub
                     (real_mul
                      (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                     (suminf
                     (\n.
                          real_div
                          (real_pow (real_add x x') (8 * n + 1))
                          (real_of_num (8 * n + 1)))))
                    (real_mul (real_of_num 8)
                    (suminf
                    (\n.
                         real_div
                         (real_pow (real_add x x') (8 * n + 4))
                         (real_of_num (8 * n + 4))))))
                   (real_mul
                    (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                   (suminf
                   (\n.
                        real_div (real_pow (real_add x x') (8 * n + 5))
                        (real_of_num (8 * n + 5))))))
                  (real_mul (real_of_num 8)
                  (suminf
                  (\n.
                       real_div (real_pow (real_add x x') (8 * n + 6))
                       (real_of_num (8 * n + 6))))))
                 (real_sub
                  (real_sub
                   (real_sub
                    (real_mul
                     (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                    (suminf
                    (\n.
                         real_div (real_pow x (8 * n + 1))
                         (real_of_num (8 * n + 1)))))
                   (real_mul (real_of_num 8)
                   (suminf
                   (\n.
                        real_div (real_pow x (8 * n + 4))
                        (real_of_num (8 * n + 4))))))
                  (real_mul
                   (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                  (suminf
                  (\n.
                       real_div (real_pow x (8 * n + 5))
                       (real_of_num (8 * n + 5))))))
                 (real_mul (real_of_num 8)
                 (suminf
                 (\n.
                      real_div (real_pow x (8 * n + 6))
                      (real_of_num (8 * n + 6)))))))
                x')))
                e [43]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "h:real")),3,6,7;
        real_lt (real_of_num 0) (real_sub (real_of_num 1) (real_abs x)) /\
        (!x'.
             real_lt (real_of_num 0)
             (real_abs (real_sub x' (real_of_num 0))) /\
             real_lt (real_abs (real_sub x' (real_of_num 0)))
             (real_sub (real_of_num 1) (real_abs x))
             ==> real_lt
                 (real_abs
                 (real_sub
                  (real_sub
                   (real_div
                    (real_sub
                     (suminf
                     (\n.
                          real_sub
                          (real_sub
                           (real_sub
                            (real_mul
                             (real_mul (real_of_num 4)
                             (sqrt (real_of_num 2)))
                            (real_div
                             (real_pow (real_add x x') (8 * n + 1))
                            (real_of_num (8 * n + 1))))
                           (real_mul (real_of_num 8)
                           (real_div
                            (real_pow (real_add x x') (8 * n + 4))
                           (real_of_num (8 * n + 4)))))
                          (real_mul
                           (real_mul (real_of_num 4)
                           (sqrt (real_of_num 2)))
                          (real_div
                           (real_pow (real_add x x') (8 * n + 5))
                          (real_of_num (8 * n + 5)))))
                          (real_mul (real_of_num 8)
                          (real_div
                           (real_pow (real_add x x') (8 * n + 6))
                          (real_of_num (8 * n + 6))))))
                    (suminf
                    (\n.
                         real_sub
                         (real_sub
                          (real_sub
                           (real_mul
                            (real_mul (real_of_num 4)
                            (sqrt (real_of_num 2)))
                           (real_div (real_pow x (8 * n + 1))
                           (real_of_num (8 * n + 1))))
                          (real_mul (real_of_num 8)
                          (real_div (real_pow x (8 * n + 4))
                          (real_of_num (8 * n + 4)))))
                         (real_mul
                          (real_mul (real_of_num 4)
                          (sqrt (real_of_num 2)))
                         (real_div (real_pow x (8 * n + 5))
                         (real_of_num (8 * n + 5)))))
                         (real_mul (real_of_num 8)
                         (real_div (real_pow x (8 * n + 6))
                         (real_of_num (8 * n + 6)))))))
                   x')
                  (real_div
                   (real_sub
                    (real_sub
                     (real_sub
                      (real_sub
                       (real_mul
                        (real_mul (real_of_num 4)
                        (sqrt (real_of_num 2)))
                       (suminf
                       (\n.
                            real_div
                            (real_pow (real_add x x') (8 * n + 1))
                            (real_of_num (8 * n + 1)))))
                      (real_mul (real_of_num 8)
                      (suminf
                      (\n.
                           real_div
                           (real_pow (real_add x x') (8 * n + 4))
                           (real_of_num (8 * n + 4))))))
                     (real_mul
                      (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                     (suminf
                     (\n.
                          real_div
                          (real_pow (real_add x x') (8 * n + 5))
                          (real_of_num (8 * n + 5))))))
                    (real_mul (real_of_num 8)
                    (suminf
                    (\n.
                         real_div
                         (real_pow (real_add x x') (8 * n + 6))
                         (real_of_num (8 * n + 6))))))
                   (real_sub
                    (real_sub
                     (real_sub
                      (real_mul
                       (real_mul (real_of_num 4)
                       (sqrt (real_of_num 2)))
                      (suminf
                      (\n.
                           real_div (real_pow x (8 * n + 1))
                           (real_of_num (8 * n + 1)))))
                     (real_mul (real_of_num 8)
                     (suminf
                     (\n.
                          real_div (real_pow x (8 * n + 4))
                          (real_of_num (8 * n + 4))))))
                    (real_mul
                     (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                    (suminf
                    (\n.
                         real_div (real_pow x (8 * n + 5))
                         (real_of_num (8 * n + 5))))))
                   (real_mul (real_of_num 8)
                   (suminf
                   (\n.
                        real_div (real_pow x (8 * n + 6))
                        (real_of_num (8 * n + 6)))))))
                  x'))
                 (real_of_num 0)))
                 e) [44]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REAL_SUB_LT; REAL_SUB_RZERO]),3,6,43;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "&1 - abs(x)")),3,6,44;
    qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),3,5;
    ((\x'.
    real_sub
    ((\h.
      real_div
      (real_sub
       (suminf
       (\n.
            real_sub
            (real_sub
             (real_sub
              (real_mul
               (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
              (real_div (real_pow (real_add x h) (8 * n + 1))
              (real_of_num (8 * n + 1))))
             (real_mul (real_of_num 8)
             (real_div (real_pow (real_add x h) (8 * n + 4))
             (real_of_num (8 * n + 4)))))
            (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
            (real_div (real_pow (real_add x h) (8 * n + 5))
            (real_of_num (8 * n + 5)))))
            (real_mul (real_of_num 8)
            (real_div (real_pow (real_add x h) (8 * n + 6))
            (real_of_num (8 * n + 6))))))
      (suminf
      (\n.
           real_sub
           (real_sub
            (real_sub
             (real_mul
              (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
             (real_div (real_pow x (8 * n + 1))
             (real_of_num (8 * n + 1))))
            (real_mul (real_of_num 8)
            (real_div (real_pow x (8 * n + 4))
            (real_of_num (8 * n + 4)))))
           (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
           (real_div (real_pow x (8 * n + 5))
           (real_of_num (8 * n + 5)))))
           (real_mul (real_of_num 8)
           (real_div (real_pow x (8 * n + 6))
           (real_of_num (8 * n + 6)))))))
      h)
    x')
    ((\h.
      real_div
      (real_sub
       (real_sub
        (real_sub
         (real_sub
          (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
          (suminf
          (\n.
               real_div (real_pow (real_add x h) (8 * n + 1))
               (real_of_num (8 * n + 1)))))
         (real_mul (real_of_num 8)
         (suminf
         (\n.
              real_div (real_pow (real_add x h) (8 * n + 4))
              (real_of_num (8 * n + 4))))))
        (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
        (suminf
        (\n.
             real_div (real_pow (real_add x h) (8 * n + 5))
             (real_of_num (8 * n + 5))))))
       (real_mul (real_of_num 8)
       (suminf
       (\n.
            real_div (real_pow (real_add x h) (8 * n + 6))
            (real_of_num (8 * n + 6))))))
      (real_sub
       (real_sub
        (real_sub
         (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
         (suminf
         (\n.
              real_div (real_pow x (8 * n + 1))
              (real_of_num (8 * n + 1)))))
        (real_mul (real_of_num 8)
        (suminf
        (\n.
             real_div (real_pow x (8 * n + 4))
             (real_of_num (8 * n + 4))))))
       (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
       (suminf
       (\n.
            real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))))
      (real_mul (real_of_num 8)
      (suminf
      (\n. real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))))
      h)
    x')) tends_real_real
    (real_of_num 0))
    (real_of_num 0) [45]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LIM])),3,4;
    ((\h.
    real_div
    (real_sub
    (real_sub
    (real_sub
    (real_sub
    (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n.
         real_div (real_pow (real_add x h) (8 * n + 1))
         (real_of_num (8 * n + 1)))))
    (real_mul (real_of_num 8)
    (suminf
    (\n.
        real_div (real_pow (real_add x h) (8 * n + 4))
        (real_of_num (8 * n + 4))))))
    (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n.
       real_div (real_pow (real_add x h) (8 * n + 5))
       (real_of_num (8 * n + 5))))))
    (real_mul (real_of_num 8)
    (suminf
    (\n.
      real_div (real_pow (real_add x h) (8 * n + 6))
      (real_of_num (8 * n + 6))))))
    (real_sub
    (real_sub
    (real_sub
    (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n. real_div (real_pow x (8 * n + 1)) (real_of_num (8 * n + 1)))))
    (real_mul (real_of_num 8)
    (suminf
    (\n. real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4))))))
    (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n. real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))))
    (real_mul (real_of_num 8)
    (suminf
    (\n. real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))))
    h) tends_real_real
    real_div
    (real_sub
    (real_sub
    (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2))) (real_pow x 4)))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_sub (real_of_num 1) (real_pow x 8)))
    (real_of_num 0)
    ==> ((\h.
    real_div
    (real_sub
     (suminf
     (\n.
          real_sub
          (real_sub
           (real_sub
            (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
            (real_div (real_pow (real_add x h) (8 * n + 1))
            (real_of_num (8 * n + 1))))
           (real_mul (real_of_num 8)
           (real_div (real_pow (real_add x h) (8 * n + 4))
           (real_of_num (8 * n + 4)))))
          (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
          (real_div (real_pow (real_add x h) (8 * n + 5))
          (real_of_num (8 * n + 5)))))
          (real_mul (real_of_num 8)
          (real_div (real_pow (real_add x h) (8 * n + 6))
          (real_of_num (8 * n + 6))))))
    (suminf
    (\n.
         real_sub
         (real_sub
          (real_sub
           (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
           (real_div (real_pow x (8 * n + 1))
           (real_of_num (8 * n + 1))))
          (real_mul (real_of_num 8)
          (real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))))
         (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
         (real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5)))))
         (real_mul (real_of_num 8)
         (real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))))
    h) tends_real_real
    real_div
    (real_sub
    (real_sub
    (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_pow x 4)))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_sub (real_of_num 1) (real_pow x 8)))
    (real_of_num 0) [46]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (ONCE_REWRITE_RULE [IMP_CONJ] LIM_TRANSFORM)),3,45;
    ((\x.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n. real_div (real_pow x (8 * n + 1)) (real_of_num (8 * n + 1)))))
    (real_mul (real_of_num 8)
    (suminf
    (\n. real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4))))))
    (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n. real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))))
    (real_mul (real_of_num 8)
    (suminf
    (\n. real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))) diffl
    real_div
    (real_sub
    (real_sub
    (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2))) (real_pow x 4)))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_sub (real_of_num 1) (real_pow x 8)))
    x
    ==> ((\x.
    suminf
    (\n.
         real_sub
         (real_sub
          (real_sub
           (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
           (real_div (real_pow x (8 * n + 1))
           (real_of_num (8 * n + 1))))
          (real_mul (real_of_num 8)
          (real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))))
         (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
         (real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5)))))
         (real_mul (real_of_num 8)
         (real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))) diffl
    real_div
    (real_sub
    (real_sub
    (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_pow x 4)))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_sub (real_of_num 1) (real_pow x 8)))
    x [47] by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [diffl]),3,46;
    ((\x.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (suminf
    (\n. real_div (real_pow x (8 * n + 1)) (real_of_num (8 * n + 1))))))
    (real_mul (real_of_num 8)
    (suminf
    (\n. real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4))))))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (suminf
    (\n. real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5)))))))
    (real_mul (real_of_num 8)
    (suminf
    (\n. real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))) diffl
    real_div
    (real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2)) (real_of_num 1)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_of_num 4) (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_sub (real_of_num 1) (real_pow x 8)))
    x
    ==> ((\x.
    suminf
    (\n.
         real_sub
         (real_sub
          (real_sub
           (real_mul (real_of_num 4)
           (real_mul (sqrt (real_of_num 2))
           (real_div (real_pow x (8 * n + 1))
           (real_of_num (8 * n + 1)))))
          (real_mul (real_of_num 8)
          (real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))))
         (real_mul (real_of_num 4)
         (real_mul (sqrt (real_of_num 2))
         (real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))))
         (real_mul (real_of_num 8)
         (real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))) diffl
    real_div
    (real_sub
    (real_sub
    (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_sub (real_of_num 1) (real_pow x 8)))
    x [48]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_MUL_ASSOC; REAL_MUL_RID]),3,47;
    ((\x.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (suminf
    (\n.
       real_mul (real_pow x (8 * n + 1))
       (real_inv (real_of_num (8 * n + 1)))))))
    (real_mul (real_of_num 8)
    (suminf
    (\n.
      real_mul (real_pow x (8 * n + 4))
      (real_inv (real_of_num (8 * n + 4)))))))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (suminf
    (\n.
     real_mul (real_pow x (8 * n + 5))
     (real_inv (real_of_num (8 * n + 5))))))))
    (real_mul (real_of_num 8)
    (suminf
    (\n.
     real_mul (real_pow x (8 * n + 6))
     (real_inv (real_of_num (8 * n + 6))))))) diffl
    real_mul
    (real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2)) (real_of_num 1)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_of_num 4) (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_inv (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    suminf
    (\n.
         real_sub
         (real_sub
          (real_sub
           (real_mul (real_of_num 4)
           (real_mul (sqrt (real_of_num 2))
           (real_mul (real_pow x (8 * n + 1))
           (real_inv (real_of_num (8 * n + 1))))))
          (real_mul (real_of_num 8)
          (real_mul (real_pow x (8 * n + 4))
          (real_inv (real_of_num (8 * n + 4))))))
         (real_mul (real_of_num 4)
         (real_mul (sqrt (real_of_num 2))
         (real_mul (real_pow x (8 * n + 5))
         (real_inv (real_of_num (8 * n + 5)))))))
         (real_mul (real_of_num 8)
         (real_mul (real_pow x (8 * n + 6))
         (real_inv (real_of_num (8 * n + 6))))))) diffl
    real_mul
    (real_sub
    (real_sub
    (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_inv (real_sub (real_of_num 1) (real_pow x 8))))
    x [49]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM real_div]),3,48;
    ((\x.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n.
       real_mul (real_pow x (8 * n + 1))
       (real_inv (real_of_num (8 * n + 1))))))
    (real_mul (real_of_num 8)
    (suminf
    (\n.
      real_mul (real_pow x (8 * n + 4))
      (real_inv (real_of_num (8 * n + 4)))))))
    (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n.
     real_mul (real_pow x (8 * n + 5))
     (real_inv (real_of_num (8 * n + 5)))))))
    (real_mul (real_of_num 8)
    (suminf
    (\n.
     real_mul (real_pow x (8 * n + 6))
     (real_inv (real_of_num (8 * n + 6))))))) diffl
    real_mul
    (real_sub
    (real_sub
    (real_sub
    (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_of_num 1))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2))) (real_pow x 4)))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_inv (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    suminf
    (\n.
         real_sub
         (real_sub
          (real_sub
           (real_mul
            (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
            (real_pow x (8 * n + 1)))
           (real_inv (real_of_num (8 * n + 1))))
          (real_mul (real_mul (real_of_num 8) (real_pow x (8 * n + 4)))
          (real_inv (real_of_num (8 * n + 4)))))
         (real_mul
          (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
          (real_pow x (8 * n + 5)))
         (real_inv (real_of_num (8 * n + 5)))))
         (real_mul (real_mul (real_of_num 8) (real_pow x (8 * n + 6)))
         (real_inv (real_of_num (8 * n + 6)))))) diffl
    real_mul
    (real_sub
    (real_sub
    (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_pow x 4)))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_inv (real_sub (real_of_num 1) (real_pow x 8))))
    x [50]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_MUL_ASSOC]),3,49;
    ((\x.
    real_sub
    (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n.
     real_mul (real_pow x (8 * n + 1))
     (real_inv (real_of_num (8 * n + 1))))))
    (real_add
    (real_mul (real_of_num 8)
    (suminf
    (\n.
      real_mul (real_pow x (8 * n + 4))
      (real_inv (real_of_num (8 * n + 4))))))
    (real_add
    (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n.
      real_mul (real_pow x (8 * n + 5))
      (real_inv (real_of_num (8 * n + 5))))))
    (real_mul (real_of_num 8)
    (suminf
    (\n.
     real_mul (real_pow x (8 * n + 6))
     (real_inv (real_of_num (8 * n + 6))))))))) diffl
    real_mul
    (real_sub
    (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_of_num 1))
    (real_add (real_mul (real_of_num 8) (real_pow x 3))
    (real_add
    (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2))) (real_pow x 4))
    (real_mul (real_of_num 8) (real_pow x 5)))))
    (real_inv (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    suminf
    (\n.
         real_sub
         (real_sub
          (real_sub
           (real_mul
            (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
            (real_pow x (8 * n + 1)))
           (real_inv (real_of_num (8 * n + 1))))
          (real_mul (real_mul (real_of_num 8) (real_pow x (8 * n + 4)))
          (real_inv (real_of_num (8 * n + 4)))))
         (real_mul
          (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
          (real_pow x (8 * n + 5)))
         (real_inv (real_of_num (8 * n + 5)))))
         (real_mul (real_mul (real_of_num 8) (real_pow x (8 * n + 6)))
         (real_inv (real_of_num (8 * n + 6)))))) diffl
    real_mul
    (real_sub
    (real_sub
    (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_pow x 4)))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_inv (real_sub (real_of_num 1) (real_pow x 8))))
    x [51]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "a - (b + c + d) = a - b - c - d")]),3,50;
    ((\x.
    real_sub
    ((\x.
      real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
      (suminf
      (\n. real_div (real_pow x (8 * n + 1)) (real_of_num (8 * n + 1)))))
    x)
    ((\x.
      real_add
      ((\x.
            real_mul (real_of_num 8)
            (suminf
            (\n.
                 real_div (real_pow x (8 * n + 4))
                 (real_of_num (8 * n + 4)))))
      x)
      ((\x.
            real_add
            ((\x.
                  real_mul
                  (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
                  (suminf
                  (\n.
                       real_div (real_pow x (8 * n + 5))
                       (real_of_num (8 * n + 5)))))
            x)
            ((\x.
                  real_mul (real_of_num 8)
                  (suminf
                  (\n.
                       real_div (real_pow x (8 * n + 6))
                       (real_of_num (8 * n + 6)))))
            x))
      x))
    x)) diffl
    real_sub
    (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_of_num 1) (real_sub (real_of_num 1) (real_pow x 8))))
    (real_add
    (real_mul (real_of_num 8)
    (real_div (real_pow x 3) (real_sub (real_of_num 1) (real_pow x 8))))
    (real_add
    (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_pow x 4) (real_sub (real_of_num 1) (real_pow x 8))))
    (real_mul (real_of_num 8)
    (real_div (real_pow x 5) (real_sub (real_of_num 1) (real_pow x 8)))))))
    x
    ==> ((\x.
    suminf
    (\n.
         real_sub
         (real_sub
          (real_sub
           (real_mul (real_of_num 4)
           (real_mul (sqrt (real_of_num 2))
           (real_div (real_pow x (8 * n + 1))
           (real_of_num (8 * n + 1)))))
          (real_mul (real_of_num 8)
          (real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))))
         (real_mul (real_of_num 4)
         (real_mul (sqrt (real_of_num 2))
         (real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))))
         (real_mul (real_of_num 8)
         (real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))) diffl
    real_div
    (real_sub
    (real_sub
    (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_sub (real_of_num 1) (real_pow x 8)))
    x [52]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [real_div; REAL_MUL_ASSOC; GSYM REAL_ADD_RDISTRIB; GSYM REAL_SUB_RDISTRIB])),3,51;
    ((\x.
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n. real_div (real_pow x (8 * n + 1)) (real_of_num (8 * n + 1))))) diffl
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_of_num 1) (real_sub (real_of_num 1) (real_pow x 8))))
    x /\
    ((\x.
    real_add
    ((\x.
      real_mul (real_of_num 8)
      (suminf
      (\n. real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))))
    x)
    ((\x.
      real_add
      ((\x.
            real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
            (suminf
            (\n.
                 real_div (real_pow x (8 * n + 5))
                 (real_of_num (8 * n + 5)))))
      x)
      ((\x.
            real_mul (real_of_num 8)
            (suminf
            (\n.
                 real_div (real_pow x (8 * n + 6))
                 (real_of_num (8 * n + 6)))))
      x))
    x)) diffl
    real_add
    (real_mul (real_of_num 8)
    (real_div (real_pow x 3) (real_sub (real_of_num 1) (real_pow x 8))))
    (real_add
    (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_pow x 4) (real_sub (real_of_num 1) (real_pow x 8))))
    (real_mul (real_of_num 8)
    (real_div (real_pow x 5) (real_sub (real_of_num 1) (real_pow x 8))))))
    x
    ==> ((\x.
    suminf
    (\n.
         real_sub
         (real_sub
          (real_sub
           (real_mul (real_of_num 4)
           (real_mul (sqrt (real_of_num 2))
           (real_div (real_pow x (8 * n + 1))
           (real_of_num (8 * n + 1)))))
          (real_mul (real_of_num 8)
          (real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))))
         (real_mul (real_of_num 4)
         (real_mul (sqrt (real_of_num 2))
         (real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))))
         (real_mul (real_of_num 8)
         (real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))) diffl
    real_div
    (real_sub
    (real_sub
    (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_sub (real_of_num 1) (real_pow x 8)))
    x [53]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIFF_SUB)))),3,52;
    ((\x.
    real_add
    ((\x.
      real_mul (real_of_num 8)
      (suminf
      (\n. real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))))
    x)
    ((\x.
      real_add
      ((\x.
            real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
            (suminf
            (\n.
                 real_div (real_pow x (8 * n + 5))
                 (real_of_num (8 * n + 5)))))
      x)
      ((\x.
            real_mul (real_of_num 8)
            (suminf
            (\n.
                 real_div (real_pow x (8 * n + 6))
                 (real_of_num (8 * n + 6)))))
      x))
    x)) diffl
    real_add
    (real_mul (real_of_num 8)
    (real_div (real_pow x 3) (real_sub (real_of_num 1) (real_pow x 8))))
    (real_add
    (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_pow x 4) (real_sub (real_of_num 1) (real_pow x 8))))
    (real_mul (real_of_num 8)
    (real_div (real_pow x 5) (real_sub (real_of_num 1) (real_pow x 8))))))
    x
    ==> ((\x.
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n. real_div (real_pow x (8 * n + 1)) (real_of_num (8 * n + 1))))) diffl
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_of_num 1) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    suminf
    (\n.
         real_sub
         (real_sub
          (real_sub
           (real_mul (real_of_num 4)
           (real_mul (sqrt (real_of_num 2))
           (real_div (real_pow x (8 * n + 1))
           (real_of_num (8 * n + 1)))))
          (real_mul (real_of_num 8)
          (real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))))
         (real_mul (real_of_num 4)
         (real_mul (sqrt (real_of_num 2))
         (real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))))
         (real_mul (real_of_num 8)
         (real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))) diffl
    real_div
    (real_sub
    (real_sub
    (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_sub (real_of_num 1) (real_pow x 8)))
    x [54]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "a ==> b ==> c <=> b /\\ a ==> c")])),3,53;
    ((\x.
    real_mul (real_of_num 8)
    (suminf
    (\n. real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4))))) diffl
    real_mul (real_of_num 8)
    (real_div (real_pow x 3) (real_sub (real_of_num 1) (real_pow x 8))))
    x /\
    ((\x.
    real_add
    ((\x.
      real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
      (suminf
      (\n. real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5)))))
    x)
    ((\x.
      real_mul (real_of_num 8)
      (suminf
      (\n. real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))
    x)) diffl
    real_add
    (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_pow x 4) (real_sub (real_of_num 1) (real_pow x 8))))
    (real_mul (real_of_num 8)
    (real_div (real_pow x 5) (real_sub (real_of_num 1) (real_pow x 8)))))
    x
    ==> ((\x.
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n. real_div (real_pow x (8 * n + 1)) (real_of_num (8 * n + 1))))) diffl
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_of_num 1) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    suminf
    (\n.
         real_sub
         (real_sub
          (real_sub
           (real_mul (real_of_num 4)
           (real_mul (sqrt (real_of_num 2))
           (real_div (real_pow x (8 * n + 1))
           (real_of_num (8 * n + 1)))))
          (real_mul (real_of_num 8)
          (real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))))
         (real_mul (real_of_num 4)
         (real_mul (sqrt (real_of_num 2))
         (real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))))
         (real_mul (real_of_num 8)
         (real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))) diffl
    real_div
    (real_sub
    (real_sub
    (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_sub (real_of_num 1) (real_pow x 8)))
    x [55]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIFF_ADD)))),3,54;
    ((\x.
    real_add
    ((\x.
      real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
      (suminf
      (\n. real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5)))))
    x)
    ((\x.
      real_mul (real_of_num 8)
      (suminf
      (\n. real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))
    x)) diffl
    real_add
    (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_pow x 4) (real_sub (real_of_num 1) (real_pow x 8))))
    (real_mul (real_of_num 8)
    (real_div (real_pow x 5) (real_sub (real_of_num 1) (real_pow x 8)))))
    x
    ==> ((\x.
    real_mul (real_of_num 8)
    (suminf
    (\n. real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4))))) diffl
    real_mul (real_of_num 8)
    (real_div (real_pow x 3) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n. real_div (real_pow x (8 * n + 1)) (real_of_num (8 * n + 1))))) diffl
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_of_num 1) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    suminf
    (\n.
         real_sub
         (real_sub
          (real_sub
           (real_mul (real_of_num 4)
           (real_mul (sqrt (real_of_num 2))
           (real_div (real_pow x (8 * n + 1))
           (real_of_num (8 * n + 1)))))
          (real_mul (real_of_num 8)
          (real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))))
         (real_mul (real_of_num 4)
         (real_mul (sqrt (real_of_num 2))
         (real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))))
         (real_mul (real_of_num 8)
         (real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))) diffl
    real_div
    (real_sub
    (real_sub
    (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_sub (real_of_num 1) (real_pow x 8)))
    x [56]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "a ==> b ==> c <=> b /\\ a ==> c")])),3,55;
    ((\x.
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n. real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))) diffl
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_pow x 4) (real_sub (real_of_num 1) (real_pow x 8))))
    x /\
    ((\x.
    real_mul (real_of_num 8)
    (suminf
    (\n. real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6))))) diffl
    real_mul (real_of_num 8)
    (real_div (real_pow x 5) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    real_mul (real_of_num 8)
    (suminf
    (\n. real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4))))) diffl
    real_mul (real_of_num 8)
    (real_div (real_pow x 3) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n. real_div (real_pow x (8 * n + 1)) (real_of_num (8 * n + 1))))) diffl
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_of_num 1) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    suminf
    (\n.
         real_sub
         (real_sub
          (real_sub
           (real_mul (real_of_num 4)
           (real_mul (sqrt (real_of_num 2))
           (real_div (real_pow x (8 * n + 1))
           (real_of_num (8 * n + 1)))))
          (real_mul (real_of_num 8)
          (real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))))
         (real_mul (real_of_num 4)
         (real_mul (sqrt (real_of_num 2))
         (real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))))
         (real_mul (real_of_num 8)
         (real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))) diffl
    real_div
    (real_sub
    (real_sub
    (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_sub (real_of_num 1) (real_pow x 8)))
    x [57]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIFF_ADD))),3,56;
    ((\x.
    real_mul (real_of_num 8)
    (suminf
    (\n. real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6))))) diffl
    real_mul (real_of_num 8)
    (real_div (real_pow x 5) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n. real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))) diffl
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_pow x 4) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    real_mul (real_of_num 8)
    (suminf
    (\n. real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4))))) diffl
    real_mul (real_of_num 8)
    (real_div (real_pow x 3) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n. real_div (real_pow x (8 * n + 1)) (real_of_num (8 * n + 1))))) diffl
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_of_num 1) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    suminf
    (\n.
         real_sub
         (real_sub
          (real_sub
           (real_mul (real_of_num 4)
           (real_mul (sqrt (real_of_num 2))
           (real_div (real_pow x (8 * n + 1))
           (real_of_num (8 * n + 1)))))
          (real_mul (real_of_num 8)
          (real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))))
         (real_mul (real_of_num 4)
         (real_mul (sqrt (real_of_num 2))
         (real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))))
         (real_mul (real_of_num 8)
         (real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))) diffl
    real_div
    (real_sub
    (real_sub
    (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_sub (real_of_num 1) (real_pow x 8)))
    x [58]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "a ==> b ==> c <=> b /\\ a ==> c")]),3,57;
    ((\x.
    real_mul (real_of_num 8)
    ((\x.
      suminf
      (\n. real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6))))
    x)) diffl
    real_mul (real_of_num 8)
    (real_div (real_pow x 5) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n. real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))) diffl
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_pow x 4) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    real_mul (real_of_num 8)
    (suminf
    (\n. real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4))))) diffl
    real_mul (real_of_num 8)
    (real_div (real_pow x 3) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n. real_div (real_pow x (8 * n + 1)) (real_of_num (8 * n + 1))))) diffl
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_of_num 1) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    suminf
    (\n.
         real_sub
         (real_sub
          (real_sub
           (real_mul (real_of_num 4)
           (real_mul (sqrt (real_of_num 2))
           (real_div (real_pow x (8 * n + 1))
           (real_of_num (8 * n + 1)))))
          (real_mul (real_of_num 8)
          (real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))))
         (real_mul (real_of_num 4)
         (real_mul (sqrt (real_of_num 2))
         (real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))))
         (real_mul (real_of_num 8)
         (real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))) diffl
    real_div
    (real_sub
    (real_sub
    (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_sub (real_of_num 1) (real_pow x 8)))
    x [59]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [])),3,58;
    ((\x.
    suminf
    (\n. real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))) diffl
    real_div (real_pow x 5) (real_sub (real_of_num 1) (real_pow x 8)))
    x
    ==> ((\x.
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n. real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))) diffl
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_pow x 4) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    real_mul (real_of_num 8)
    (suminf
    (\n. real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4))))) diffl
    real_mul (real_of_num 8)
    (real_div (real_pow x 3) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n. real_div (real_pow x (8 * n + 1)) (real_of_num (8 * n + 1))))) diffl
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_of_num 1) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    suminf
    (\n.
         real_sub
         (real_sub
          (real_sub
           (real_mul (real_of_num 4)
           (real_mul (sqrt (real_of_num 2))
           (real_div (real_pow x (8 * n + 1))
           (real_of_num (8 * n + 1)))))
          (real_mul (real_of_num 8)
          (real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))))
         (real_mul (real_of_num 4)
         (real_mul (sqrt (real_of_num 2))
         (real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))))
         (real_mul (real_of_num 8)
         (real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))) diffl
    real_div
    (real_sub
    (real_sub
    (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_sub (real_of_num 1) (real_pow x 8)))
    x [60]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) ((o) MP_TAC (SPEC (parse_term "&8"))) (MATCH_MP DIFF_CMUL))),3,59;
    (real_lt (real_abs x) (real_of_num 1)
    ==> ((\x.
     suminf
     (\n. real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))) diffl
    real_div (real_pow x 5) (real_sub (real_of_num 1) (real_pow x 8)))
    x)
    ==> ((\x.
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n. real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))) diffl
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_pow x 4) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    real_mul (real_of_num 8)
    (suminf
    (\n. real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4))))) diffl
    real_mul (real_of_num 8)
    (real_div (real_pow x 3) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n. real_div (real_pow x (8 * n + 1)) (real_of_num (8 * n + 1))))) diffl
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_of_num 1) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    suminf
    (\n.
         real_sub
         (real_sub
          (real_sub
           (real_mul (real_of_num 4)
           (real_mul (sqrt (real_of_num 2))
           (real_div (real_pow x (8 * n + 1))
           (real_of_num (8 * n + 1)))))
          (real_mul (real_of_num 8)
          (real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))))
         (real_mul (real_of_num 4)
         (real_mul (sqrt (real_of_num 2))
         (real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))))
         (real_mul (real_of_num 8)
         (real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))) diffl
    real_div
    (real_sub
    (real_sub
    (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_sub (real_of_num 1) (real_pow x 8)))
    x [61] by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,60;
    (~(8 = 0) /\ ~(6 = 0) /\ real_lt (real_abs x) (real_of_num 1)
    ==> ((\x.
     suminf
     (\n. real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))) diffl
    real_div (real_pow x (6 - 1)) (real_sub (real_of_num 1) (real_pow x 8)))
    x)
    ==> ((\x.
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    ((\x.
          suminf
          (\n.
               real_div (real_pow x (8 * n + 5))
               (real_of_num (8 * n + 5))))
    x)) diffl
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_pow x 4) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    real_mul (real_of_num 8)
    (suminf
    (\n. real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4))))) diffl
    real_mul (real_of_num 8)
    (real_div (real_pow x 3) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n. real_div (real_pow x (8 * n + 1)) (real_of_num (8 * n + 1))))) diffl
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_of_num 1) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    suminf
    (\n.
         real_sub
         (real_sub
          (real_sub
           (real_mul (real_of_num 4)
           (real_mul (sqrt (real_of_num 2))
           (real_div (real_pow x (8 * n + 1))
           (real_of_num (8 * n + 1)))))
          (real_mul (real_of_num 8)
          (real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))))
         (real_mul (real_of_num 4)
         (real_mul (sqrt (real_of_num 2))
         (real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))))
         (real_mul (real_of_num 8)
         (real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))) diffl
    real_div
    (real_sub
    (real_sub
    (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_sub (real_of_num 1) (real_pow x 8)))
    x [62]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC NUM_REDUCE_CONV)),3,61;
    ((\x.
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    ((\x.
      suminf
      (\n. real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))
    x)) diffl
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_pow x 4) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    real_mul (real_of_num 8)
    (suminf
    (\n. real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4))))) diffl
    real_mul (real_of_num 8)
    (real_div (real_pow x 3) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n. real_div (real_pow x (8 * n + 1)) (real_of_num (8 * n + 1))))) diffl
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_of_num 1) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    suminf
    (\n.
         real_sub
         (real_sub
          (real_sub
           (real_mul (real_of_num 4)
           (real_mul (sqrt (real_of_num 2))
           (real_div (real_pow x (8 * n + 1))
           (real_of_num (8 * n + 1)))))
          (real_mul (real_of_num 8)
          (real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))))
         (real_mul (real_of_num 4)
         (real_mul (sqrt (real_of_num 2))
         (real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))))
         (real_mul (real_of_num 8)
         (real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))) diffl
    real_div
    (real_sub
    (real_sub
    (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_sub (real_of_num 1) (real_pow x 8)))
    x [63] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPECL [parse_term "8"; parse_term "6"; parse_term "x:real"]
     POLYLOG_DERIVATIVE))),3,62;
    ((\x.
    suminf
    (\n. real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5)))) diffl
    real_div (real_pow x 4) (real_sub (real_of_num 1) (real_pow x 8)))
    x
    ==> ((\x.
    real_mul (real_of_num 8)
    (suminf
    (\n. real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4))))) diffl
    real_mul (real_of_num 8)
    (real_div (real_pow x 3) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n. real_div (real_pow x (8 * n + 1)) (real_of_num (8 * n + 1))))) diffl
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_of_num 1) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    suminf
    (\n.
         real_sub
         (real_sub
          (real_sub
           (real_mul (real_of_num 4)
           (real_mul (sqrt (real_of_num 2))
           (real_div (real_pow x (8 * n + 1))
           (real_of_num (8 * n + 1)))))
          (real_mul (real_of_num 8)
          (real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))))
         (real_mul (real_of_num 4)
         (real_mul (sqrt (real_of_num 2))
         (real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))))
         (real_mul (real_of_num 8)
         (real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))) diffl
    real_div
    (real_sub
    (real_sub
    (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_sub (real_of_num 1) (real_pow x 8)))
    x [64]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (SPEC (parse_term "&4 * sqrt(&2)"))) (MATCH_MP DIFF_CMUL))),3,63;
    (real_lt (real_abs x) (real_of_num 1)
    ==> ((\x.
     suminf
     (\n. real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5)))) diffl
    real_div (real_pow x 4) (real_sub (real_of_num 1) (real_pow x 8)))
    x)
    ==> ((\x.
    real_mul (real_of_num 8)
    (suminf
    (\n. real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4))))) diffl
    real_mul (real_of_num 8)
    (real_div (real_pow x 3) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n. real_div (real_pow x (8 * n + 1)) (real_of_num (8 * n + 1))))) diffl
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_of_num 1) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    suminf
    (\n.
         real_sub
         (real_sub
          (real_sub
           (real_mul (real_of_num 4)
           (real_mul (sqrt (real_of_num 2))
           (real_div (real_pow x (8 * n + 1))
           (real_of_num (8 * n + 1)))))
          (real_mul (real_of_num 8)
          (real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))))
         (real_mul (real_of_num 4)
         (real_mul (sqrt (real_of_num 2))
         (real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))))
         (real_mul (real_of_num 8)
         (real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))) diffl
    real_div
    (real_sub
    (real_sub
    (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_sub (real_of_num 1) (real_pow x 8)))
    x [65] by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,64;
    (~(8 = 0) /\ ~(5 = 0) /\ real_lt (real_abs x) (real_of_num 1)
    ==> ((\x.
     suminf
     (\n. real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5)))) diffl
    real_div (real_pow x (5 - 1)) (real_sub (real_of_num 1) (real_pow x 8)))
    x)
    ==> ((\x.
    real_mul (real_of_num 8)
    ((\x.
          suminf
          (\n.
               real_div (real_pow x (8 * n + 4))
               (real_of_num (8 * n + 4))))
    x)) diffl
    real_mul (real_of_num 8)
    (real_div (real_pow x 3) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n. real_div (real_pow x (8 * n + 1)) (real_of_num (8 * n + 1))))) diffl
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_of_num 1) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    suminf
    (\n.
         real_sub
         (real_sub
          (real_sub
           (real_mul (real_of_num 4)
           (real_mul (sqrt (real_of_num 2))
           (real_div (real_pow x (8 * n + 1))
           (real_of_num (8 * n + 1)))))
          (real_mul (real_of_num 8)
          (real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))))
         (real_mul (real_of_num 4)
         (real_mul (sqrt (real_of_num 2))
         (real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))))
         (real_mul (real_of_num 8)
         (real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))) diffl
    real_div
    (real_sub
    (real_sub
    (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_sub (real_of_num 1) (real_pow x 8)))
    x [66]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC NUM_REDUCE_CONV)),3,65;
    ((\x.
    real_mul (real_of_num 8)
    ((\x.
      suminf
      (\n. real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4))))
    x)) diffl
    real_mul (real_of_num 8)
    (real_div (real_pow x 3) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n. real_div (real_pow x (8 * n + 1)) (real_of_num (8 * n + 1))))) diffl
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_of_num 1) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    suminf
    (\n.
         real_sub
         (real_sub
          (real_sub
           (real_mul (real_of_num 4)
           (real_mul (sqrt (real_of_num 2))
           (real_div (real_pow x (8 * n + 1))
           (real_of_num (8 * n + 1)))))
          (real_mul (real_of_num 8)
          (real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))))
         (real_mul (real_of_num 4)
         (real_mul (sqrt (real_of_num 2))
         (real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))))
         (real_mul (real_of_num 8)
         (real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))) diffl
    real_div
    (real_sub
    (real_sub
    (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_sub (real_of_num 1) (real_pow x 8)))
    x [67] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPECL [parse_term "8"; parse_term "5"; parse_term "x:real"]
     POLYLOG_DERIVATIVE))),3,66;
    ((\x.
    suminf
    (\n. real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))) diffl
    real_div (real_pow x 3) (real_sub (real_of_num 1) (real_pow x 8)))
    x
    ==> ((\x.
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n. real_div (real_pow x (8 * n + 1)) (real_of_num (8 * n + 1))))) diffl
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_of_num 1) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    suminf
    (\n.
         real_sub
         (real_sub
          (real_sub
           (real_mul (real_of_num 4)
           (real_mul (sqrt (real_of_num 2))
           (real_div (real_pow x (8 * n + 1))
           (real_of_num (8 * n + 1)))))
          (real_mul (real_of_num 8)
          (real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))))
         (real_mul (real_of_num 4)
         (real_mul (sqrt (real_of_num 2))
         (real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))))
         (real_mul (real_of_num 8)
         (real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))) diffl
    real_div
    (real_sub
    (real_sub
    (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_sub (real_of_num 1) (real_pow x 8)))
    x [68]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) ((o) MP_TAC (SPEC (parse_term "&8"))) (MATCH_MP DIFF_CMUL))),3,67;
    (real_lt (real_abs x) (real_of_num 1)
    ==> ((\x.
     suminf
     (\n. real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))) diffl
    real_div (real_pow x 3) (real_sub (real_of_num 1) (real_pow x 8)))
    x)
    ==> ((\x.
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (suminf
    (\n. real_div (real_pow x (8 * n + 1)) (real_of_num (8 * n + 1))))) diffl
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_of_num 1) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    suminf
    (\n.
         real_sub
         (real_sub
          (real_sub
           (real_mul (real_of_num 4)
           (real_mul (sqrt (real_of_num 2))
           (real_div (real_pow x (8 * n + 1))
           (real_of_num (8 * n + 1)))))
          (real_mul (real_of_num 8)
          (real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))))
         (real_mul (real_of_num 4)
         (real_mul (sqrt (real_of_num 2))
         (real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))))
         (real_mul (real_of_num 8)
         (real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))) diffl
    real_div
    (real_sub
    (real_sub
    (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_sub (real_of_num 1) (real_pow x 8)))
    x [69] by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,68;
    (~(8 = 0) /\ ~(4 = 0) /\ real_lt (real_abs x) (real_of_num 1)
    ==> ((\x.
     suminf
     (\n. real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))) diffl
    real_div (real_pow x (4 - 1)) (real_sub (real_of_num 1) (real_pow x 8)))
    x)
    ==> ((\x.
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    ((\x.
          suminf
          (\n.
               real_div (real_pow x (8 * n + 1))
               (real_of_num (8 * n + 1))))
    x)) diffl
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_of_num 1) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    suminf
    (\n.
         real_sub
         (real_sub
          (real_sub
           (real_mul (real_of_num 4)
           (real_mul (sqrt (real_of_num 2))
           (real_div (real_pow x (8 * n + 1))
           (real_of_num (8 * n + 1)))))
          (real_mul (real_of_num 8)
          (real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))))
         (real_mul (real_of_num 4)
         (real_mul (sqrt (real_of_num 2))
         (real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))))
         (real_mul (real_of_num 8)
         (real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))) diffl
    real_div
    (real_sub
    (real_sub
    (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_sub (real_of_num 1) (real_pow x 8)))
    x [70]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC NUM_REDUCE_CONV)),3,69;
    ((\x.
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    ((\x.
      suminf
      (\n. real_div (real_pow x (8 * n + 1)) (real_of_num (8 * n + 1))))
    x)) diffl
    real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_div (real_of_num 1) (real_sub (real_of_num 1) (real_pow x 8))))
    x
    ==> ((\x.
    suminf
    (\n.
         real_sub
         (real_sub
          (real_sub
           (real_mul (real_of_num 4)
           (real_mul (sqrt (real_of_num 2))
           (real_div (real_pow x (8 * n + 1))
           (real_of_num (8 * n + 1)))))
          (real_mul (real_of_num 8)
          (real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))))
         (real_mul (real_of_num 4)
         (real_mul (sqrt (real_of_num 2))
         (real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))))
         (real_mul (real_of_num 8)
         (real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))) diffl
    real_div
    (real_sub
    (real_sub
    (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_sub (real_of_num 1) (real_pow x 8)))
    x [71] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPECL [parse_term "8"; parse_term "4"; parse_term "x:real"]
     POLYLOG_DERIVATIVE))),3,70;
    ((\x.
    suminf
    (\n. real_div (real_pow x (8 * n + 1)) (real_of_num (8 * n + 1)))) diffl
    real_div (real_of_num 1) (real_sub (real_of_num 1) (real_pow x 8)))
    x
    ==> ((\x.
    suminf
    (\n.
         real_sub
         (real_sub
          (real_sub
           (real_mul (real_of_num 4)
           (real_mul (sqrt (real_of_num 2))
           (real_div (real_pow x (8 * n + 1))
           (real_of_num (8 * n + 1)))))
          (real_mul (real_of_num 8)
          (real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))))
         (real_mul (real_of_num 4)
         (real_mul (sqrt (real_of_num 2))
         (real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))))
         (real_mul (real_of_num 8)
         (real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))) diffl
    real_div
    (real_sub
    (real_sub
    (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_sub (real_of_num 1) (real_pow x 8)))
    x [72]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (SPEC (parse_term "&4 * sqrt(&2)"))) (MATCH_MP DIFF_CMUL))),3,71;
    (real_lt (real_abs x) (real_of_num 1)
    ==> ((\x.
     suminf
     (\n. real_div (real_pow x (8 * n + 1)) (real_of_num (8 * n + 1)))) diffl
    real_div (real_pow x 0) (real_sub (real_of_num 1) (real_pow x 8)))
    x)
    ==> ((\x.
    suminf
    (\n.
         real_sub
         (real_sub
          (real_sub
           (real_mul (real_of_num 4)
           (real_mul (sqrt (real_of_num 2))
           (real_div (real_pow x (8 * n + 1))
           (real_of_num (8 * n + 1)))))
          (real_mul (real_of_num 8)
          (real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))))
         (real_mul (real_of_num 4)
         (real_mul (sqrt (real_of_num 2))
         (real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))))
         (real_mul (real_of_num 8)
         (real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))) diffl
    real_div
    (real_sub
    (real_sub
    (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_sub (real_of_num 1) (real_pow x 8)))
    x [73] by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [real_pow]),3,72;
    (~(8 = 0) /\ ~(1 = 0) /\ real_lt (real_abs x) (real_of_num 1)
    ==> ((\x.
     suminf
     (\n. real_div (real_pow x (8 * n + 1)) (real_of_num (8 * n + 1)))) diffl
    real_div (real_pow x (1 - 1)) (real_sub (real_of_num 1) (real_pow x 8)))
    x)
    ==> ((\x.
    suminf
    (\n.
         real_sub
         (real_sub
          (real_sub
           (real_mul (real_of_num 4)
           (real_mul (sqrt (real_of_num 2))
           (real_div (real_pow x (8 * n + 1))
           (real_of_num (8 * n + 1)))))
          (real_mul (real_of_num 8)
          (real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))))
         (real_mul (real_of_num 4)
         (real_mul (sqrt (real_of_num 2))
         (real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))))
         (real_mul (real_of_num 8)
         (real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6)))))) diffl
    real_div
    (real_sub
    (real_sub
    (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_mul (real_of_num 8) (real_pow x 3)))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
    (real_mul (real_of_num 8) (real_pow x 5)))
    (real_sub (real_of_num 1) (real_pow x 8)))
    x [74] by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC NUM_REDUCE_CONV),3,73;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPECL [parse_term "8"; parse_term "1"; parse_term "x:real"]
     POLYLOG_DERIVATIVE)),3,74;
  (!x.
       real_lt (real_abs x) (real_of_num 1)
       ==> ((\x.
                 suminf
                 (\n.
                      real_sub
                      (real_sub
                       (real_sub
                        (real_mul (real_of_num 4)
                        (real_mul (sqrt (real_of_num 2))
                        (real_div (real_pow x (8 * n + 1))
                        (real_of_num (8 * n + 1)))))
                       (real_mul (real_of_num 8)
                       (real_div (real_pow x (8 * n + 4))
                       (real_of_num (8 * n + 4)))))
                      (real_mul (real_of_num 4)
                      (real_mul (sqrt (real_of_num 2))
                      (real_div (real_pow x (8 * n + 5))
                      (real_of_num (8 * n + 5))))))
                      (real_mul (real_of_num 8)
                      (real_div (real_pow x (8 * n + 6))
                      (real_of_num (8 * n + 6)))))) diffl
            real_div
            (real_sub
             (real_sub
              (real_sub
               (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
              (real_mul (real_of_num 8) (real_pow x 3)))
             (real_mul (real_of_num 4)
             (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
            (real_mul (real_of_num 8) (real_pow x 5)))
            (real_sub (real_of_num 1) (real_pow x 8)))
           x)
  ==> (\n.
           real_mul (real_inv (real_pow (real_of_num 16) n))
           (real_sub
            (real_sub
             (real_sub
              (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
             (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
            (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
           (real_div (real_of_num 1) (real_of_num (8 * n + 6))))) sums
      pi [75]
  proof
    assume !x.
               real_lt (real_abs x) (real_of_num 1)
               ==> ((\x.
                         suminf
                         (\n.
                              real_sub
                              (real_sub
                               (real_sub
                                (real_mul (real_of_num 4)
                                (real_mul (sqrt (real_of_num 2))
                                (real_div (real_pow x (8 * n + 1))
                                (real_of_num (8 * n + 1)))))
                               (real_mul (real_of_num 8)
                               (real_div (real_pow x (8 * n + 4))
                               (real_of_num (8 * n + 4)))))
                              (real_mul (real_of_num 4)
                              (real_mul (sqrt (real_of_num 2))
                              (real_div (real_pow x (8 * n + 5))
                              (real_of_num (8 * n + 5))))))
                              (real_mul (real_of_num 8)
                              (real_div (real_pow x (8 * n + 6))
                              (real_of_num (8 * n + 6)))))) diffl
                    real_div
                    (real_sub
                     (real_sub
                      (real_sub
                       (real_mul (real_of_num 4)
                       (sqrt (real_of_num 2)))
                      (real_mul (real_of_num 8) (real_pow x 3)))
                     (real_mul (real_of_num 4)
                     (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
                    (real_mul (real_of_num 8) (real_pow x 5)))
                    (real_sub (real_of_num 1) (real_pow x 8)))
                   x [76];
    !x.
    real_le (real_of_num 0) x /\ real_le x (real_inv (sqrt (real_of_num 2)))
    ==> ((\x.
        real_sub
        (suminf
        (\n.
             real_sub
             (real_sub
              (real_sub
               (real_mul (real_of_num 4)
               (real_mul (sqrt (real_of_num 2))
               (real_div (real_pow x (8 * n + 1))
               (real_of_num (8 * n + 1)))))
              (real_mul (real_of_num 8)
              (real_div (real_pow x (8 * n + 4))
              (real_of_num (8 * n + 4)))))
             (real_mul (real_of_num 4)
             (real_mul (sqrt (real_of_num 2))
             (real_div (real_pow x (8 * n + 5))
             (real_of_num (8 * n + 5))))))
             (real_mul (real_of_num 8)
             (real_div (real_pow x (8 * n + 6))
             (real_of_num (8 * n + 6))))))
        (real_add (ln (real_pow (real_sub x (real_of_num 1)) 2))
        (real_add (ln (real_pow (real_add x (real_of_num 1)) 2))
        (real_add
         (ln
         (real_div
          (real_add (real_pow x 2)
          (real_add (real_mul x (sqrt (real_of_num 2)))
          (real_of_num 1)))
         (real_add
          (real_sub (real_pow x 2) (real_mul x (sqrt (real_of_num 2))))
         (real_of_num 1))))
        (real_add
         (real_mul (real_of_num 2)
         (atn
         (real_add (real_mul x (sqrt (real_of_num 2))) (real_of_num 1))))
        (real_add
         (real_mul (real_of_num 2)
         (atn
         (real_sub (real_mul x (sqrt (real_of_num 2))) (real_of_num 1))))
        (real_sub (real_mul (real_of_num 2) (atn (real_pow x 2)))
        (ln (real_add (real_pow x 4) (real_of_num 1)))))))))) diffl
    (real_of_num 0))
    x [77]
    proof
      let x be real;
      real_le x (real_inv (sqrt (real_of_num 2)))
      ==> real_le (real_of_num 0) x
      ==> ((\x.
                real_sub
                (suminf
                (\n.
                     real_sub
                     (real_sub
                      (real_sub
                       (real_mul (real_of_num 4)
                       (real_mul (sqrt (real_of_num 2))
                       (real_div (real_pow x (8 * n + 1))
                       (real_of_num (8 * n + 1)))))
                      (real_mul (real_of_num 8)
                      (real_div (real_pow x (8 * n + 4))
                      (real_of_num (8 * n + 4)))))
                     (real_mul (real_of_num 4)
                     (real_mul (sqrt (real_of_num 2))
                     (real_div (real_pow x (8 * n + 5))
                     (real_of_num (8 * n + 5))))))
                     (real_mul (real_of_num 8)
                     (real_div (real_pow x (8 * n + 6))
                     (real_of_num (8 * n + 6))))))
                (real_add
                 (ln (real_pow (real_sub x (real_of_num 1)) 2))
                (real_add
                 (ln (real_pow (real_add x (real_of_num 1)) 2))
                (real_add
                 (ln
                 (real_div
                  (real_add (real_pow x 2)
                  (real_add (real_mul x (sqrt (real_of_num 2)))
                  (real_of_num 1)))
                 (real_add
                  (real_sub (real_pow x 2)
                  (real_mul x (sqrt (real_of_num 2))))
                 (real_of_num 1))))
                (real_add
                 (real_mul (real_of_num 2)
                 (atn
                 (real_add (real_mul x (sqrt (real_of_num 2)))
                 (real_of_num 1))))
                (real_add
                 (real_mul (real_of_num 2)
                 (atn
                 (real_sub (real_mul x (sqrt (real_of_num 2)))
                 (real_of_num 1))))
                (real_sub
                 (real_mul (real_of_num 2) (atn (real_pow x 2)))
                (ln (real_add (real_pow x 4) (real_of_num 1)))))))))) diffl
           (real_of_num 0))
          x [78]
      proof
        assume real_le x (real_inv (sqrt (real_of_num 2))) [79];
        assume real_le (real_of_num 0) x [80];
        real_lt (real_of_num 1)
        (real_div (real_of_num 5) (real_of_num 4)) [81]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC REAL_RAT_REDUCE_CONV),76,80,79;
        real_lt (real_of_num 1)
        (sqrt (real_pow (real_div (real_of_num 5) (real_of_num 4)) 2)) [82]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [POW_2_SQRT; REAL_LE_DIV; REAL_POS]),76,80,79,81;
        real_le (real_pow (real_div (real_of_num 5) (real_of_num 4)) 2)
        (real_of_num 2) [83]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC REAL_RAT_REDUCE_CONV),76,80,79;
        real_le
        (sqrt (real_pow (real_div (real_of_num 5) (real_of_num 4)) 2))
        (sqrt (real_of_num 2)) [84]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SQRT_MONO_LE),76,80,79,83;
        real_lt (real_of_num 1)
        (sqrt (real_pow (real_div (real_of_num 5) (real_of_num 4)) 2)) /\
        real_le
        (sqrt (real_pow (real_div (real_of_num 5) (real_of_num 4)) 2))
        (sqrt (real_of_num 2)) [85]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),76,80,79,82,84;
        ?y.
            real_lt (real_of_num 1) y /\
            real_le y (sqrt (real_of_num 2)) [86]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "sqrt((&5 / &4) pow 2)")),76,80,79,85;
        real_lt (real_of_num 1) (sqrt (real_of_num 2)) [87]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LTE_TRANS),76,80,79,86;
        real_lt (real_of_num 0) (real_of_num 1) /\
        real_lt (real_of_num 1) (sqrt (real_of_num 2)) [88]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_LT_01]),76,80,79,87;
        real_lt (real_inv (sqrt (real_of_num 2)))
        (real_inv (real_of_num 1)) [89]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_INV2),76,80,79,88;
        real_lt (real_inv (sqrt (real_of_num 2))) (real_of_num 1) [90]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBST1_TAC (SYM (REAL_RAT_REDUCE_CONV (parse_term "inv(&1)")))),76,80,79,89;
        real_le (real_of_num 0) x /\
        real_le x (real_inv (sqrt (real_of_num 2))) /\
        real_lt (real_inv (sqrt (real_of_num 2))) (real_of_num 1) [91]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),76,80,79,90;
        ?a.
            real_le (real_of_num 0) x /\
            real_le x a /\
            real_lt a (real_of_num 1) [92]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "inv(sqrt(&2))")),76,80,79,91;
        real_lt (real_abs x) (real_of_num 1) [93]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term "!a. &0 <= x /\\ x <= a /\\ a < &1 ==> abs(x) < &1"))),76,80,79,92;
        ((\x.
              real_sub
              ((\x.
                    suminf
                    (\n.
                         real_sub
                         (real_sub
                          (real_sub
                           (real_mul (real_of_num 4)
                           (real_mul (sqrt (real_of_num 2))
                           (real_div (real_pow x (8 * n + 1))
                           (real_of_num (8 * n + 1)))))
                          (real_mul (real_of_num 8)
                          (real_div (real_pow x (8 * n + 4))
                          (real_of_num (8 * n + 4)))))
                         (real_mul (real_of_num 4)
                         (real_mul (sqrt (real_of_num 2))
                         (real_div (real_pow x (8 * n + 5))
                         (real_of_num (8 * n + 5))))))
                         (real_mul (real_of_num 8)
                         (real_div (real_pow x (8 * n + 6))
                         (real_of_num (8 * n + 6))))))
              x)
              ((\x.
                    real_add
                    (ln (real_pow (real_sub x (real_of_num 1)) 2))
                    (real_add
                     (ln (real_pow (real_add x (real_of_num 1)) 2))
                    (real_add
                     (ln
                     (real_div
                      (real_add (real_pow x 2)
                      (real_add (real_mul x (sqrt (real_of_num 2)))
                      (real_of_num 1)))
                     (real_add
                      (real_sub (real_pow x 2)
                      (real_mul x (sqrt (real_of_num 2))))
                     (real_of_num 1))))
                    (real_add
                     (real_mul (real_of_num 2)
                     (atn
                     (real_add (real_mul x (sqrt (real_of_num 2)))
                     (real_of_num 1))))
                    (real_add
                     (real_mul (real_of_num 2)
                     (atn
                     (real_sub (real_mul x (sqrt (real_of_num 2)))
                     (real_of_num 1))))
                    (real_sub
                     (real_mul (real_of_num 2) (atn (real_pow x 2)))
                    (ln (real_add (real_pow x 4) (real_of_num 1)))))))))
              x)) diffl
         real_sub
         (real_div
          (real_sub
           (real_sub
            (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
            (real_mul (real_of_num 8) (real_pow x 3)))
           (real_mul (real_of_num 4)
           (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
          (real_mul (real_of_num 8) (real_pow x 5)))
         (real_sub (real_of_num 1) (real_pow x 8)))
         (real_div
          (real_sub
           (real_sub
            (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
            (real_mul (real_of_num 8) (real_pow x 3)))
           (real_mul (real_of_num 4)
           (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
          (real_mul (real_of_num 8) (real_pow x 5)))
         (real_sub (real_of_num 1) (real_pow x 8))))
        x
        ==> ((\x.
                  real_sub
                  (suminf
                  (\n.
                       real_sub
                       (real_sub
                        (real_sub
                         (real_mul (real_of_num 4)
                         (real_mul (sqrt (real_of_num 2))
                         (real_div (real_pow x (8 * n + 1))
                         (real_of_num (8 * n + 1)))))
                        (real_mul (real_of_num 8)
                        (real_div (real_pow x (8 * n + 4))
                        (real_of_num (8 * n + 4)))))
                       (real_mul (real_of_num 4)
                       (real_mul (sqrt (real_of_num 2))
                       (real_div (real_pow x (8 * n + 5))
                       (real_of_num (8 * n + 5))))))
                       (real_mul (real_of_num 8)
                       (real_div (real_pow x (8 * n + 6))
                       (real_of_num (8 * n + 6))))))
                  (real_add
                   (ln (real_pow (real_sub x (real_of_num 1)) 2))
                  (real_add
                   (ln (real_pow (real_add x (real_of_num 1)) 2))
                  (real_add
                   (ln
                   (real_div
                    (real_add (real_pow x 2)
                    (real_add (real_mul x (sqrt (real_of_num 2)))
                    (real_of_num 1)))
                   (real_add
                    (real_sub (real_pow x 2)
                    (real_mul x (sqrt (real_of_num 2))))
                   (real_of_num 1))))
                  (real_add
                   (real_mul (real_of_num 2)
                   (atn
                   (real_add (real_mul x (sqrt (real_of_num 2)))
                   (real_of_num 1))))
                  (real_add
                   (real_mul (real_of_num 2)
                   (atn
                   (real_sub (real_mul x (sqrt (real_of_num 2)))
                   (real_of_num 1))))
                  (real_sub
                   (real_mul (real_of_num 2) (atn (real_pow x 2)))
                  (ln (real_add (real_pow x 4) (real_of_num 1)))))))))) diffl
             (real_of_num 0))
            x [94]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [REAL_SUB_REFL])),76,80,79;
        ((\x.
              suminf
              (\n.
                   real_sub
                   (real_sub
                    (real_sub
                     (real_mul (real_of_num 4)
                     (real_mul (sqrt (real_of_num 2))
                     (real_div (real_pow x (8 * n + 1))
                     (real_of_num (8 * n + 1)))))
                    (real_mul (real_of_num 8)
                    (real_div (real_pow x (8 * n + 4))
                    (real_of_num (8 * n + 4)))))
                   (real_mul (real_of_num 4)
                   (real_mul (sqrt (real_of_num 2))
                   (real_div (real_pow x (8 * n + 5))
                   (real_of_num (8 * n + 5))))))
                   (real_mul (real_of_num 8)
                   (real_div (real_pow x (8 * n + 6))
                   (real_of_num (8 * n + 6)))))) diffl
         real_div
         (real_sub
          (real_sub
           (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
           (real_mul (real_of_num 8) (real_pow x 3)))
          (real_mul (real_of_num 4)
          (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
         (real_mul (real_of_num 8) (real_pow x 5)))
         (real_sub (real_of_num 1) (real_pow x 8)))
        x /\
        ((\x.
              real_add (ln (real_pow (real_sub x (real_of_num 1)) 2))
              (real_add (ln (real_pow (real_add x (real_of_num 1)) 2))
              (real_add
               (ln
               (real_div
                (real_add (real_pow x 2)
                (real_add (real_mul x (sqrt (real_of_num 2)))
                (real_of_num 1)))
               (real_add
                (real_sub (real_pow x 2)
                (real_mul x (sqrt (real_of_num 2))))
               (real_of_num 1))))
              (real_add
               (real_mul (real_of_num 2)
               (atn
               (real_add (real_mul x (sqrt (real_of_num 2)))
               (real_of_num 1))))
              (real_add
               (real_mul (real_of_num 2)
               (atn
               (real_sub (real_mul x (sqrt (real_of_num 2)))
               (real_of_num 1))))
              (real_sub (real_mul (real_of_num 2) (atn (real_pow x 2)))
              (ln (real_add (real_pow x 4) (real_of_num 1))))))))) diffl
         real_div
         (real_sub
          (real_sub
           (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
           (real_mul (real_of_num 8) (real_pow x 3)))
          (real_mul (real_of_num 4)
          (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
         (real_mul (real_of_num 8) (real_pow x 5)))
         (real_sub (real_of_num 1) (real_pow x 8)))
        x
        ==> ((\x.
                  real_sub
                  (suminf
                  (\n.
                       real_sub
                       (real_sub
                        (real_sub
                         (real_mul (real_of_num 4)
                         (real_mul (sqrt (real_of_num 2))
                         (real_div (real_pow x (8 * n + 1))
                         (real_of_num (8 * n + 1)))))
                        (real_mul (real_of_num 8)
                        (real_div (real_pow x (8 * n + 4))
                        (real_of_num (8 * n + 4)))))
                       (real_mul (real_of_num 4)
                       (real_mul (sqrt (real_of_num 2))
                       (real_div (real_pow x (8 * n + 5))
                       (real_of_num (8 * n + 5))))))
                       (real_mul (real_of_num 8)
                       (real_div (real_pow x (8 * n + 6))
                       (real_of_num (8 * n + 6))))))
                  (real_add
                   (ln (real_pow (real_sub x (real_of_num 1)) 2))
                  (real_add
                   (ln (real_pow (real_add x (real_of_num 1)) 2))
                  (real_add
                   (ln
                   (real_div
                    (real_add (real_pow x 2)
                    (real_add (real_mul x (sqrt (real_of_num 2)))
                    (real_of_num 1)))
                   (real_add
                    (real_sub (real_pow x 2)
                    (real_mul x (sqrt (real_of_num 2))))
                   (real_of_num 1))))
                  (real_add
                   (real_mul (real_of_num 2)
                   (atn
                   (real_add (real_mul x (sqrt (real_of_num 2)))
                   (real_of_num 1))))
                  (real_add
                   (real_mul (real_of_num 2)
                   (atn
                   (real_sub (real_mul x (sqrt (real_of_num 2)))
                   (real_of_num 1))))
                  (real_sub
                   (real_mul (real_of_num 2) (atn (real_pow x 2)))
                  (ln (real_add (real_pow x 4) (real_of_num 1)))))))))) diffl
             (real_of_num 0))
            x [95]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIFF_SUB))),76,80,79,94;
        ((\x.
              suminf
              (\n.
                   real_sub
                   (real_sub
                    (real_sub
                     (real_mul (real_of_num 4)
                     (real_mul (sqrt (real_of_num 2))
                     (real_div (real_pow x (8 * n + 1))
                     (real_of_num (8 * n + 1)))))
                    (real_mul (real_of_num 8)
                    (real_div (real_pow x (8 * n + 4))
                    (real_of_num (8 * n + 4)))))
                   (real_mul (real_of_num 4)
                   (real_mul (sqrt (real_of_num 2))
                   (real_div (real_pow x (8 * n + 5))
                   (real_of_num (8 * n + 5))))))
                   (real_mul (real_of_num 8)
                   (real_div (real_pow x (8 * n + 6))
                   (real_of_num (8 * n + 6)))))) diffl
         real_div
         (real_sub
          (real_sub
           (real_sub (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
           (real_mul (real_of_num 8) (real_pow x 3)))
          (real_mul (real_of_num 4)
          (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
         (real_mul (real_of_num 8) (real_pow x 5)))
         (real_sub (real_of_num 1) (real_pow x 8)))
        x
        ==> ((\x.
                  real_add
                  (ln (real_pow (real_sub x (real_of_num 1)) 2))
                  (real_add
                   (ln (real_pow (real_add x (real_of_num 1)) 2))
                  (real_add
                   (ln
                   (real_div
                    (real_add (real_pow x 2)
                    (real_add (real_mul x (sqrt (real_of_num 2)))
                    (real_of_num 1)))
                   (real_add
                    (real_sub (real_pow x 2)
                    (real_mul x (sqrt (real_of_num 2))))
                   (real_of_num 1))))
                  (real_add
                   (real_mul (real_of_num 2)
                   (atn
                   (real_add (real_mul x (sqrt (real_of_num 2)))
                   (real_of_num 1))))
                  (real_add
                   (real_mul (real_of_num 2)
                   (atn
                   (real_sub (real_mul x (sqrt (real_of_num 2)))
                   (real_of_num 1))))
                  (real_sub
                   (real_mul (real_of_num 2) (atn (real_pow x 2)))
                  (ln (real_add (real_pow x 4) (real_of_num 1))))))))) diffl
             real_div
             (real_sub
              (real_sub
               (real_sub
                (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
               (real_mul (real_of_num 8) (real_pow x 3)))
              (real_mul (real_of_num 4)
              (real_mul (sqrt (real_of_num 2)) (real_pow x 4))))
             (real_mul (real_of_num 8) (real_pow x 5)))
             (real_sub (real_of_num 1) (real_pow x 8)))
            x
        ==> ((\x.
                  real_sub
                  (suminf
                  (\n.
                       real_sub
                       (real_sub
                        (real_sub
                         (real_mul (real_of_num 4)
                         (real_mul (sqrt (real_of_num 2))
                         (real_div (real_pow x (8 * n + 1))
                         (real_of_num (8 * n + 1)))))
                        (real_mul (real_of_num 8)
                        (real_div (real_pow x (8 * n + 4))
                        (real_of_num (8 * n + 4)))))
                       (real_mul (real_of_num 4)
                       (real_mul (sqrt (real_of_num 2))
                       (real_div (real_pow x (8 * n + 5))
                       (real_of_num (8 * n + 5))))))
                       (real_mul (real_of_num 8)
                       (real_div (real_pow x (8 * n + 6))
                       (real_of_num (8 * n + 6))))))
                  (real_add
                   (ln (real_pow (real_sub x (real_of_num 1)) 2))
                  (real_add
                   (ln (real_pow (real_add x (real_of_num 1)) 2))
                  (real_add
                   (ln
                   (real_div
                    (real_add (real_pow x 2)
                    (real_add (real_mul x (sqrt (real_of_num 2)))
                    (real_of_num 1)))
                   (real_add
                    (real_sub (real_pow x 2)
                    (real_mul x (sqrt (real_of_num 2))))
                   (real_of_num 1))))
                  (real_add
                   (real_mul (real_of_num 2)
                   (atn
                   (real_add (real_mul x (sqrt (real_of_num 2)))
                   (real_of_num 1))))
                  (real_add
                   (real_mul (real_of_num 2)
                   (atn
                   (real_sub (real_mul x (sqrt (real_of_num 2)))
                   (real_of_num 1))))
                  (real_sub
                   (real_mul (real_of_num 2) (atn (real_pow x 2)))
                  (ln (real_add (real_pow x 4) (real_of_num 1)))))))))) diffl
             (real_of_num 0))
            x [96]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [IMP_IMP]),76,80,79,95;
        real_lt (real_abs x) (real_of_num 1)
        ==> ((\x.
                  real_sub
                  (suminf
                  (\n.
                       real_sub
                       (real_sub
                        (real_sub
                         (real_mul (real_of_num 4)
                         (real_mul (sqrt (real_of_num 2))
                         (real_div (real_pow x (8 * n + 1))
                         (real_of_num (8 * n + 1)))))
                        (real_mul (real_of_num 8)
                        (real_div (real_pow x (8 * n + 4))
                        (real_of_num (8 * n + 4)))))
                       (real_mul (real_of_num 4)
                       (real_mul (sqrt (real_of_num 2))
                       (real_div (real_pow x (8 * n + 5))
                       (real_of_num (8 * n + 5))))))
                       (real_mul (real_of_num 8)
                       (real_div (real_pow x (8 * n + 6))
                       (real_of_num (8 * n + 6))))))
                  (real_add
                   (ln (real_pow (real_sub x (real_of_num 1)) 2))
                  (real_add
                   (ln (real_pow (real_add x (real_of_num 1)) 2))
                  (real_add
                   (ln
                   (real_div
                    (real_add (real_pow x 2)
                    (real_add (real_mul x (sqrt (real_of_num 2)))
                    (real_of_num 1)))
                   (real_add
                    (real_sub (real_pow x 2)
                    (real_mul x (sqrt (real_of_num 2))))
                   (real_of_num 1))))
                  (real_add
                   (real_mul (real_of_num 2)
                   (atn
                   (real_add (real_mul x (sqrt (real_of_num 2)))
                   (real_of_num 1))))
                  (real_add
                   (real_mul (real_of_num 2)
                   (atn
                   (real_sub (real_mul x (sqrt (real_of_num 2)))
                   (real_of_num 1))))
                  (real_sub
                   (real_mul (real_of_num 2) (atn (real_pow x 2)))
                  (ln (real_add (real_pow x 4) (real_of_num 1)))))))))) diffl
             (real_of_num 0))
            x [97]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     then_ (MP_TAC (MATCH_MP MAGIC_DERIVATIVE th)) (ANTE_RES_THEN MP_TAC th))),76,80,79,96;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "abs(x) < &1") MP_TAC),76,80,79,93,97;
    qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),76,78;
    real_lt (real_of_num 0) (real_inv (sqrt (real_of_num 2))) /\
    (!x.
    real_le (real_of_num 0) x /\ real_le x (real_inv (sqrt (real_of_num 2)))
    ==> ((\x.
         real_sub
         (suminf
         (\n.
              real_sub
              (real_sub
               (real_sub
                (real_mul (real_of_num 4)
                (real_mul (sqrt (real_of_num 2))
                (real_div (real_pow x (8 * n + 1))
                (real_of_num (8 * n + 1)))))
               (real_mul (real_of_num 8)
               (real_div (real_pow x (8 * n + 4))
               (real_of_num (8 * n + 4)))))
              (real_mul (real_of_num 4)
              (real_mul (sqrt (real_of_num 2))
              (real_div (real_pow x (8 * n + 5))
              (real_of_num (8 * n + 5))))))
              (real_mul (real_of_num 8)
              (real_div (real_pow x (8 * n + 6))
              (real_of_num (8 * n + 6))))))
         (real_add (ln (real_pow (real_sub x (real_of_num 1)) 2))
         (real_add (ln (real_pow (real_add x (real_of_num 1)) 2))
         (real_add
          (ln
          (real_div
           (real_add (real_pow x 2)
           (real_add (real_mul x (sqrt (real_of_num 2)))
           (real_of_num 1)))
          (real_add
           (real_sub (real_pow x 2)
           (real_mul x (sqrt (real_of_num 2))))
          (real_of_num 1))))
         (real_add
          (real_mul (real_of_num 2)
          (atn
          (real_add (real_mul x (sqrt (real_of_num 2)))
          (real_of_num 1))))
         (real_add
          (real_mul (real_of_num 2)
          (atn
          (real_sub (real_mul x (sqrt (real_of_num 2)))
          (real_of_num 1))))
         (real_sub (real_mul (real_of_num 2) (atn (real_pow x 2)))
         (ln (real_add (real_pow x 4) (real_of_num 1)))))))))) diffl
    (real_of_num 0))
    x) [98]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [SQRT_POS_LT; REAL_LT_INV_EQ; REAL_OF_NUM_LT; ARITH]),76,77;
    ((!m. 0 <= m ==> (\n. (real_of_num 0)) m = (real_of_num 0))
    ==> (\n. (real_of_num 0)) sums psum (0,0) (\n. (real_of_num 0)))
    ==> (\n. (real_of_num 0)) sums (real_of_num 0) [99]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [sum])),76;
    (\n. (real_of_num 0)) sums (real_of_num 0) [100]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPECL [parse_term "\\n:num. &0"; parse_term "0"] SER_0)),76,99;
    suminf (\n. (real_of_num 0)) = (real_of_num 0) [101]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (GSYM SUM_UNIQ)),76,100;
    real_pow (real_inv (sqrt (real_of_num 2))) 4 =
    real_pow (real_pow (real_inv (sqrt (real_of_num 2))) 2) 2 [102]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [REAL_POW_POW; ARITH]),76;
    real_pow (sqrt (real_of_num 2)) 2 = (real_of_num 2) [103]
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [SQRT_POW_2; REAL_POS]),76;
    real_inv (real_pow (sqrt (real_of_num 2)) 2) = real_inv (real_of_num 2) [104]
      by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),76,103;
    real_pow (real_inv (sqrt (real_of_num 2))) 2 =
    real_div (real_of_num 1) (real_of_num 2) [105]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_POW_INV; real_div; REAL_MUL_LID]),76,104;
    !other.
    real_add
    (ln
    (real_pow (real_sub (real_inv (sqrt (real_of_num 2))) (real_of_num 1)) 2))
    (real_add
    (ln
    (real_pow (real_add (real_inv (sqrt (real_of_num 2))) (real_of_num 1))
    2))
    other) =
    real_add (ln (real_div (real_of_num 1) (real_of_num 4))) other [106]
    proof
      let other be real;
      real_le (real_inv (real_of_num 2))
      (real_pow (real_div (real_of_num 4) (real_of_num 5)) 2) [107]
        by MIZ3_HOL_CONTEXT [""] (CONV_TAC REAL_RAT_REDUCE_CONV),76;
      real_le (sqrt (real_inv (real_of_num 2)))
      (sqrt (real_pow (real_div (real_of_num 4) (real_of_num 5)) 2)) [108]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SQRT_MONO_LE),76,107;
      real_le (real_inv (sqrt (real_of_num 2)))
      (sqrt (real_pow (real_div (real_of_num 4) (real_of_num 5)) 2)) [109]
        by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [GSYM SQRT_INV; REAL_POS]),76,108;
      real_lt (real_div (real_of_num 4) (real_of_num 5))
      (real_of_num 1) [110]
        by MIZ3_HOL_CONTEXT [""] (CONV_TAC REAL_RAT_REDUCE_CONV),76;
      real_lt
      (sqrt (real_pow (real_div (real_of_num 4) (real_of_num 5)) 2))
      (real_of_num 1) [111]
        by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [POW_2_SQRT; REAL_LE_DIV; REAL_POS]),76,110;
      real_le (real_inv (sqrt (real_of_num 2)))
      (sqrt (real_pow (real_div (real_of_num 4) (real_of_num 5)) 2)) /\
      real_lt
      (sqrt (real_pow (real_div (real_of_num 4) (real_of_num 5)) 2))
      (real_of_num 1) [112]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),76,109,111;
      ?y.
          real_le (real_inv (sqrt (real_of_num 2))) y /\
          real_lt y (real_of_num 1) [113]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "sqrt((&4 / &5) pow 2)")),76,112;
      real_lt (real_inv (sqrt (real_of_num 2))) (real_of_num 1) [114]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_LET_TRANS),76,113;
      real_lt (real_of_num 0) (real_inv (sqrt (real_of_num 2))) /\
      real_lt (real_inv (sqrt (real_of_num 2))) (real_of_num 1) [115]
        by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [REAL_LT_INV_EQ; SQRT_POS_LT; REAL_OF_NUM_LT; ARITH]),76,114;
      ~(real_sub (real_inv (sqrt (real_of_num 2))) (real_of_num 1) =
        (real_of_num 0)) /\
      ~(real_add (real_inv (sqrt (real_of_num 2))) (real_of_num 1) =
        (real_of_num 0)) [116]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term "&0 < x /\\ x < &1 ==> ~(x - &1 = &0) /\\ ~(x + &1 = &0)"))),76,115;
      (real_le (real_of_num 0)
       (real_pow
        (real_sub (real_inv (sqrt (real_of_num 2))) (real_of_num 1))
       2) /\
       ~(real_pow
         (real_sub (real_inv (sqrt (real_of_num 2))) (real_of_num 1))
         2 =
         (real_of_num 0))) /\
      real_le (real_of_num 0)
      (real_pow
       (real_add (real_inv (sqrt (real_of_num 2))) (real_of_num 1))
      2) /\
      ~(real_pow
        (real_add (real_inv (sqrt (real_of_num 2))) (real_of_num 1))
        2 =
        (real_of_num 0)) [117]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_POW_2; REAL_LE_SQUARE; REAL_ENTIRE]),76,116;
      real_lt (real_of_num 0)
      (real_pow
       (real_sub (real_inv (sqrt (real_of_num 2))) (real_of_num 1))
      2) /\
      real_lt (real_of_num 0)
      (real_pow
       (real_add (real_inv (sqrt (real_of_num 2))) (real_of_num 1))
      2) [118]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "&0 < x <=> &0 <= x /\\ ~(x = &0)")]),76,117;
      ln
      (real_pow
       (real_sub (real_div (real_of_num 1) (real_of_num 2))
       (real_of_num 1))
      2) =
      ln (real_div (real_of_num 1) (real_of_num 4)) [119]
        by MIZ3_HOL_CONTEXT [""] (CONV_TAC REAL_RAT_REDUCE_CONV),76;
      ln
      (real_pow
       (real_sub (real_pow (real_inv (sqrt (real_of_num 2))) 2)
       (real_of_num 1))
      2) =
      ln (real_div (real_of_num 1) (real_of_num 4)) [120]
        by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "inv(sqrt(&2)) pow 2 = &1 / &2") SUBST1_TAC),76,105,119;
      ln
      (real_pow
       (real_sub
        (real_mul (real_inv (sqrt (real_of_num 2)))
        (real_inv (sqrt (real_of_num 2))))
       (real_of_num 1))
      2) =
      ln (real_div (real_of_num 1) (real_of_num 4)) [121]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_POW_2]),76,120;
      ln
      (real_pow
       (real_mul
        (real_sub (real_inv (sqrt (real_of_num 2))) (real_of_num 1))
       (real_add (real_inv (sqrt (real_of_num 2))) (real_of_num 1)))
      2) =
      ln (real_div (real_of_num 1) (real_of_num 4)) [122]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "(x - &1) * (x + &1) = x * x - &1")]),76,121;
      ln
      (real_mul
       (real_pow
        (real_sub (real_inv (sqrt (real_of_num 2))) (real_of_num 1))
       2)
      (real_pow
       (real_add (real_inv (sqrt (real_of_num 2))) (real_of_num 1))
      2)) =
      ln (real_div (real_of_num 1) (real_of_num 4)) [123]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_POW_MUL]),76,122;
      real_add
      (ln
      (real_pow
       (real_sub (real_inv (sqrt (real_of_num 2))) (real_of_num 1))
      2))
      (ln
      (real_pow
       (real_add (real_inv (sqrt (real_of_num 2))) (real_of_num 1))
      2)) =
      ln (real_div (real_of_num 1) (real_of_num 4)) [124] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "&0 < (inv(sqrt(&2)) - &1) pow 2 /\\\n                  &0 < (inv(sqrt (&2)) + &1) pow 2")
  (fun th -> SIMP_TAC [GSYM LN_MUL; th])),76,118,123;
      real_add
      (real_add
       (ln
       (real_pow
        (real_sub (real_inv (sqrt (real_of_num 2))) (real_of_num 1))
       2))
      (ln
      (real_pow
       (real_add (real_inv (sqrt (real_of_num 2))) (real_of_num 1))
      2))) =
      real_add (ln (real_div (real_of_num 1) (real_of_num 4))) [125]
        by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),76,124;
      real_add
      (real_add
       (ln
       (real_pow
        (real_sub (real_inv (sqrt (real_of_num 2))) (real_of_num 1))
       2))
      (ln
      (real_pow
       (real_add (real_inv (sqrt (real_of_num 2))) (real_of_num 1))
      2)))
      other =
      real_add (ln (real_div (real_of_num 1) (real_of_num 4))) other [126]
        by MIZ3_HOL_BRANCHES [""] 1 (AP_THM_TAC),76,125;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_ADD_ASSOC]),76,126;
    !n.
    real_pow (real_div (real_of_num 1) (real_of_num 16)) n =
    real_pow (real_inv (real_of_num 16)) n [127]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [real_div; REAL_MUL_LID]),76;
    !n.
    real_pow (real_div (real_of_num 1) (real_of_num 16)) n =
    real_inv (real_pow (real_of_num 16) n) [128]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_POW_INV]),76,127;
    !n.
    real_pow (real_pow (real_div (real_of_num 1) (real_of_num 2)) 4) n =
    real_inv (real_pow (real_of_num 16) n) [129]
      by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),76,128;
    !n.
    real_pow (real_pow (real_pow (real_inv (sqrt (real_of_num 2))) 2) 4) n =
    real_inv (real_pow (real_of_num 16) n) [130]
      by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "inv(sqrt(&2)) pow 2 = &1 / &2") SUBST1_TAC),76,105,129;
    !n.
    real_pow (real_inv (sqrt (real_of_num 2))) ((2 * 4) * n) =
    real_inv (real_pow (real_of_num 16) n) [131]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_POW_POW]),76,130;
    !n.
    real_pow (real_inv (sqrt (real_of_num 2))) (8 * n) =
    real_inv (real_pow (real_of_num 16) n) [132]
      by MIZ3_HOL_BRANCHES [""] 1 (SUBST1_TAC (SYM (NUM_REDUCE_CONV (parse_term "2 * 4")))),76,131;
    !x. real_pow x 5 = real_mul x (real_pow x 4) [133]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [GSYM (CONJUNCT2 real_pow); ARITH]),76;
    !x. real_pow x 6 = real_pow (real_pow x 2) 3 [134]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [REAL_POW_POW; ARITH]),76;
    !x. real_pow x 4 = real_pow (real_pow x 2) 2 [135]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [REAL_POW_POW; ARITH]),76;
    suminf
    (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
    (real_sub (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
    (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 6))))) =
    real_mul (real_of_num 2)
    (real_add (atn (real_of_num 2))
    (atn (real_div (real_of_num 1) (real_of_num 2))))
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub
      (real_mul (real_of_num 4)
      (real_div (real_of_num 1) (real_of_num (8 * n + 1))))
     (real_mul (real_of_num 2)
     (real_div (real_of_num 1) (real_of_num (8 * n + 4)))))
    (real_mul (real_of_num 1)
    (real_div (real_of_num 1) (real_of_num (8 * n + 5)))))
    (real_mul (real_of_num 1)
    (real_div (real_of_num 1) (real_of_num (8 * n + 6)))))) sums
    pi [136]
    proof
      assume suminf
             (\n.
                  real_mul (real_inv (real_pow (real_of_num 16) n))
                  (real_sub
                   (real_sub
                    (real_sub
                     (real_div (real_of_num 4)
                     (real_of_num (8 * n + 1)))
                    (real_div (real_of_num 2)
                    (real_of_num (8 * n + 4))))
                   (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
                  (real_div (real_of_num 1) (real_of_num (8 * n + 6))))) =
             real_mul (real_of_num 2)
             (real_add (atn (real_of_num 2))
             (atn (real_div (real_of_num 1) (real_of_num 2)))) [137];
      !n.
          n >= 0
          ==> real_le
              (real_abs
              ((\n.
                    real_mul (real_inv (real_pow (real_of_num 16) n))
                    (real_sub
                     (real_sub
                      (real_sub
                       (real_div (real_of_num 4)
                       (real_of_num (8 * n + 1)))
                      (real_div (real_of_num 2)
                      (real_of_num (8 * n + 4))))
                     (real_div (real_of_num 1)
                     (real_of_num (8 * n + 5))))
                    (real_div (real_of_num 1)
                    (real_of_num (8 * n + 6)))))
              n))
              ((\n.
                    real_div (real_of_num 8)
                    (real_pow (real_of_num 16) n))
              n) [138]
      proof
        let n be num;
        n >= 0
        ==> real_le
            (real_abs
            ((\n.
                  real_mul (real_inv (real_pow (real_of_num 16) n))
                  (real_sub
                   (real_sub
                    (real_sub
                     (real_div (real_of_num 4)
                     (real_of_num (8 * n + 1)))
                    (real_div (real_of_num 2)
                    (real_of_num (8 * n + 4))))
                   (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
                  (real_div (real_of_num 1) (real_of_num (8 * n + 6)))))
            n))
            ((\n.
                  real_div (real_of_num 8)
                  (real_pow (real_of_num 16) n))
            n) [139]
        proof
          assume n >= 0 [140];
          1 <= 8 * n + 1 [141]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),76,137,140;
          real_le (real_of_num 1) (real_of_num (8 * n + 1)) [142]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_LE]),76,137,140,141;
          real_lt (real_of_num 0) (real_of_num 1) /\
          real_le (real_of_num 1) (real_of_num (8 * n + 1)) [143]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),76,137,140,142;
          real_le (real_inv (real_of_num (8 * n + 1)))
          (real_inv (real_of_num 1)) [144]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),76,137,140,143;
          1 <= 8 * n + 4 [145]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),76,137,140;
          real_le (real_of_num 1) (real_of_num (8 * n + 4)) [146]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_LE]),76,137,140,145;
          real_lt (real_of_num 0) (real_of_num 1) /\
          real_le (real_of_num 1) (real_of_num (8 * n + 4)) [147]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),76,137,140,146;
          real_le (real_inv (real_of_num (8 * n + 4)))
          (real_inv (real_of_num 1)) [148]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),76,137,140,147;
          1 <= 8 * n + 5 [149]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),76,137,140;
          real_le (real_of_num 1) (real_of_num (8 * n + 5)) [150]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_LE]),76,137,140,149;
          real_lt (real_of_num 0) (real_of_num 1) /\
          real_le (real_of_num 1) (real_of_num (8 * n + 5)) [151]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),76,137,140,150;
          real_le (real_inv (real_of_num (8 * n + 5)))
          (real_inv (real_of_num 1)) [152]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),76,137,140,151;
          1 <= 8 * n + 6 [153]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),76,137,140;
          real_le (real_of_num 1) (real_of_num (8 * n + 6)) [154]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_LE]),76,137,140,153;
          real_lt (real_of_num 0) (real_of_num 1) /\
          real_le (real_of_num 1) (real_of_num (8 * n + 6)) [155]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),76,137,140,154;
          real_le (real_inv (real_of_num (8 * n + 6)))
          (real_inv (real_of_num 1)) [156]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),76,137,140,155;
          real_le (real_inv (real_of_num (8 * n + 1)))
          (real_inv (real_of_num 1)) /\
          real_le (real_inv (real_of_num (8 * n + 4)))
          (real_inv (real_of_num 1)) /\
          real_le (real_inv (real_of_num (8 * n + 5)))
          (real_inv (real_of_num 1)) /\
          real_le (real_inv (real_of_num (8 * n + 6)))
          (real_inv (real_of_num 1)) [157]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 4 (REPEAT CONJ_TAC),76,137,140,144,148,152,156;
          real_le (real_inv (real_of_num (8 * n + 1))) (real_of_num 1) /\
          real_le (real_inv (real_of_num (8 * n + 4))) (real_of_num 1) /\
          real_le (real_inv (real_of_num (8 * n + 5))) (real_of_num 1) /\
          real_le (real_inv (real_of_num (8 * n + 6))) (real_of_num 1) [158]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBST1_TAC (SYM REAL_INV_1)),76,137,140,157;
          real_le (real_abs (real_inv (real_of_num (8 * n + 1))))
          (real_of_num 1) /\
          real_le (real_abs (real_inv (real_of_num (8 * n + 4))))
          (real_of_num 1) /\
          real_le (real_abs (real_inv (real_of_num (8 * n + 5))))
          (real_of_num 1) /\
          real_le (real_abs (real_inv (real_of_num (8 * n + 6))))
          (real_of_num 1) [159]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_INV; REAL_ABS_NUM]),76,137,140,158;
          real_le
          (real_abs
          (real_sub
           (real_sub
            (real_sub
             (real_mul (real_of_num 4)
             (real_inv (real_of_num (8 * n + 1))))
            (real_mul (real_of_num 2)
            (real_inv (real_of_num (8 * n + 4)))))
           (real_mul (real_of_num 1)
           (real_inv (real_of_num (8 * n + 5)))))
          (real_mul (real_of_num 1)
          (real_inv (real_of_num (8 * n + 6))))))
          (real_of_num 8) [160]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "abs(v) <= &1 /\\ abs(w) <= &1 /\\ abs(x) <= &1 /\\ abs(y) <= &1\n        ==> abs(&4 * v - &2 * w - &1 * x - &1 * y) <= &8"))),76,137,140,159;
          real_le
          (real_abs
          (real_sub
           (real_sub
            (real_sub
             (real_mul (real_of_num 4)
             (real_inv (real_of_num (8 * n + 1))))
            (real_mul (real_of_num 2)
            (real_inv (real_of_num (8 * n + 4)))))
           (real_mul (real_of_num 1)
           (real_inv (real_of_num (8 * n + 5)))))
          (real_mul (real_of_num 1)
          (real_inv (real_of_num (8 * n + 6))))))
          (real_of_num 8) /\
          real_le (real_abs (real_inv (real_pow (real_of_num 16) n)))
          (real_inv (real_pow (real_of_num 16) n)) [161]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_INV; REAL_ABS_POW; REAL_ABS_NUM; REAL_LE_REFL]),76,137,140,160;
          real_le (real_of_num 0)
          (real_abs
          (real_sub
           (real_sub
            (real_sub
             (real_mul (real_of_num 4)
             (real_inv (real_of_num (8 * n + 1))))
            (real_mul (real_of_num 2)
            (real_inv (real_of_num (8 * n + 4)))))
           (real_mul (real_of_num 1)
           (real_inv (real_of_num (8 * n + 5)))))
          (real_mul (real_of_num 1)
          (real_inv (real_of_num (8 * n + 6)))))) /\
          real_le
          (real_abs
          (real_sub
           (real_sub
            (real_sub
             (real_mul (real_of_num 4)
             (real_inv (real_of_num (8 * n + 1))))
            (real_mul (real_of_num 2)
            (real_inv (real_of_num (8 * n + 4)))))
           (real_mul (real_of_num 1)
           (real_inv (real_of_num (8 * n + 5)))))
          (real_mul (real_of_num 1)
          (real_inv (real_of_num (8 * n + 6))))))
          (real_of_num 8) /\
          real_le (real_of_num 0)
          (real_abs (real_inv (real_pow (real_of_num 16) n))) /\
          real_le (real_abs (real_inv (real_pow (real_of_num 16) n)))
          (real_inv (real_pow (real_of_num 16) n)) [162]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_POS]),76,137,140,161;
          real_le
          (real_mul
           (real_abs
           (real_sub
            (real_sub
             (real_sub
              (real_mul (real_of_num 4)
              (real_inv (real_of_num (8 * n + 1))))
             (real_mul (real_of_num 2)
             (real_inv (real_of_num (8 * n + 4)))))
            (real_mul (real_of_num 1)
            (real_inv (real_of_num (8 * n + 5)))))
           (real_mul (real_of_num 1)
           (real_inv (real_of_num (8 * n + 6))))))
          (real_abs (real_inv (real_pow (real_of_num 16) n))))
          (real_mul (real_of_num 8)
          (real_inv (real_pow (real_of_num 16) n))) [163]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL2),76,137,140,162;
          real_le
          (real_mul
           (real_abs
           (real_sub
            (real_sub
             (real_sub
              (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
             (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
            (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
           (real_div (real_of_num 1) (real_of_num (8 * n + 6)))))
          (real_abs (real_inv (real_pow (real_of_num 16) n))))
          (real_div (real_of_num 8) (real_pow (real_of_num 16) n)) [164]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [real_div]),76,137,140,163;
          real_le
          (real_mul (real_abs (real_inv (real_pow (real_of_num 16) n)))
          (real_abs
          (real_sub
           (real_sub
            (real_sub
             (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
            (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
           (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
          (real_div (real_of_num 1) (real_of_num (8 * n + 6))))))
          (real_div (real_of_num 8) (real_pow (real_of_num 16) n)) [165]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM]),76,137,140,164;
        qed
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_MUL; GSYM REAL_ABS_POW; REAL_ABS_NUM])),76,137,140,165;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC)),76,137,139;
      ?N.
          !n.
              n >= N
              ==> real_le
                  (real_abs
                  ((\n.
                        real_mul
                        (real_inv (real_pow (real_of_num 16) n))
                        (real_sub
                         (real_sub
                          (real_sub
                           (real_div (real_of_num 4)
                           (real_of_num (8 * n + 1)))
                          (real_div (real_of_num 2)
                          (real_of_num (8 * n + 4))))
                         (real_div (real_of_num 1)
                         (real_of_num (8 * n + 5))))
                        (real_div (real_of_num 1)
                        (real_of_num (8 * n + 6)))))
                  n))
                  ((\n.
                        real_div (real_of_num 8)
                        (real_pow (real_of_num 16) n))
                  n) [166]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "0"))),76,137,138;
      real_lt (real_abs (real_inv (real_of_num 16))) (real_of_num 1) [167]
        by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC REAL_RAT_REDUCE_CONV),76,137;
      (\n. real_pow (real_inv (real_of_num 16)) n) sums
      real_inv (real_sub (real_of_num 1) (real_inv (real_of_num 16))) [168]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC GP),76,137,167;
      (\n.
           real_mul (real_of_num 8)
           (real_pow (real_inv (real_of_num 16)) n)) sums
      real_mul (real_of_num 8)
      (real_inv (real_sub (real_of_num 1) (real_inv (real_of_num 16)))) [169]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SER_CMUL),76,137,168;
      (\n. real_div (real_of_num 8) (real_pow (real_of_num 16) n)) sums
      real_div (real_of_num 8)
      (real_sub (real_of_num 1) (real_inv (real_of_num 16))) [170]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [real_div; GSYM REAL_POW_INV]),76,137,169;
      ?s.
          (\n. real_div (real_of_num 8) (real_pow (real_of_num 16) n)) sums
          s [171]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "&8 / (&1 - inv(&16))")),76,137,170;
      summable
      (\n. real_div (real_of_num 8) (real_pow (real_of_num 16) n)) [172]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [summable]),76,137,171;
      (?N.
           !n.
               n >= N
               ==> real_le
                   (real_abs
                   ((\n.
                         real_mul
                         (real_inv (real_pow (real_of_num 16) n))
                         (real_sub
                          (real_sub
                           (real_sub
                            (real_div (real_of_num 4)
                            (real_of_num (8 * n + 1)))
                           (real_div (real_of_num 2)
                           (real_of_num (8 * n + 4))))
                          (real_div (real_of_num 1)
                          (real_of_num (8 * n + 5))))
                         (real_div (real_of_num 1)
                         (real_of_num (8 * n + 6)))))
                   n))
                   ((\n.
                         real_div (real_of_num 8)
                         (real_pow (real_of_num 16) n))
                   n)) /\
      summable
      (\n. real_div (real_of_num 8) (real_pow (real_of_num 16) n)) [173]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC)),76,137,166,172;
      ?g.
          (?N.
               !n.
                   n >= N
                   ==> real_le
                       (real_abs
                       ((\n.
                             real_mul
                             (real_inv (real_pow (real_of_num 16) n))
                             (real_sub
                              (real_sub
                               (real_sub
                                (real_div (real_of_num 4)
                                (real_of_num (8 * n + 1)))
                               (real_div (real_of_num 2)
                               (real_of_num (8 * n + 4))))
                              (real_div (real_of_num 1)
                              (real_of_num (8 * n + 5))))
                             (real_div (real_of_num 1)
                             (real_of_num (8 * n + 6)))))
                       n))
                       (g n)) /\
          summable g [174]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "\\n. &8 / &16 pow n"))),76,137,173;
      summable
      (\n.
           real_mul (real_inv (real_pow (real_of_num 16) n))
           (real_sub
            (real_sub
             (real_sub
              (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
             (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
            (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
           (real_div (real_of_num 1) (real_of_num (8 * n + 6))))) [175]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SER_COMPAR),76,137,174;
      real_lt (real_of_num 0)
      (real_div (real_of_num 1) (real_of_num 2)) [176]
        by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC REAL_RAT_REDUCE_CONV),76,137;
      real_lt (atn (real_of_num 0))
      (atn (real_div (real_of_num 1) (real_of_num 2))) [177]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC ATN_MONO_LT),76,137,176;
      real_lt (real_of_num 0)
      (atn (real_div (real_of_num 1) (real_of_num 2))) [178]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SUBST1_TAC (SYM ATN_0)),76,137,177;
      real_lt (real_div (real_of_num 1) (real_of_num 2))
      (real_of_num 1) [179]
        by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC REAL_RAT_REDUCE_CONV),76,137;
      real_lt (atn (real_div (real_of_num 1) (real_of_num 2)))
      (real_div pi (real_of_num 4)) [180]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC ATN_LT_PI4_POS),76,137,179;
      real_lt (real_of_num 0)
      (atn (real_div (real_of_num 1) (real_of_num 2))) /\
      real_lt (atn (real_div (real_of_num 1) (real_of_num 2)))
      (real_div pi (real_of_num 4)) [181]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),76,137,178,180;
      real_lt
      (real_neg
      (real_mul (real_of_num 2) (real_div pi (real_of_num 4))))
      (real_sub
       (real_mul (real_of_num 2) (real_div pi (real_of_num 4)))
      (atn (real_div (real_of_num 1) (real_of_num 2)))) /\
      real_lt
      (real_sub
       (real_mul (real_of_num 2) (real_div pi (real_of_num 4)))
      (atn (real_div (real_of_num 1) (real_of_num 2))))
      (real_mul (real_of_num 2) (real_div pi (real_of_num 4))) [182]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "&0 < x /\\ x < p4\n    ==> --(&2 * p4) < &2 * p4 - x /\\ &2 * p4 - x < &2 * p4"))),76,137,181;
      real_lt (real_neg (real_div pi (real_of_num 2)))
      (real_sub (real_div pi (real_of_num 2))
      (atn (real_div (real_of_num 1) (real_of_num 2)))) /\
      real_lt
      (real_sub (real_div pi (real_of_num 2))
      (atn (real_div (real_of_num 1) (real_of_num 2))))
      (real_div pi (real_of_num 2)) [183]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [PI2_PI4]),76,137,182;
      atn
      (tan
      (real_sub (real_div pi (real_of_num 2))
      (atn (real_div (real_of_num 1) (real_of_num 2))))) =
      real_sub (real_div pi (real_of_num 2))
      (atn (real_div (real_of_num 1) (real_of_num 2))) [184]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC TAN_ATN),76,137,183;
      atn
      (tan
      (real_sub (real_div pi (real_of_num 2))
      (atn (real_div (real_of_num 1) (real_of_num 2))))) =
      atn (real_of_num 2)
      ==> real_add (atn (real_of_num 2))
          (atn (real_div (real_of_num 1) (real_of_num 2))) =
          real_div pi (real_of_num 2) [185]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "(a = d - c) ==> (a = b) ==> (b + c = d)"))),76,137,184;
      tan
      (real_sub (real_div pi (real_of_num 2))
      (atn (real_div (real_of_num 1) (real_of_num 2)))) =
      (real_of_num 2)
      ==> real_add (atn (real_of_num 2))
          (atn (real_div (real_of_num 1) (real_of_num 2))) =
          real_div pi (real_of_num 2) [186]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "atn")))),76,137,185;
      tan
      (real_sub (real_div pi (real_of_num 2))
      (atn (real_div (real_of_num 1) (real_of_num 2)))) =
      real_inv (real_div (real_of_num 1) (real_of_num 2))
      ==> real_add (atn (real_of_num 2))
          (atn (real_inv (real_of_num 2))) =
          real_div pi (real_of_num 2) [187]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),76,137,186;
      tan
      (real_sub (real_div pi (real_of_num 2))
      (atn (real_div (real_of_num 1) (real_of_num 2)))) =
      real_inv (tan (atn (real_div (real_of_num 1) (real_of_num 2))))
      ==> real_add (atn (real_of_num 2))
          (atn (real_inv (real_of_num 2))) =
          real_div pi (real_of_num 2) [188]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ATN_TAN]),76,137,187;
      real_add (atn (real_of_num 2)) (atn (real_inv (real_of_num 2))) =
      real_div pi (real_of_num 2) [189]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPEC (parse_term "atn(&1 / &2)") TAN_COT)),76,137,188;
      real_mul
      (real_add (atn (real_of_num 2)) (atn (real_inv (real_of_num 2))))
      (real_of_num 2) =
      pi [190]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [GSYM REAL_EQ_RDIV_EQ; REAL_OF_NUM_LT; ARITH]),76,137,189;
      real_mul (real_of_num 2)
      (real_add (atn (real_of_num 2)) (atn (real_inv (real_of_num 2)))) =
      pi [191]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),76,137,190;
      ((\n.
            real_mul (real_inv (real_pow (real_of_num 16) n))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (real_of_num 4)
               (real_inv (real_of_num (8 * n + 1))))
              (real_mul (real_of_num 2)
              (real_inv (real_of_num (8 * n + 4)))))
             (real_inv (real_of_num (8 * n + 5))))
            (real_inv (real_of_num (8 * n + 6))))) sums
       real_mul (real_of_num 2)
       (real_add (atn (real_of_num 2))
       (atn (real_inv (real_of_num 2))))) =
      ((\n.
            real_mul (real_inv (real_pow (real_of_num 16) n))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (real_of_num 4)
               (real_inv (real_of_num (8 * n + 1))))
              (real_mul (real_of_num 2)
              (real_inv (real_of_num (8 * n + 4)))))
             (real_inv (real_of_num (8 * n + 5))))
            (real_inv (real_of_num (8 * n + 6))))) sums
       pi) [192]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),76,137,191;
      ((\n.
            real_mul (real_inv (real_pow (real_of_num 16) n))
            (real_sub
             (real_sub
              (real_sub
               (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
              (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
             (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
            (real_div (real_of_num 1) (real_of_num (8 * n + 6))))) sums
       real_mul (real_of_num 2)
       (real_add (atn (real_of_num 2))
       (atn (real_div (real_of_num 1) (real_of_num 2))))) =
      ((\n.
            real_mul (real_inv (real_pow (real_of_num 16) n))
            (real_sub
             (real_sub
              (real_sub
               (real_mul (real_of_num 4)
               (real_div (real_of_num 1) (real_of_num (8 * n + 1))))
              (real_mul (real_of_num 2)
              (real_div (real_of_num 1) (real_of_num (8 * n + 4)))))
             (real_mul (real_of_num 1)
             (real_div (real_of_num 1) (real_of_num (8 * n + 5)))))
            (real_mul (real_of_num 1)
            (real_div (real_of_num 1) (real_of_num (8 * n + 6)))))) sums
       pi) [193]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [real_div; REAL_MUL_LID]),76,137,192;
      (\n.
           real_mul (real_inv (real_pow (real_of_num 16) n))
           (real_sub
            (real_sub
             (real_sub
              (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
             (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
            (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
           (real_div (real_of_num 1) (real_of_num (8 * n + 6))))) sums
      real_mul (real_of_num 2)
      (real_add (atn (real_of_num 2))
      (atn (real_div (real_of_num 1) (real_of_num 2))))
      ==> (\n.
               real_mul (real_inv (real_pow (real_of_num 16) n))
               (real_sub
                (real_sub
                 (real_sub
                  (real_mul (real_of_num 4)
                  (real_div (real_of_num 1) (real_of_num (8 * n + 1))))
                 (real_mul (real_of_num 2)
                 (real_div (real_of_num 1) (real_of_num (8 * n + 4)))))
                (real_mul (real_of_num 1)
                (real_div (real_of_num 1) (real_of_num (8 * n + 5)))))
               (real_mul (real_of_num 1)
               (real_div (real_of_num 1) (real_of_num (8 * n + 6)))))) sums
          pi [194]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC EQ_IMP),76,137,193;
      (\n.
           real_mul (real_inv (real_pow (real_of_num 16) n))
           (real_sub
            (real_sub
             (real_sub
              (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
             (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
            (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
           (real_div (real_of_num 1) (real_of_num (8 * n + 6))))) sums
      suminf
      (\n.
           real_mul (real_inv (real_pow (real_of_num 16) n))
           (real_sub
            (real_sub
             (real_sub
              (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
             (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
            (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
           (real_div (real_of_num 1) (real_of_num (8 * n + 6)))))
      ==> (\n.
               real_mul (real_inv (real_pow (real_of_num 16) n))
               (real_sub
                (real_sub
                 (real_sub
                  (real_mul (real_of_num 4)
                  (real_div (real_of_num 1) (real_of_num (8 * n + 1))))
                 (real_mul (real_of_num 2)
                 (real_div (real_of_num 1) (real_of_num (8 * n + 4)))))
                (real_mul (real_of_num 1)
                (real_div (real_of_num 1) (real_of_num (8 * n + 5)))))
               (real_mul (real_of_num 1)
               (real_div (real_of_num 1) (real_of_num (8 * n + 6)))))) sums
          pi [195]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),76,137,194;
      summable
      (\n.
           real_mul (real_inv (real_pow (real_of_num 16) n))
           (real_sub
            (real_sub
             (real_sub
              (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
             (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
            (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
           (real_div (real_of_num 1) (real_of_num (8 * n + 6)))))
      ==> (\n.
               real_mul (real_inv (real_pow (real_of_num 16) n))
               (real_sub
                (real_sub
                 (real_sub
                  (real_mul (real_of_num 4)
                  (real_div (real_of_num 1) (real_of_num (8 * n + 1))))
                 (real_mul (real_of_num 2)
                 (real_div (real_of_num 1) (real_of_num (8 * n + 4)))))
                (real_mul (real_of_num 1)
                (real_div (real_of_num 1) (real_of_num (8 * n + 5)))))
               (real_mul (real_of_num 1)
               (real_div (real_of_num 1) (real_of_num (8 * n + 6)))))) sums
          pi [196]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP SUMMABLE_SUM))),76,137,195;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "summable\n      (\\n. inv (&16 pow n) *\n           (&4 / &(8 * n + 1) -\n            &2 / &(8 * n + 4) -\n            &1 / &(8 * n + 5) -\n            &1 / &(8 * n + 6)))")
  MP_TAC),76,137,175,196;
    real_sub
    (suminf
    (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
    (real_sub (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
    (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 6))))))
    (real_mul (real_of_num 2)
    (real_add (atn (real_of_num 2))
    (atn (real_div (real_of_num 1) (real_of_num 2))))) =
    (real_of_num 0)
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub
      (real_mul (real_of_num 4)
      (real_div (real_of_num 1) (real_of_num (8 * n + 1))))
     (real_mul (real_of_num 2)
     (real_div (real_of_num 1) (real_of_num (8 * n + 4)))))
    (real_mul (real_of_num 1)
    (real_div (real_of_num 1) (real_of_num (8 * n + 5)))))
    (real_mul (real_of_num 1)
    (real_div (real_of_num 1) (real_of_num (8 * n + 6)))))) sums
    pi [197]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_SUB_0]),76,136;
    real_sub
    (suminf
    (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4) (real_inv (real_of_num (8 * n + 1))))
    (real_mul (real_of_num 2) (real_inv (real_of_num (8 * n + 4)))))
    (real_mul (real_of_num 1) (real_inv (real_of_num (8 * n + 5)))))
    (real_mul (real_of_num 1) (real_inv (real_of_num (8 * n + 6)))))))
    (real_mul (real_of_num 2)
    (real_add (atn (real_of_num 2))
    (atn (real_div (real_of_num 1) (real_of_num 2))))) =
    (real_of_num 0)
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub
      (real_mul (real_of_num 4)
      (real_div (real_of_num 1) (real_of_num (8 * n + 1))))
     (real_mul (real_of_num 2)
     (real_div (real_of_num 1) (real_of_num (8 * n + 4)))))
    (real_mul (real_of_num 1)
    (real_div (real_of_num 1) (real_of_num (8 * n + 5)))))
    (real_mul (real_of_num 1)
    (real_div (real_of_num 1) (real_of_num (8 * n + 6)))))) sums
    pi [198]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM real_div]),76,197;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_mul (real_of_num 4) (real_inv (real_of_num (8 * n + 1)))))
    (real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_mul (real_of_num 2) (real_inv (real_of_num (8 * n + 4))))))
    (real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_mul (real_of_num 1) (real_inv (real_of_num (8 * n + 5))))))
    (real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_mul (real_of_num 1) (real_inv (real_of_num (8 * n + 6)))))))
    (real_mul (real_of_num 2)
    (real_add (atn (real_of_num 2))
    (atn (real_div (real_of_num 1) (real_of_num 2))))) =
    (real_of_num 0)
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub
      (real_mul (real_of_num 4)
      (real_div (real_of_num 1) (real_of_num (8 * n + 1))))
     (real_mul (real_of_num 2)
     (real_div (real_of_num 1) (real_of_num (8 * n + 4)))))
    (real_mul (real_of_num 1)
    (real_div (real_of_num 1) (real_of_num (8 * n + 5)))))
    (real_mul (real_of_num 1)
    (real_div (real_of_num 1) (real_of_num (8 * n + 6)))))) sums
    pi [199]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_SUB_LDISTRIB]),76,198;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_inv (real_of_num (8 * n + 1)))))
    (real_mul (real_of_num 2)
    (real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_inv (real_of_num (8 * n + 4))))))
    (real_mul (real_of_num 1)
    (real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_inv (real_of_num (8 * n + 5))))))
    (real_mul (real_of_num 1)
    (real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_inv (real_of_num (8 * n + 6)))))))
    (real_mul (real_of_num 2)
    (real_add (atn (real_of_num 2))
    (atn (real_div (real_of_num 1) (real_of_num 2))))) =
    (real_of_num 0)
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub
      (real_mul (real_of_num 4)
      (real_div (real_of_num 1) (real_of_num (8 * n + 1))))
     (real_mul (real_of_num 2)
     (real_div (real_of_num 1) (real_of_num (8 * n + 4)))))
    (real_mul (real_of_num 1)
    (real_div (real_of_num 1) (real_of_num (8 * n + 5)))))
    (real_mul (real_of_num 1)
    (real_div (real_of_num 1) (real_of_num (8 * n + 6)))))) sums
    pi [200]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [AC REAL_MUL_AC (parse_term "a * b * c = b * a * c")]),76,199;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (8 * n + 1)))))
    (real_mul (real_of_num 2)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (8 * n + 4))))))
    (real_mul (real_of_num 1)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (8 * n + 5))))))
    (real_mul (real_of_num 1)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (8 * n + 6)))))))
    (real_mul (real_of_num 2)
    (real_add (atn (real_of_num 2))
    (atn (real_div (real_of_num 1) (real_of_num 2))))) =
    (real_of_num 0)
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub
      (real_mul (real_of_num 4)
      (real_div (real_of_num 1) (real_of_num (8 * n + 1))))
     (real_mul (real_of_num 2)
     (real_div (real_of_num 1) (real_of_num (8 * n + 4)))))
    (real_mul (real_of_num 1)
    (real_div (real_of_num 1) (real_of_num (8 * n + 5)))))
    (real_mul (real_of_num 1)
    (real_div (real_of_num 1) (real_of_num (8 * n + 6)))))) sums
    pi [201]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_INV_MUL]),76,200;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (1 + 8 * n)))))
    (real_mul (real_of_num 2)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (4 + 8 * n))))))
    (real_mul (real_of_num 1)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (5 + 8 * n))))))
    (real_mul (real_of_num 1)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (6 + 8 * n)))))))
    (real_mul (real_of_num 2)
    (real_add (atn (real_of_num 2))
    (atn (real_div (real_of_num 1) (real_of_num 2))))) =
    (real_of_num 0)
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub
      (real_mul (real_of_num 4)
      (real_div (real_of_num 1) (real_of_num (1 + 8 * n))))
     (real_mul (real_of_num 2)
     (real_div (real_of_num 1) (real_of_num (4 + 8 * n)))))
    (real_mul (real_of_num 1)
    (real_div (real_of_num 1) (real_of_num (5 + 8 * n)))))
    (real_mul (real_of_num 1)
    (real_div (real_of_num 1) (real_of_num (6 + 8 * n)))))) sums
    pi [202]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),76,201;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_mul (real_of_num 1) (real_of_num 4))
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (1 + 8 * n)))))
    (real_mul
    (real_mul (real_of_num 8)
    (real_pow (real_div (real_of_num 1) (real_of_num 2)) 2))
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (4 + 8 * n))))))
    (real_mul
    (real_mul (real_mul (real_of_num 1) (real_of_num 4))
    (real_pow (real_div (real_of_num 1) (real_of_num 2)) 2))
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (5 + 8 * n))))))
    (real_mul
    (real_mul (real_of_num 8)
    (real_pow (real_div (real_of_num 1) (real_of_num 2)) 3))
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (6 + 8 * n)))))))
    (real_mul (real_of_num 2)
    (real_add (atn (real_of_num 2))
    (atn (real_mul (real_of_num 1) (real_inv (real_of_num 2)))))) =
    (real_of_num 0)
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub
      (real_mul (real_of_num 4) (real_inv (real_of_num (1 + 8 * n))))
     (real_mul (real_of_num 2) (real_inv (real_of_num (4 + 8 * n)))))
    (real_mul (real_of_num 1) (real_inv (real_of_num (5 + 8 * n)))))
    (real_mul (real_of_num 1) (real_inv (real_of_num (6 + 8 * n)))))) sums
    pi [203]
      by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),76,202;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 1)
    (real_mul (real_of_num 4)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (1 + 8 * n))))))
    (real_mul (real_of_num 8)
    (real_mul (real_pow (real_div (real_of_num 1) (real_of_num 2)) 2)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (4 + 8 * n)))))))
    (real_mul (real_of_num 1)
    (real_mul (real_of_num 4)
    (real_mul (real_pow (real_div (real_of_num 1) (real_of_num 2)) 2)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (5 + 8 * n))))))))
    (real_mul (real_of_num 8)
    (real_mul (real_pow (real_div (real_of_num 1) (real_of_num 2)) 3)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (6 + 8 * n))))))))
    (real_mul (real_of_num 2)
    (real_add (atn (real_of_num 2))
    (atn (real_mul (real_of_num 1) (real_inv (real_of_num 2)))))) =
    (real_of_num 0)
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub
      (real_mul (real_of_num 4) (real_inv (real_of_num (1 + 8 * n))))
     (real_mul (real_of_num 2) (real_inv (real_of_num (4 + 8 * n)))))
    (real_mul (real_of_num 1) (real_inv (real_of_num (5 + 8 * n)))))
    (real_mul (real_of_num 1) (real_inv (real_of_num (6 + 8 * n)))))) sums
    pi [204]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_MUL_ASSOC]),76,203;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 1)
    (real_mul (real_of_num 4)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (1 + 8 * n))))))
    (real_mul (real_of_num 8)
    (real_mul (real_pow (real_pow (real_inv (sqrt (real_of_num 2))) 2) 2)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (4 + 8 * n)))))))
    (real_mul (real_of_num 1)
    (real_mul (real_of_num 4)
    (real_mul (real_pow (real_pow (real_inv (sqrt (real_of_num 2))) 2) 2)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (5 + 8 * n))))))))
    (real_mul (real_of_num 8)
    (real_mul (real_pow (real_pow (real_inv (sqrt (real_of_num 2))) 2) 3)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (6 + 8 * n))))))))
    (real_mul (real_of_num 2)
    (real_add (atn (real_of_num 2))
    (atn (real_mul (real_of_num 1) (real_inv (real_of_num 2)))))) =
    (real_of_num 0)
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub
      (real_mul (real_of_num 4) (real_inv (real_of_num (1 + 8 * n))))
     (real_mul (real_of_num 2) (real_inv (real_of_num (4 + 8 * n)))))
    (real_mul (real_of_num 1) (real_inv (real_of_num (5 + 8 * n)))))
    (real_mul (real_of_num 1) (real_inv (real_of_num (6 + 8 * n)))))) sums
    pi [205]
      by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "inv(sqrt(&2)) pow 2 = &1 / &2") SUBST1_TAC),76,105,204;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 1)
    (real_mul (real_of_num 4)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (1 + 8 * n))))))
    (real_mul (real_of_num 8)
    (real_mul (real_pow (real_inv (sqrt (real_of_num 2))) 4)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (4 + 8 * n)))))))
    (real_mul (real_of_num 1)
    (real_mul (real_of_num 4)
    (real_mul (real_pow (real_inv (sqrt (real_of_num 2))) 4)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (5 + 8 * n))))))))
    (real_mul (real_of_num 8)
    (real_mul (real_pow (real_pow (real_inv (sqrt (real_of_num 2))) 2) 3)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (6 + 8 * n))))))))
    (real_mul (real_of_num 2)
    (real_add (atn (real_of_num 2))
    (atn (real_mul (real_of_num 1) (real_inv (real_of_num 2)))))) =
    (real_of_num 0)
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub
      (real_mul (real_of_num 4) (real_inv (real_of_num (1 + 8 * n))))
     (real_mul (real_of_num 2) (real_inv (real_of_num (4 + 8 * n)))))
    (real_mul (real_of_num 1) (real_inv (real_of_num (5 + 8 * n)))))
    (real_mul (real_of_num 1) (real_inv (real_of_num (6 + 8 * n)))))) sums
    pi [206] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "!x. x pow 4 = (x pow 2) pow 2")
  (fun th -> REWRITE_TAC [th])),76,135,205;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 1)
    (real_mul (real_of_num 4)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (1 + 8 * n))))))
    (real_mul (real_of_num 8)
    (real_mul (real_pow (real_inv (sqrt (real_of_num 2))) 4)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (4 + 8 * n)))))))
    (real_mul (real_of_num 1)
    (real_mul (real_of_num 4)
    (real_mul (real_pow (real_inv (sqrt (real_of_num 2))) 4)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (5 + 8 * n))))))))
    (real_mul (real_of_num 8)
    (real_mul (real_pow (real_inv (sqrt (real_of_num 2))) 6)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (6 + 8 * n))))))))
    (real_mul (real_of_num 2)
    (real_add (atn (real_of_num 2))
    (atn (real_mul (real_of_num 1) (real_inv (real_of_num 2)))))) =
    (real_of_num 0)
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub
      (real_mul (real_of_num 4) (real_inv (real_of_num (1 + 8 * n))))
     (real_mul (real_of_num 2) (real_inv (real_of_num (4 + 8 * n)))))
    (real_mul (real_of_num 1) (real_inv (real_of_num (5 + 8 * n)))))
    (real_mul (real_of_num 1) (real_inv (real_of_num (6 + 8 * n)))))) sums
    pi [207] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "!x. x pow 6 = (x pow 2) pow 3")
  (fun th -> REWRITE_TAC [th])),76,134,206;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul
    (real_mul (sqrt (real_of_num 2)) (real_inv (sqrt (real_of_num 2))))
    (real_mul (real_of_num 4)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (1 + 8 * n))))))
    (real_mul (real_of_num 8)
    (real_mul (real_pow (real_inv (sqrt (real_of_num 2))) 4)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (4 + 8 * n)))))))
    (real_mul
    (real_mul (sqrt (real_of_num 2)) (real_inv (sqrt (real_of_num 2))))
    (real_mul (real_of_num 4)
    (real_mul (real_pow (real_inv (sqrt (real_of_num 2))) 4)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (5 + 8 * n))))))))
    (real_mul (real_of_num 8)
    (real_mul (real_pow (real_inv (sqrt (real_of_num 2))) 6)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (6 + 8 * n))))))))
    (real_mul (real_of_num 2)
    (real_add (atn (real_of_num 2))
    (atn (real_mul (real_of_num 1) (real_inv (real_of_num 2)))))) =
    (real_of_num 0)
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub
      (real_mul (real_of_num 4) (real_inv (real_of_num (1 + 8 * n))))
     (real_mul (real_of_num 2) (real_inv (real_of_num (4 + 8 * n)))))
    (real_mul (real_of_num 1) (real_inv (real_of_num (5 + 8 * n)))))
    (real_mul (real_of_num 1) (real_inv (real_of_num (6 + 8 * n)))))) sums
    pi [208] by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC
  [REAL_MUL_RINV;
  REAL_LT_IMP_NZ;
  SQRT_POS_LT;
  REAL_OF_NUM_LT;
  ARITH_LT;
  ARITH_LE]),76,207;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_mul (real_inv (sqrt (real_of_num 2)))
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (1 + 8 * n)))))))
    (real_mul (real_of_num 8)
    (real_mul (real_pow (real_inv (sqrt (real_of_num 2))) 4)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (4 + 8 * n)))))))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_mul
    (real_mul (real_inv (sqrt (real_of_num 2)))
    (real_pow (real_inv (sqrt (real_of_num 2))) 4))
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (5 + 8 * n))))))))
    (real_mul (real_of_num 8)
    (real_mul (real_pow (real_inv (sqrt (real_of_num 2))) 6)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (6 + 8 * n))))))))
    (real_mul (real_of_num 2)
    (real_add (atn (real_of_num 2))
    (atn (real_mul (real_of_num 1) (real_inv (real_of_num 2)))))) =
    (real_of_num 0)
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub
      (real_mul (real_of_num 4) (real_inv (real_of_num (1 + 8 * n))))
     (real_mul (real_of_num 2) (real_inv (real_of_num (4 + 8 * n)))))
    (real_mul (real_of_num 1) (real_inv (real_of_num (5 + 8 * n)))))
    (real_mul (real_of_num 1) (real_inv (real_of_num (6 + 8 * n)))))) sums
    pi [209]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "a * s * i * b - c - d * s * (i * e) * f - g =\n    (s * i) * a * b - c - (s * i) * d * e * f - g")]),76,208;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_mul (real_pow (real_inv (sqrt (real_of_num 2))) 1)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (1 + 8 * n)))))))
    (real_mul (real_of_num 8)
    (real_mul (real_pow (real_inv (sqrt (real_of_num 2))) 4)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (4 + 8 * n)))))))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_mul
    (real_mul (real_inv (sqrt (real_of_num 2)))
    (real_pow (real_inv (sqrt (real_of_num 2))) 4))
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (5 + 8 * n))))))))
    (real_mul (real_of_num 8)
    (real_mul (real_pow (real_inv (sqrt (real_of_num 2))) 6)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (6 + 8 * n))))))))
    (real_mul (real_of_num 2)
    (real_add (atn (real_of_num 2))
    (atn (real_mul (real_of_num 1) (real_inv (real_of_num 2)))))) =
    (real_of_num 0)
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub
      (real_mul (real_of_num 4) (real_inv (real_of_num (1 + 8 * n))))
     (real_mul (real_of_num 2) (real_inv (real_of_num (4 + 8 * n)))))
    (real_mul (real_of_num 1) (real_inv (real_of_num (5 + 8 * n)))))
    (real_mul (real_of_num 1) (real_inv (real_of_num (6 + 8 * n)))))) sums
    pi [210]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_POW_1]),76,209;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_mul (real_pow (real_inv (sqrt (real_of_num 2))) 1)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (1 + 8 * n)))))))
    (real_mul (real_of_num 8)
    (real_mul (real_pow (real_inv (sqrt (real_of_num 2))) 4)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (4 + 8 * n)))))))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_mul (real_pow (real_inv (sqrt (real_of_num 2))) 5)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (5 + 8 * n))))))))
    (real_mul (real_of_num 8)
    (real_mul (real_pow (real_inv (sqrt (real_of_num 2))) 6)
    (real_inv
    (real_mul (real_pow (real_of_num 16) n) (real_of_num (6 + 8 * n))))))))
    (real_mul (real_of_num 2)
    (real_add (atn (real_of_num 2))
    (atn (real_mul (real_of_num 1) (real_inv (real_of_num 2)))))) =
    (real_of_num 0)
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub
      (real_mul (real_of_num 4) (real_inv (real_of_num (1 + 8 * n))))
     (real_mul (real_of_num 2) (real_inv (real_of_num (4 + 8 * n)))))
    (real_mul (real_of_num 1) (real_inv (real_of_num (5 + 8 * n)))))
    (real_mul (real_of_num 1) (real_inv (real_of_num (6 + 8 * n)))))) sums
    pi [211] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "!x. x pow 5 = x * x pow 4")
  (fun th -> REWRITE_TAC [th])),76,133,210;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul
    (real_mul
    (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_pow (real_inv (sqrt (real_of_num 2))) 1))
    (real_inv (real_pow (real_of_num 16) n)))
    (real_inv (real_of_num (1 + 8 * n))))
    (real_mul
    (real_mul
    (real_mul (real_of_num 8)
    (real_pow (real_inv (sqrt (real_of_num 2))) 4))
    (real_inv (real_pow (real_of_num 16) n)))
    (real_inv (real_of_num (4 + 8 * n)))))
    (real_mul
    (real_mul
    (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_pow (real_inv (sqrt (real_of_num 2))) 5))
    (real_inv (real_pow (real_of_num 16) n)))
    (real_inv (real_of_num (5 + 8 * n)))))
    (real_mul
    (real_mul
    (real_mul (real_of_num 8)
    (real_pow (real_inv (sqrt (real_of_num 2))) 6))
    (real_inv (real_pow (real_of_num 16) n)))
    (real_inv (real_of_num (6 + 8 * n))))))
    (real_mul (real_of_num 2)
    (real_add (atn (real_of_num 2))
    (atn (real_mul (real_of_num 1) (real_inv (real_of_num 2)))))) =
    (real_of_num 0)
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub
      (real_mul (real_of_num 4) (real_inv (real_of_num (1 + 8 * n))))
     (real_mul (real_of_num 2) (real_inv (real_of_num (4 + 8 * n)))))
    (real_mul (real_of_num 1) (real_inv (real_of_num (5 + 8 * n)))))
    (real_mul (real_of_num 1) (real_inv (real_of_num (6 + 8 * n)))))) sums
    pi [212]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_MUL_ASSOC; GSYM REAL_INV_MUL]),76,211;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul
    (real_mul
    (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_pow (real_inv (sqrt (real_of_num 2))) 1))
    (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n)))
    (real_inv (real_of_num (1 + 8 * n))))
    (real_mul
    (real_mul
    (real_mul (real_of_num 8)
    (real_pow (real_inv (sqrt (real_of_num 2))) 4))
    (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n)))
    (real_inv (real_of_num (4 + 8 * n)))))
    (real_mul
    (real_mul
    (real_mul (real_mul (real_of_num 4) (sqrt (real_of_num 2)))
    (real_pow (real_inv (sqrt (real_of_num 2))) 5))
    (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n)))
    (real_inv (real_of_num (5 + 8 * n)))))
    (real_mul
    (real_mul
    (real_mul (real_of_num 8)
    (real_pow (real_inv (sqrt (real_of_num 2))) 6))
    (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n)))
    (real_inv (real_of_num (6 + 8 * n))))))
    (real_mul (real_of_num 2)
    (real_add (atn (real_of_num 2))
    (atn (real_mul (real_of_num 1) (real_inv (real_of_num 2)))))) =
    (real_of_num 0)
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub
      (real_mul (real_of_num 4) (real_inv (real_of_num (1 + 8 * n))))
     (real_mul (real_of_num 2) (real_inv (real_of_num (4 + 8 * n)))))
    (real_mul (real_of_num 1) (real_inv (real_of_num (5 + 8 * n)))))
    (real_mul (real_of_num 1) (real_inv (real_of_num (6 + 8 * n)))))) sums
    pi [213] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "!n. inv(sqrt (&2)) pow (8 * n) = inv(&16 pow n)")
  (fun th -> REWRITE_TAC [th])),76,132,212;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (1 + 8 * n))
    (real_of_num (1 + 8 * n)))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (4 + 8 * n))
    (real_of_num (4 + 8 * n)))))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (5 + 8 * n))
    (real_of_num (5 + 8 * n))))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (6 + 8 * n))
    (real_of_num (6 + 8 * n))))))
    (real_mul (real_of_num 2)
    (real_add (atn (real_of_num 2))
    (atn (real_div (real_of_num 1) (real_of_num 2))))) =
    (real_of_num 0)
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub (real_div (real_of_num 4) (real_of_num (1 + 8 * n)))
     (real_div (real_of_num 2) (real_of_num (4 + 8 * n))))
    (real_div (real_of_num 1) (real_of_num (5 + 8 * n))))
    (real_div (real_of_num 1) (real_of_num (6 + 8 * n))))) sums
    pi [214]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_POW_ADD; real_div; REAL_MUL_ASSOC]),76,213;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 1))
    (real_of_num (8 * n + 1)))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 4))
    (real_of_num (8 * n + 4)))))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 5))
    (real_of_num (8 * n + 5))))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 6))
    (real_of_num (8 * n + 6))))))
    (real_mul (real_of_num 2)
    (real_add (atn (real_of_num 2))
    (atn (real_div (real_of_num 1) (real_of_num 2))))) =
    (real_of_num 0)
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
     (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 6))))) sums
    pi [215]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),76,214;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 1))
    (real_of_num (8 * n + 1)))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 4))
    (real_of_num (8 * n + 4)))))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 5))
    (real_of_num (8 * n + 5))))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 6))
    (real_of_num (8 * n + 6))))))
    (real_add (real_mul (real_of_num 2) (atn (real_of_num 2)))
    (real_mul (real_of_num 2) (atn (real_div (real_of_num 1) (real_of_num 2))))) =
    (real_of_num 0)
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
     (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 6))))) sums
    pi [216]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_ADD_LDISTRIB]),76,215;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 1))
    (real_of_num (8 * n + 1)))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 4))
    (real_of_num (8 * n + 4)))))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 5))
    (real_of_num (8 * n + 5))))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 6))
    (real_of_num (8 * n + 6))))))
    (real_add (ln (real_of_num 1))
    (real_add (real_mul (real_of_num 2) (atn (real_of_num 2)))
    (real_mul (real_of_num 2) (atn (real_div (real_of_num 1) (real_of_num 2)))))) =
    (real_of_num 0)
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
     (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 6))))) sums
    pi [217]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LN_1; REAL_ADD_LID]),76,216;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 1))
    (real_of_num (8 * n + 1)))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 4))
    (real_of_num (8 * n + 4)))))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 5))
    (real_of_num (8 * n + 5))))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 6))
    (real_of_num (8 * n + 6))))))
    (real_add
    (ln
    (real_mul (real_div (real_of_num 1) (real_of_num 4))
    (real_div (real_of_num 5) (real_div (real_of_num 5) (real_of_num 4)))))
    (real_add (real_mul (real_of_num 2) (atn (real_of_num 2)))
    (real_mul (real_of_num 2) (atn (real_div (real_of_num 1) (real_of_num 2)))))) =
    (real_of_num 0)
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
     (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 6))))) sums
    pi [218]
      by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),76,217;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 1))
    (real_of_num (8 * n + 1)))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 4))
    (real_of_num (8 * n + 4)))))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 5))
    (real_of_num (8 * n + 5))))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 6))
    (real_of_num (8 * n + 6))))))
    (real_add
    (real_add (ln (real_div (real_of_num 1) (real_of_num 4)))
    (real_sub (ln (real_of_num 5))
    (ln (real_div (real_of_num 5) (real_of_num 4)))))
    (real_add (real_mul (real_of_num 2) (atn (real_of_num 2)))
    (real_mul (real_of_num 2) (atn (real_div (real_of_num 1) (real_of_num 2)))))) =
    (real_of_num 0)
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
     (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 6))))) sums
    pi [219] by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC
  [GSYM LN_DIV;
  GSYM LN_MUL;
  REAL_LT_DIV;
  REAL_LT_MUL;
  REAL_OF_NUM_LT;
  ARITH_LE;
  ARITH_LT]),76,218;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 1))
    (real_of_num (8 * n + 1)))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 4))
    (real_of_num (8 * n + 4)))))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 5))
    (real_of_num (8 * n + 5))))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 6))
    (real_of_num (8 * n + 6))))))
    (real_add (ln (real_div (real_of_num 1) (real_of_num 4)))
    (real_add (ln (real_of_num 5))
    (real_add (real_mul (real_of_num 2) (atn (real_of_num 2)))
    (real_sub
    (real_mul (real_of_num 2) (atn (real_div (real_of_num 1) (real_of_num 2))))
    (ln (real_div (real_of_num 5) (real_of_num 4))))))) =
    (real_of_num 0)
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
     (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 6))))) sums
    pi [220]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC
  [REAL_ARITH (parse_term "l1 + l2 + a + y - l3 = (l1 + l2 - l3) + a + y")]),76,219;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 1))
    (real_of_num (8 * n + 1)))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 4))
    (real_of_num (8 * n + 4)))))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 5))
    (real_of_num (8 * n + 5))))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 6))
    (real_of_num (8 * n + 6))))))
    (real_add (ln (real_div (real_of_num 1) (real_of_num 4)))
    (real_add (ln (real_of_num 5))
    (real_add (real_mul (real_of_num 2) (atn (real_of_num 2)))
    (real_add (real_mul (real_of_num 2) (atn (real_of_num 0)))
    (real_sub
    (real_mul (real_of_num 2) (atn (real_div (real_of_num 1) (real_of_num 2))))
    (ln (real_div (real_of_num 5) (real_of_num 4)))))))) =
    (real_of_num 0)
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
     (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 6))))) sums
    pi [221]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ATN_0; REAL_MUL_RZERO; REAL_ADD_LID]),76,220;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 1))
    (real_of_num (8 * n + 1)))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 4))
    (real_of_num (8 * n + 4)))))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 5))
    (real_of_num (8 * n + 5))))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 6))
    (real_of_num (8 * n + 6))))))
    (real_add
    (ln
    (real_pow (real_sub (real_inv (sqrt (real_of_num 2))) (real_of_num 1)) 2))
    (real_add
    (ln
    (real_pow (real_add (real_inv (sqrt (real_of_num 2))) (real_of_num 1)) 2))
    (real_add (ln (real_of_num 5))
    (real_add (real_mul (real_of_num 2) (atn (real_of_num 2)))
    (real_add (real_mul (real_of_num 2) (atn (real_of_num 0)))
    (real_sub
    (real_mul (real_of_num 2) (atn (real_div (real_of_num 1) (real_of_num 2))))
    (ln (real_div (real_of_num 5) (real_of_num 4))))))))) =
    (real_of_num 0)
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
     (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 6))))) sums
    pi [222] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "!other. ln((inv (sqrt (&2)) - &1) pow 2) +\n            ln((inv (sqrt (&2)) + &1) pow 2) + other =\n            ln(&1 / &4) + other")
  (fun th -> ONCE_REWRITE_TAC [th])),76,106,221;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 1))
    (real_of_num (8 * n + 1)))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 4))
    (real_of_num (8 * n + 4)))))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 5))
    (real_of_num (8 * n + 5))))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 6))
    (real_of_num (8 * n + 6))))))
    (real_add
    (ln
    (real_pow (real_sub (real_inv (sqrt (real_of_num 2))) (real_of_num 1)) 2))
    (real_add
    (ln
    (real_pow (real_add (real_inv (sqrt (real_of_num 2))) (real_of_num 1)) 2))
    (real_add
    (ln
    (real_div
    (real_add (real_div (real_of_num 1) (real_of_num 2))
    (real_add (real_of_num 1) (real_of_num 1)))
    (real_add
    (real_sub (real_div (real_of_num 1) (real_of_num 2)) (real_of_num 1))
    (real_of_num 1))))
    (real_add
    (real_mul (real_of_num 2) (atn (real_add (real_of_num 1) (real_of_num 1))))
    (real_add
    (real_mul (real_of_num 2) (atn (real_sub (real_of_num 1) (real_of_num 1))))
    (real_sub
    (real_mul (real_of_num 2) (atn (real_div (real_of_num 1) (real_of_num 2))))
    (ln
    (real_add (real_pow (real_div (real_of_num 1) (real_of_num 2)) 2)
    (real_of_num 1))))))))) =
    (real_of_num 0)
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
     (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 6))))) sums
    pi [223]
      by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),76,222;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 1))
    (real_of_num (8 * n + 1)))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 4))
    (real_of_num (8 * n + 4)))))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 5))
    (real_of_num (8 * n + 5))))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 6))
    (real_of_num (8 * n + 6))))))
    (real_add
    (ln
    (real_pow (real_sub (real_inv (sqrt (real_of_num 2))) (real_of_num 1)) 2))
    (real_add
    (ln
    (real_pow (real_add (real_inv (sqrt (real_of_num 2))) (real_of_num 1)) 2))
    (real_add
    (ln
    (real_div
    (real_add (real_pow (real_inv (sqrt (real_of_num 2))) 2)
    (real_add (real_of_num 1) (real_of_num 1)))
    (real_add
    (real_sub (real_pow (real_inv (sqrt (real_of_num 2))) 2) (real_of_num 1))
    (real_of_num 1))))
    (real_add
    (real_mul (real_of_num 2) (atn (real_add (real_of_num 1) (real_of_num 1))))
    (real_add
    (real_mul (real_of_num 2) (atn (real_sub (real_of_num 1) (real_of_num 1))))
    (real_sub
    (real_mul (real_of_num 2)
    (atn (real_pow (real_inv (sqrt (real_of_num 2))) 2)))
    (ln
    (real_add (real_pow (real_pow (real_inv (sqrt (real_of_num 2))) 2) 2)
    (real_of_num 1))))))))) =
    (real_of_num 0)
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
     (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 6))))) sums
    pi [224]
      by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "inv(sqrt(&2)) pow 2 = &1 / &2") SUBST1_TAC),76,105,223;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 1))
    (real_of_num (8 * n + 1)))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 4))
    (real_of_num (8 * n + 4)))))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 5))
    (real_of_num (8 * n + 5))))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 6))
    (real_of_num (8 * n + 6))))))
    (real_add
    (ln
    (real_pow (real_sub (real_inv (sqrt (real_of_num 2))) (real_of_num 1)) 2))
    (real_add
    (ln
    (real_pow (real_add (real_inv (sqrt (real_of_num 2))) (real_of_num 1)) 2))
    (real_add
    (ln
    (real_div
    (real_add (real_pow (real_inv (sqrt (real_of_num 2))) 2)
    (real_add (real_of_num 1) (real_of_num 1)))
    (real_add
    (real_sub (real_pow (real_inv (sqrt (real_of_num 2))) 2) (real_of_num 1))
    (real_of_num 1))))
    (real_add
    (real_mul (real_of_num 2) (atn (real_add (real_of_num 1) (real_of_num 1))))
    (real_add
    (real_mul (real_of_num 2) (atn (real_sub (real_of_num 1) (real_of_num 1))))
    (real_sub
    (real_mul (real_of_num 2)
    (atn (real_pow (real_inv (sqrt (real_of_num 2))) 2)))
    (ln
    (real_add (real_pow (real_inv (sqrt (real_of_num 2))) 4) (real_of_num 1))))))))) =
    (real_of_num 0)
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
     (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 6))))) sums
    pi [225] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "inv(sqrt(&2)) pow 4 = inv(sqrt(&2)) pow 2 pow 2")
  SUBST1_TAC),76,102,224;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 1))
    (real_of_num (8 * n + 1)))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 4))
    (real_of_num (8 * n + 4)))))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 5))
    (real_of_num (8 * n + 5))))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 6))
    (real_of_num (8 * n + 6))))))
    (real_add
    (ln
    (real_pow (real_sub (real_inv (sqrt (real_of_num 2))) (real_of_num 1)) 2))
    (real_add
    (ln
    (real_pow (real_add (real_inv (sqrt (real_of_num 2))) (real_of_num 1)) 2))
    (real_add
    (ln
    (real_div
    (real_add (real_pow (real_inv (sqrt (real_of_num 2))) 2)
    (real_add
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2)))
    (real_of_num 1)))
    (real_add
    (real_sub (real_pow (real_inv (sqrt (real_of_num 2))) 2)
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2))))
    (real_of_num 1))))
    (real_add
    (real_mul (real_of_num 2)
    (atn
    (real_add
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2)))
    (real_of_num 1))))
    (real_add
    (real_mul (real_of_num 2)
    (atn
    (real_sub
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2)))
    (real_of_num 1))))
    (real_sub
    (real_mul (real_of_num 2)
    (atn (real_pow (real_inv (sqrt (real_of_num 2))) 2)))
    (ln
    (real_add (real_pow (real_inv (sqrt (real_of_num 2))) 4) (real_of_num 1))))))))) =
    (real_of_num 0)
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
     (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 6))))) sums
    pi [226] by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC
  [REAL_MUL_LINV;
  REAL_LT_IMP_NZ;
  REAL_LT_INV_EQ;
  SQRT_POS_LT;
  REAL_OF_NUM_LT;
  ARITH_LE;
  ARITH_LT]),76,225;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 1))
    (real_of_num (8 * n + 1)))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 4))
    (real_of_num (8 * n + 4)))))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 5))
    (real_of_num (8 * n + 5))))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 6))
    (real_of_num (8 * n + 6))))))
    (real_add
    (ln
    (real_pow (real_sub (real_inv (sqrt (real_of_num 2))) (real_of_num 1)) 2))
    (real_add
    (ln
    (real_pow (real_add (real_inv (sqrt (real_of_num 2))) (real_of_num 1)) 2))
    (real_add
    (ln
    (real_div
    (real_add (real_pow (real_inv (sqrt (real_of_num 2))) 2)
    (real_add
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2)))
    (real_of_num 1)))
    (real_add
    (real_sub (real_pow (real_inv (sqrt (real_of_num 2))) 2)
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2))))
    (real_of_num 1))))
    (real_add
    (real_mul (real_of_num 2)
    (atn
    (real_add
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2)))
    (real_of_num 1))))
    (real_add
    (real_mul (real_of_num 2)
    (atn
    (real_sub
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2)))
    (real_of_num 1))))
    (real_sub
    (real_mul (real_of_num 2)
    (atn (real_pow (real_inv (sqrt (real_of_num 2))) 2)))
    (ln
    (real_add (real_pow (real_inv (sqrt (real_of_num 2))) 4) (real_of_num 1))))))))) =
    real_sub (real_of_num 0)
    (real_add (real_of_num 0)
    (real_add (real_of_num 0)
    (real_add (real_of_num 0)
    (real_sub (real_mul (real_of_num 2) (real_of_num 0)) (real_of_num 0)))))
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
     (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 6))))) sums
    pi [227]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_MUL_RZERO; REAL_ADD_LID; REAL_SUB_REFL]),76,226;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 1))
    (real_of_num (8 * n + 1)))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 4))
    (real_of_num (8 * n + 4)))))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 5))
    (real_of_num (8 * n + 5))))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 6))
    (real_of_num (8 * n + 6))))))
    (real_add
    (ln
    (real_pow (real_sub (real_inv (sqrt (real_of_num 2))) (real_of_num 1)) 2))
    (real_add
    (ln
    (real_pow (real_add (real_inv (sqrt (real_of_num 2))) (real_of_num 1)) 2))
    (real_add
    (ln
    (real_div
    (real_add (real_pow (real_inv (sqrt (real_of_num 2))) 2)
    (real_add
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2)))
    (real_of_num 1)))
    (real_add
    (real_sub (real_pow (real_inv (sqrt (real_of_num 2))) 2)
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2))))
    (real_of_num 1))))
    (real_add
    (real_mul (real_of_num 2)
    (atn
    (real_add
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2)))
    (real_of_num 1))))
    (real_add
    (real_mul (real_of_num 2)
    (atn
    (real_sub
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2)))
    (real_of_num 1))))
    (real_sub
    (real_mul (real_of_num 2)
    (atn (real_pow (real_inv (sqrt (real_of_num 2))) 2)))
    (ln
    (real_add (real_pow (real_inv (sqrt (real_of_num 2))) 4) (real_of_num 1))))))))) =
    real_sub (suminf (\n. (real_of_num 0)))
    (real_add (real_of_num 0)
    (real_add (real_of_num 0)
    (real_add (real_of_num 0)
    (real_sub (real_mul (real_of_num 2) (real_of_num 0)) (real_of_num 0)))))
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
     (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 6))))) sums
    pi [228]
      by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "suminf (\\n. &0) = &0") SUBST1_TAC),76,101,227;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 1))
    (real_of_num (8 * n + 1)))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 4))
    (real_of_num (8 * n + 4)))))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 5))
    (real_of_num (8 * n + 5))))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 6))
    (real_of_num (8 * n + 6))))))
    (real_add
    (ln
    (real_pow (real_sub (real_inv (sqrt (real_of_num 2))) (real_of_num 1)) 2))
    (real_add
    (ln
    (real_pow (real_add (real_inv (sqrt (real_of_num 2))) (real_of_num 1)) 2))
    (real_add
    (ln
    (real_div
    (real_add (real_pow (real_inv (sqrt (real_of_num 2))) 2)
    (real_add
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2)))
    (real_of_num 1)))
    (real_add
    (real_sub (real_pow (real_inv (sqrt (real_of_num 2))) 2)
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2))))
    (real_of_num 1))))
    (real_add
    (real_mul (real_of_num 2)
    (atn
    (real_add
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2)))
    (real_of_num 1))))
    (real_add
    (real_mul (real_of_num 2)
    (atn
    (real_sub
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2)))
    (real_of_num 1))))
    (real_sub
    (real_mul (real_of_num 2)
    (atn (real_pow (real_inv (sqrt (real_of_num 2))) 2)))
    (ln
    (real_add (real_pow (real_inv (sqrt (real_of_num 2))) 4) (real_of_num 1))))))))) =
    real_sub (suminf (\n. (real_of_num 0)))
    (real_add (real_of_num 0)
    (real_add (real_of_num 0)
    (real_add (real_of_num 0)
    (real_add (real_mul (real_of_num 2) (real_div pi (real_of_num 4)))
    (real_add (real_mul (real_of_num 2) (real_neg (real_div pi (real_of_num 4))))
    (real_sub (real_mul (real_of_num 2) (real_of_num 0)) (real_of_num 0)))))))
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
     (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 6))))) sums
    pi [229]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "a * b + a * --b + c = c")]),76,228;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 1))
    (real_of_num (8 * n + 1)))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 4))
    (real_of_num (8 * n + 4)))))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 5))
    (real_of_num (8 * n + 5))))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 6))
    (real_of_num (8 * n + 6))))))
    (real_add
    (ln
    (real_pow (real_sub (real_inv (sqrt (real_of_num 2))) (real_of_num 1)) 2))
    (real_add
    (ln
    (real_pow (real_add (real_inv (sqrt (real_of_num 2))) (real_of_num 1)) 2))
    (real_add
    (ln
    (real_div
    (real_add (real_pow (real_inv (sqrt (real_of_num 2))) 2)
    (real_add
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2)))
    (real_of_num 1)))
    (real_add
    (real_sub (real_pow (real_inv (sqrt (real_of_num 2))) 2)
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2))))
    (real_of_num 1))))
    (real_add
    (real_mul (real_of_num 2)
    (atn
    (real_add
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2)))
    (real_of_num 1))))
    (real_add
    (real_mul (real_of_num 2)
    (atn
    (real_sub
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2)))
    (real_of_num 1))))
    (real_sub
    (real_mul (real_of_num 2)
    (atn (real_pow (real_inv (sqrt (real_of_num 2))) 2)))
    (ln
    (real_add (real_pow (real_inv (sqrt (real_of_num 2))) 4) (real_of_num 1))))))))) =
    real_sub (suminf (\n. (real_of_num 0)))
    (real_add (ln (real_of_num 1))
    (real_add (ln (real_of_num 1))
    (real_add (ln (real_of_num 1))
    (real_add (real_mul (real_of_num 2) (atn (real_of_num 1)))
    (real_add (real_mul (real_of_num 2) (atn (real_neg (real_of_num 1))))
    (real_sub (real_mul (real_of_num 2) (atn (real_of_num 0)))
    (ln (real_of_num 1))))))))
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
     (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 6))))) sums
    pi [230]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_DIV_1; LN_1; ATN_1; ATN_NEG; ATN_0]),76,229;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 1))
    (real_of_num (8 * n + 1)))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 4))
    (real_of_num (8 * n + 4)))))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 5))
    (real_of_num (8 * n + 5))))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 6))
    (real_of_num (8 * n + 6))))))
    (real_add
    (ln
    (real_pow (real_sub (real_inv (sqrt (real_of_num 2))) (real_of_num 1)) 2))
    (real_add
    (ln
    (real_pow (real_add (real_inv (sqrt (real_of_num 2))) (real_of_num 1)) 2))
    (real_add
    (ln
    (real_div
    (real_add (real_pow (real_inv (sqrt (real_of_num 2))) 2)
    (real_add
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2)))
    (real_of_num 1)))
    (real_add
    (real_sub (real_pow (real_inv (sqrt (real_of_num 2))) 2)
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2))))
    (real_of_num 1))))
    (real_add
    (real_mul (real_of_num 2)
    (atn
    (real_add
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2)))
    (real_of_num 1))))
    (real_add
    (real_mul (real_of_num 2)
    (atn
    (real_sub
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2)))
    (real_of_num 1))))
    (real_sub
    (real_mul (real_of_num 2)
    (atn (real_pow (real_inv (sqrt (real_of_num 2))) 2)))
    (ln
    (real_add (real_pow (real_inv (sqrt (real_of_num 2))) 4) (real_of_num 1))))))))) =
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub (real_sub (real_of_num 0) (real_of_num 0)) (real_of_num 0))
    (real_of_num 0)))
    (real_add (ln (real_pow (real_sub (real_of_num 0) (real_of_num 1)) 2))
    (real_add (ln (real_pow (real_of_num 1) 2))
    (real_add
    (ln
    (real_div (real_of_num 1)
    (real_add (real_sub (real_of_num 0) (real_of_num 0)) (real_of_num 1))))
    (real_add (real_mul (real_of_num 2) (atn (real_of_num 1)))
    (real_add
    (real_mul (real_of_num 2) (atn (real_sub (real_of_num 0) (real_of_num 1))))
    (real_sub (real_mul (real_of_num 2) (atn (real_of_num 0)))
    (ln (real_of_num 1))))))))
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
     (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 6))))) sums
    pi [231]
      by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),76,230;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_mul (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 1))
    (real_inv (real_of_num (8 * n + 1))))))
    (real_mul (real_of_num 8)
    (real_mul (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 4))
    (real_inv (real_of_num (8 * n + 4))))))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_mul (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 5))
    (real_inv (real_of_num (8 * n + 5)))))))
    (real_mul (real_of_num 8)
    (real_mul (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 6))
    (real_inv (real_of_num (8 * n + 6)))))))
    (real_add
    (ln
    (real_pow (real_sub (real_inv (sqrt (real_of_num 2))) (real_of_num 1)) 2))
    (real_add
    (ln
    (real_pow (real_add (real_inv (sqrt (real_of_num 2))) (real_of_num 1)) 2))
    (real_add
    (ln
    (real_mul
    (real_add (real_pow (real_inv (sqrt (real_of_num 2))) 2)
    (real_add
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2)))
    (real_of_num 1)))
    (real_inv
    (real_add
    (real_sub (real_pow (real_inv (sqrt (real_of_num 2))) 2)
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2))))
    (real_of_num 1)))))
    (real_add
    (real_mul (real_of_num 2)
    (atn
    (real_add
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2)))
    (real_of_num 1))))
    (real_add
    (real_mul (real_of_num 2)
    (atn
    (real_sub
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2)))
    (real_of_num 1))))
    (real_sub
    (real_mul (real_of_num 2)
    (atn (real_pow (real_inv (sqrt (real_of_num 2))) 2)))
    (ln
    (real_add (real_pow (real_inv (sqrt (real_of_num 2))) 4) (real_of_num 1))))))))) =
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub (real_sub (real_of_num 0) (real_of_num 0)) (real_of_num 0))
    (real_of_num 0)))
    (real_add (ln (real_pow (real_sub (real_of_num 0) (real_of_num 1)) 2))
    (real_add (ln (real_pow (real_add (real_of_num 0) (real_of_num 1)) 2))
    (real_add
    (ln
    (real_mul
    (real_add (real_of_num 0) (real_add (real_of_num 0) (real_of_num 1)))
    (real_inv
    (real_add (real_sub (real_of_num 0) (real_of_num 0)) (real_of_num 1)))))
    (real_add
    (real_mul (real_of_num 2) (atn (real_add (real_of_num 0) (real_of_num 1))))
    (real_add
    (real_mul (real_of_num 2) (atn (real_sub (real_of_num 0) (real_of_num 1))))
    (real_sub (real_mul (real_of_num 2) (atn (real_of_num 0)))
    (ln (real_add (real_of_num 0) (real_of_num 1)))))))))
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub
      (real_mul (real_of_num 4) (real_inv (real_of_num (8 * n + 1))))
     (real_mul (real_of_num 2) (real_inv (real_of_num (8 * n + 4)))))
    (real_mul (real_of_num 1) (real_inv (real_of_num (8 * n + 5)))))
    (real_mul (real_of_num 1) (real_inv (real_of_num (8 * n + 6)))))) sums
    pi [232]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM real_div; REAL_ADD_LID; REAL_ADD_RID]),76,231;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 1))
    (real_of_num (8 * n + 1)))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 4))
    (real_of_num (8 * n + 4)))))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 5))
    (real_of_num (8 * n + 5))))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 6))
    (real_of_num (8 * n + 6))))))
    (real_add
    (ln
    (real_pow (real_sub (real_inv (sqrt (real_of_num 2))) (real_of_num 1)) 2))
    (real_add
    (ln
    (real_pow (real_add (real_inv (sqrt (real_of_num 2))) (real_of_num 1)) 2))
    (real_add
    (ln
    (real_div
    (real_add (real_pow (real_inv (sqrt (real_of_num 2))) 2)
    (real_add
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2)))
    (real_of_num 1)))
    (real_add
    (real_sub (real_pow (real_inv (sqrt (real_of_num 2))) 2)
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2))))
    (real_of_num 1))))
    (real_add
    (real_mul (real_of_num 2)
    (atn
    (real_add
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2)))
    (real_of_num 1))))
    (real_add
    (real_mul (real_of_num 2)
    (atn
    (real_sub
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2)))
    (real_of_num 1))))
    (real_sub
    (real_mul (real_of_num 2)
    (atn (real_pow (real_inv (sqrt (real_of_num 2))) 2)))
    (ln
    (real_add (real_pow (real_inv (sqrt (real_of_num 2))) 4) (real_of_num 1))))))))) =
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_of_num 0) (real_of_num (8 * n + 1)))))
    (real_mul (real_of_num 8)
    (real_div (real_of_num 0) (real_of_num (8 * n + 4)))))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_of_num 0) (real_of_num (8 * n + 5))))))
    (real_mul (real_of_num 8)
    (real_div (real_of_num 0) (real_of_num (8 * n + 6))))))
    (real_add (ln (real_pow (real_sub (real_of_num 0) (real_of_num 1)) 2))
    (real_add (ln (real_pow (real_add (real_of_num 0) (real_of_num 1)) 2))
    (real_add
    (ln
    (real_div
    (real_add (real_of_num 0)
    (real_add (real_mul (real_of_num 0) (sqrt (real_of_num 2)))
    (real_of_num 1)))
    (real_add
    (real_sub (real_of_num 0)
    (real_mul (real_of_num 0) (sqrt (real_of_num 2))))
    (real_of_num 1))))
    (real_add
    (real_mul (real_of_num 2)
    (atn
    (real_add (real_mul (real_of_num 0) (sqrt (real_of_num 2))) (real_of_num 1))))
    (real_add
    (real_mul (real_of_num 2)
    (atn
    (real_sub (real_mul (real_of_num 0) (sqrt (real_of_num 2))) (real_of_num 1))))
    (real_sub (real_mul (real_of_num 2) (atn (real_of_num 0)))
    (ln (real_add (real_of_num 0) (real_of_num 1)))))))))
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
     (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 6))))) sums
    pi [233]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [real_div; REAL_MUL_LZERO; REAL_MUL_RZERO]),76,232;
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 1))
    (real_of_num (8 * n + 1)))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 4))
    (real_of_num (8 * n + 4)))))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 5))
    (real_of_num (8 * n + 5))))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_inv (sqrt (real_of_num 2))) (8 * n + 6))
    (real_of_num (8 * n + 6))))))
    (real_add
    (ln
    (real_pow (real_sub (real_inv (sqrt (real_of_num 2))) (real_of_num 1)) 2))
    (real_add
    (ln
    (real_pow (real_add (real_inv (sqrt (real_of_num 2))) (real_of_num 1)) 2))
    (real_add
    (ln
    (real_div
    (real_add (real_pow (real_inv (sqrt (real_of_num 2))) 2)
    (real_add
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2)))
    (real_of_num 1)))
    (real_add
    (real_sub (real_pow (real_inv (sqrt (real_of_num 2))) 2)
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2))))
    (real_of_num 1))))
    (real_add
    (real_mul (real_of_num 2)
    (atn
    (real_add
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2)))
    (real_of_num 1))))
    (real_add
    (real_mul (real_of_num 2)
    (atn
    (real_sub
    (real_mul (real_inv (sqrt (real_of_num 2))) (sqrt (real_of_num 2)))
    (real_of_num 1))))
    (real_sub
    (real_mul (real_of_num 2)
    (atn (real_pow (real_inv (sqrt (real_of_num 2))) 2)))
    (ln
    (real_add (real_pow (real_inv (sqrt (real_of_num 2))) 4) (real_of_num 1))))))))) =
    real_sub
    (suminf
    (\n.
    real_sub
    (real_sub
    (real_sub
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_of_num 0) (8 * n + 1))
    (real_of_num (8 * n + 1)))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_of_num 0) (8 * n + 4))
    (real_of_num (8 * n + 4)))))
    (real_mul (real_of_num 4)
    (real_mul (sqrt (real_of_num 2))
    (real_div (real_pow (real_of_num 0) (8 * n + 5))
    (real_of_num (8 * n + 5))))))
    (real_mul (real_of_num 8)
    (real_div (real_pow (real_of_num 0) (8 * n + 6))
    (real_of_num (8 * n + 6))))))
    (real_add (ln (real_pow (real_sub (real_of_num 0) (real_of_num 1)) 2))
    (real_add (ln (real_pow (real_add (real_of_num 0) (real_of_num 1)) 2))
    (real_add
    (ln
    (real_div
    (real_add (real_pow (real_of_num 0) 2)
    (real_add (real_mul (real_of_num 0) (sqrt (real_of_num 2)))
    (real_of_num 1)))
    (real_add
    (real_sub (real_pow (real_of_num 0) 2)
    (real_mul (real_of_num 0) (sqrt (real_of_num 2))))
    (real_of_num 1))))
    (real_add
    (real_mul (real_of_num 2)
    (atn
    (real_add (real_mul (real_of_num 0) (sqrt (real_of_num 2))) (real_of_num 1))))
    (real_add
    (real_mul (real_of_num 2)
    (atn
    (real_sub (real_mul (real_of_num 0) (sqrt (real_of_num 2))) (real_of_num 1))))
    (real_sub (real_mul (real_of_num 2) (atn (real_pow (real_of_num 0) 2)))
    (ln (real_add (real_pow (real_of_num 0) 4) (real_of_num 1)))))))))
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
     (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 6))))) sums
    pi [234] by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC
  [snd (EQ_IMP_RULE (SPEC_ALL REAL_POW_EQ_0));
  ARITH_RULE (parse_term "~(b = 0) ==> ~(a + b = 0)");
  ARITH_EQ]),76,233;
    (real_lt (real_of_num 0) (real_inv (sqrt (real_of_num 2))) /\
    (!x.
    real_le (real_of_num 0) x /\
    real_le x (real_inv (sqrt (real_of_num 2)))
    ==> ((\x.
          real_sub
          (suminf
          (\n.
               real_sub
               (real_sub
                (real_sub
                 (real_mul (real_of_num 4)
                 (real_mul (sqrt (real_of_num 2))
                 (real_div (real_pow x (8 * n + 1))
                 (real_of_num (8 * n + 1)))))
                (real_mul (real_of_num 8)
                (real_div (real_pow x (8 * n + 4))
                (real_of_num (8 * n + 4)))))
               (real_mul (real_of_num 4)
               (real_mul (sqrt (real_of_num 2))
               (real_div (real_pow x (8 * n + 5))
               (real_of_num (8 * n + 5))))))
               (real_mul (real_of_num 8)
               (real_div (real_pow x (8 * n + 6))
               (real_of_num (8 * n + 6))))))
          (real_add (ln (real_pow (real_sub x (real_of_num 1)) 2))
          (real_add (ln (real_pow (real_add x (real_of_num 1)) 2))
          (real_add
           (ln
           (real_div
            (real_add (real_pow x 2)
            (real_add (real_mul x (sqrt (real_of_num 2)))
            (real_of_num 1)))
           (real_add
            (real_sub (real_pow x 2)
            (real_mul x (sqrt (real_of_num 2))))
           (real_of_num 1))))
          (real_add
           (real_mul (real_of_num 2)
           (atn
           (real_add (real_mul x (sqrt (real_of_num 2)))
           (real_of_num 1))))
          (real_add
           (real_mul (real_of_num 2)
           (atn
           (real_sub (real_mul x (sqrt (real_of_num 2)))
           (real_of_num 1))))
          (real_sub (real_mul (real_of_num 2) (atn (real_pow x 2)))
          (ln (real_add (real_pow x 4) (real_of_num 1)))))))))) diffl
     (real_of_num 0))
    x)
    ==> (\x.
    real_sub
    (suminf
    (\n.
         real_sub
         (real_sub
          (real_sub
           (real_mul (real_of_num 4)
           (real_mul (sqrt (real_of_num 2))
           (real_div (real_pow x (8 * n + 1))
           (real_of_num (8 * n + 1)))))
          (real_mul (real_of_num 8)
          (real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))))
         (real_mul (real_of_num 4)
         (real_mul (sqrt (real_of_num 2))
         (real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))))
         (real_mul (real_of_num 8)
         (real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6))))))
    (real_add (ln (real_pow (real_sub x (real_of_num 1)) 2))
    (real_add (ln (real_pow (real_add x (real_of_num 1)) 2))
    (real_add
     (ln
     (real_div
      (real_add (real_pow x 2)
      (real_add (real_mul x (sqrt (real_of_num 2))) (real_of_num 1)))
     (real_add
      (real_sub (real_pow x 2) (real_mul x (sqrt (real_of_num 2))))
     (real_of_num 1))))
    (real_add
     (real_mul (real_of_num 2)
     (atn
     (real_add (real_mul x (sqrt (real_of_num 2))) (real_of_num 1))))
    (real_add
     (real_mul (real_of_num 2)
     (atn
     (real_sub (real_mul x (sqrt (real_of_num 2))) (real_of_num 1))))
    (real_sub (real_mul (real_of_num 2) (atn (real_pow x 2)))
    (ln (real_add (real_pow x 4) (real_of_num 1))))))))))
    (real_inv (sqrt (real_of_num 2))) =
    (\x.
    real_sub
    (suminf
    (\n.
         real_sub
         (real_sub
          (real_sub
           (real_mul (real_of_num 4)
           (real_mul (sqrt (real_of_num 2))
           (real_div (real_pow x (8 * n + 1))
           (real_of_num (8 * n + 1)))))
          (real_mul (real_of_num 8)
          (real_div (real_pow x (8 * n + 4)) (real_of_num (8 * n + 4)))))
         (real_mul (real_of_num 4)
         (real_mul (sqrt (real_of_num 2))
         (real_div (real_pow x (8 * n + 5)) (real_of_num (8 * n + 5))))))
         (real_mul (real_of_num 8)
         (real_div (real_pow x (8 * n + 6)) (real_of_num (8 * n + 6))))))
    (real_add (ln (real_pow (real_sub x (real_of_num 1)) 2))
    (real_add (ln (real_pow (real_add x (real_of_num 1)) 2))
    (real_add
     (ln
     (real_div
      (real_add (real_pow x 2)
      (real_add (real_mul x (sqrt (real_of_num 2))) (real_of_num 1)))
     (real_add
      (real_sub (real_pow x 2) (real_mul x (sqrt (real_of_num 2))))
     (real_of_num 1))))
    (real_add
     (real_mul (real_of_num 2)
     (atn
     (real_add (real_mul x (sqrt (real_of_num 2))) (real_of_num 1))))
    (real_add
     (real_mul (real_of_num 2)
     (atn
     (real_sub (real_mul x (sqrt (real_of_num 2))) (real_of_num 1))))
    (real_sub (real_mul (real_of_num 2) (atn (real_pow x 2)))
    (ln (real_add (real_pow x 4) (real_of_num 1))))))))))
    (real_of_num 0))
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
     (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 6))))) sums
    pi [235] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 2 (W
  ((o) ((o) (C SUBGOAL_THEN (fun th -> REWRITE_TAC [th])) (funpow 2 lhand))
     snd))),76,98,234;
    (!a b.
    real_lt a b /\
    (!x.
    real_le a x /\ real_le x b
    ==> ((\x.
              real_sub
              (suminf
              (\n.
                   real_sub
                   (real_sub
                    (real_sub
                     (real_mul (real_of_num 4)
                     (real_mul (sqrt (real_of_num 2))
                     (real_div (real_pow x (8 * n + 1))
                     (real_of_num (8 * n + 1)))))
                    (real_mul (real_of_num 8)
                    (real_div (real_pow x (8 * n + 4))
                    (real_of_num (8 * n + 4)))))
                   (real_mul (real_of_num 4)
                   (real_mul (sqrt (real_of_num 2))
                   (real_div (real_pow x (8 * n + 5))
                   (real_of_num (8 * n + 5))))))
                   (real_mul (real_of_num 8)
                   (real_div (real_pow x (8 * n + 6))
                   (real_of_num (8 * n + 6))))))
              (real_add (ln (real_pow (real_sub x (real_of_num 1)) 2))
              (real_add (ln (real_pow (real_add x (real_of_num 1)) 2))
              (real_add
               (ln
               (real_div
                (real_add (real_pow x 2)
                (real_add (real_mul x (sqrt (real_of_num 2)))
                (real_of_num 1)))
               (real_add
                (real_sub (real_pow x 2)
                (real_mul x (sqrt (real_of_num 2))))
               (real_of_num 1))))
              (real_add
               (real_mul (real_of_num 2)
               (atn
               (real_add (real_mul x (sqrt (real_of_num 2)))
               (real_of_num 1))))
              (real_add
               (real_mul (real_of_num 2)
               (atn
               (real_sub (real_mul x (sqrt (real_of_num 2)))
               (real_of_num 1))))
              (real_sub (real_mul (real_of_num 2) (atn (real_pow x 2)))
              (ln (real_add (real_pow x 4) (real_of_num 1)))))))))) diffl
         (real_of_num 0))
        x)
    ==> (\x.
        real_sub
        (suminf
        (\n.
             real_sub
             (real_sub
              (real_sub
               (real_mul (real_of_num 4)
               (real_mul (sqrt (real_of_num 2))
               (real_div (real_pow x (8 * n + 1))
               (real_of_num (8 * n + 1)))))
              (real_mul (real_of_num 8)
              (real_div (real_pow x (8 * n + 4))
              (real_of_num (8 * n + 4)))))
             (real_mul (real_of_num 4)
             (real_mul (sqrt (real_of_num 2))
             (real_div (real_pow x (8 * n + 5))
             (real_of_num (8 * n + 5))))))
             (real_mul (real_of_num 8)
             (real_div (real_pow x (8 * n + 6))
             (real_of_num (8 * n + 6))))))
        (real_add (ln (real_pow (real_sub x (real_of_num 1)) 2))
        (real_add (ln (real_pow (real_add x (real_of_num 1)) 2))
        (real_add
         (ln
         (real_div
          (real_add (real_pow x 2)
          (real_add (real_mul x (sqrt (real_of_num 2)))
          (real_of_num 1)))
         (real_add
          (real_sub (real_pow x 2) (real_mul x (sqrt (real_of_num 2))))
         (real_of_num 1))))
        (real_add
         (real_mul (real_of_num 2)
         (atn
         (real_add (real_mul x (sqrt (real_of_num 2))) (real_of_num 1))))
        (real_add
         (real_mul (real_of_num 2)
         (atn
         (real_sub (real_mul x (sqrt (real_of_num 2))) (real_of_num 1))))
        (real_sub (real_mul (real_of_num 2) (atn (real_pow x 2)))
        (ln (real_add (real_pow x 4) (real_of_num 1))))))))))
    b =
    (\x.
        real_sub
        (suminf
        (\n.
             real_sub
             (real_sub
              (real_sub
               (real_mul (real_of_num 4)
               (real_mul (sqrt (real_of_num 2))
               (real_div (real_pow x (8 * n + 1))
               (real_of_num (8 * n + 1)))))
              (real_mul (real_of_num 8)
              (real_div (real_pow x (8 * n + 4))
              (real_of_num (8 * n + 4)))))
             (real_mul (real_of_num 4)
             (real_mul (sqrt (real_of_num 2))
             (real_div (real_pow x (8 * n + 5))
             (real_of_num (8 * n + 5))))))
             (real_mul (real_of_num 8)
             (real_div (real_pow x (8 * n + 6))
             (real_of_num (8 * n + 6))))))
        (real_add (ln (real_pow (real_sub x (real_of_num 1)) 2))
        (real_add (ln (real_pow (real_add x (real_of_num 1)) 2))
        (real_add
         (ln
         (real_div
          (real_add (real_pow x 2)
          (real_add (real_mul x (sqrt (real_of_num 2)))
          (real_of_num 1)))
         (real_add
          (real_sub (real_pow x 2) (real_mul x (sqrt (real_of_num 2))))
         (real_of_num 1))))
        (real_add
         (real_mul (real_of_num 2)
         (atn
         (real_add (real_mul x (sqrt (real_of_num 2))) (real_of_num 1))))
        (real_add
         (real_mul (real_of_num 2)
         (atn
         (real_sub (real_mul x (sqrt (real_of_num 2))) (real_of_num 1))))
        (real_sub (real_mul (real_of_num 2) (atn (real_pow x 2)))
        (ln (real_add (real_pow x 4) (real_of_num 1))))))))))
    a)
    ==> (\n.
    real_mul (real_inv (real_pow (real_of_num 16) n))
    (real_sub
    (real_sub
     (real_sub (real_div (real_of_num 4) (real_of_num (8 * n + 1)))
     (real_div (real_of_num 2) (real_of_num (8 * n + 4))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 5))))
    (real_div (real_of_num 1) (real_of_num (8 * n + 6))))) sums
    pi [236]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "&0"; parse_term "inv(sqrt(&2))"])))),76,235;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPEC
     (parse_term
        "\\x. suminf (\\n. &4 * sqrt (&2) * x pow (8 * n + 1) / &(8 * n + 1) -\n                    &8 * x pow (8 * n + 4) / &(8 * n + 4) -\n                    &4 * sqrt (&2) * x pow (8 * n + 5) / &(8 * n + 5) -\n                    &8 * x pow (8 * n + 6) / &(8 * n + 6)) -\n        (ln ((x - &1) pow 2) +\n         ln((x + &1) pow 2) +\n         ln((x pow 2 + x * sqrt (&2) + &1) /\n            (x pow 2 - x * sqrt (&2) + &1)) +\n         &2 * atn (x * sqrt (&2) + &1) +\n         &2 * atn (x * sqrt (&2) - &1) +\n         &2 * atn (x pow 2) - ln (x pow 4 + &1))")
     DIFF_ISCONST_END_SIMPLE)),76,236;
qed by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN
  (parse_term
     "!x. abs(x) < &1\n        ==> ((\\x. suminf (\\n. &4 * sqrt(&2) * x pow (8 * n + 1) / &(8 * n + 1) -\n                              &8 * x pow (8 * n + 4) / &(8 * n + 4) -\n                              &4 * sqrt(&2) * x pow (8 * n + 5) / &(8 * n + 5) -\n                              &8 * x pow (8 * n + 6) / &(8 * n + 6)))\n             diffl\n              (&4 * sqrt(&2) -\n               &8 * x pow 3 -\n               &4 * sqrt(&2) * x pow 4 -\n               &8 * x pow 5) / (&1 - x pow 8))(x)")
  ASSUME_TAC),2,75;
|miz}));;

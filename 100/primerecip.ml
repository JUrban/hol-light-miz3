(* ========================================================================= *)
(* Divergence of prime reciprocal series.                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Now load other stuff needed.                                              *)
(* ------------------------------------------------------------------------- *)

needs "100/bertrand.ml";;
needs "100/divharmonic.ml";;

(* ------------------------------------------------------------------------- *)
(* Variant of induction.                                                     *)
(* ------------------------------------------------------------------------- *)

let INDUCTION_FROM_1 = Miz3_inline.prove
 (`!P. P 0 /\ P 1 /\ (!n. 1 <= n /\ P n ==> P(SUC n)) ==> !n. P n`,
  ("@binding:100/primerecip.ml:16:4:INDUCTION_FROM_1:0", {miz|!P. (P 0 /\ P 1 /\ (forall n. 1 <= n /\ P n ==> P (SUC n))
==> (forall n. P n))
proof
  let P be num->bool;
  assume P 0 /\ P 1 /\ (forall n. 1 <= n /\ P n ==> P (SUC n)) [hyp];
  now [step]
    let n be num;
    assume P n [hyp2];
    thus P (SUC n) by ASM_MESON_TAC
      [num_CONV `1`; ARITH_RULE `n = 0 \/ 1 <= n`], hyp, hyp2;
  end;
qed by INDUCT_TAC, hyp, step;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Evaluate sums over explicit intervals.                                    *)
(* ------------------------------------------------------------------------- *)

let SUM_CONV =
  let pth = Miz3_inline.prove
   (`sum(1..1) f = f 1 /\ sum(1..SUC n) f = sum(1..n) f + f(SUC n)`,
    ("@binding:100/primerecip.ml:26:12:__miz3_local_1277:0", {miz|parameter f be num->real;
parameter n be num;
sum (1..1) f = f 1 /\ sum (1..SUC n) f = sum (1..n) f + f (SUC n) by SIMP_TAC
  [SUM_CLAUSES_NUMSEG;
  LE_0;
  ARITH_RULE `1 <= SUC n`;
  SUM_SING_NUMSEG];
|miz})) in
  let econv_0 = GEN_REWRITE_CONV I [CONJUNCT1 pth]
  and econv_1 = GEN_REWRITE_CONV I [CONJUNCT2 pth] in
  let rec sconv tm =
    (econv_0 ORELSEC
     (LAND_CONV(RAND_CONV num_CONV) THENC econv_1 THENC
      COMB2_CONV (RAND_CONV sconv) (RAND_CONV NUM_SUC_CONV))) tm in
  sconv;;

(* ------------------------------------------------------------------------- *)
(* Lower bound relative to harmonic series.                                  *)
(* ------------------------------------------------------------------------- *)

let PRIMERECIP_HARMONIC_LBOUND = Miz3_inline.prove
 (`!n. (&3 / (&16 * ln(&32))) * sum(1..n) (\i. &1 / &i) <=
       sum(1..32 EXP n) (\i. if prime(i) then &1 / &i else &0)`,
  ("@binding:100/primerecip.ml:42:4:PRIMERECIP_HARMONIC_LBOUND:0", {miz|!n. (&3 / (&16 * ln (&32)) * sum (1..n) (\i. &1 / &i) <=
sum (1..32 EXP n) (\i. if prime i then &1 / &i else &0))
proof
  &3 / (&16 * ln (&32)) * sum (1..0) (\i. &1 / &i) <=
  sum (1..32 EXP 0) (\i. if prime i then &1 / &i else &0) /\
  &3 / (&16 * ln (&32)) * sum (1..1) (\i. &1 / &i) <=
  sum (1..32 EXP 1) (\i. if prime i then &1 / &i else &0) /\
  (forall n.
       1 <= n /\
       &3 / (&16 * ln (&32)) * sum (1..n) (\i. &1 / &i) <=
       sum (1..32 EXP n) (\i. if prime i then &1 / &i else &0)
       ==> &3 / (&16 * ln (&32)) * sum (1..SUC n) (\i. &1 / &i) <=
           sum (1..32 EXP SUC n) (\i. if prime i then &1 / &i else &0)) [sufficient]
  proof
    thus &3 / (&16 * ln (&32)) * sum (1..0) (\i. &1 / &i) <=
    sum (1..32 EXP 0) (\i. if prime i then &1 / &i else &0) by (SIMP_TAC [SUM_TRIV_NUMSEG; ARITH; SUM_SING_NUMSEG; REAL_MUL_RZERO] THEN REWRITE_TAC [PRIME_1; REAL_LE_REFL]);
    thus &3 / (&16 * ln (&32)) * sum (1..1) (\i. &1 / &i) <=
    sum (1..32 EXP 1) (\i. if prime i then &1 / &i else &0) /\
    (forall n.
         1 <= n /\
         &3 / (&16 * ln (&32)) * sum (1..n) (\i. &1 / &i) <=
         sum (1..32 EXP n) (\i. if prime i then &1 / &i else &0)
         ==> &3 / (&16 * ln (&32)) * sum (1..SUC n) (\i. &1 / &i) <=
             sum (1..32 EXP SUC n) (\i. if prime i then &1 / &i else &0))
    proof
      thus &3 / (&16 * ln (&32)) * sum (1..1) (\i. &1 / &i) <=
      sum (1..32 EXP 1) (\i. if prime i then &1 / &i else &0)
      proof
        &60168147039 / &2512135399208 <= ln (&2) [sufficient56] by (REWRITE_TAC [LN_2_COMPOSITION; real_div; real_sub] THEN CONV_TAC REALCALC_REL_CONV);
        &0 < &60168147039 / &2512135399208 /\
        &60168147039 / &2512135399208 <= ln (&2) [sufficient55] by CONV_TAC REAL_RAT_REDUCE_CONV, sufficient56;
        inv (ln (&2)) <= inv (&60168147039 / &2512135399208) [sufficient54] by MATCH_MP_TAC REAL_LE_INV2, sufficient55;
        inv (ln (&2)) <= &2512135399208 / &60168147039 [sufficient53] by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_DIV], sufficient54;
        inv (ln (&2)) <= &314016924901 / &200560490130 / (&3 / &80) [sufficient52] by CONV_TAC REAL_RAT_REDUCE_CONV, sufficient53;
        inv (ln (&2)) * &3 / &80 <= &314016924901 / &200560490130 [sufficient51] by SIMP_TAC [GSYM REAL_LE_RDIV_EQ; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH], sufficient52;
        inv (ln (&2)) * (&3 * inv (&16)) * inv (&5) <=
        inv (&200560490130) * &314016924901 [sufficient50] by CONV_TAC REAL_RAT_REDUCE_CONV, sufficient51;
        ((&3 * inv (&16)) * inv (&5)) * inv (ln (&2)) <=
        &314016924901 * inv (&200560490130) [sufficient49] by ONCE_REWRITE_TAC [REAL_MUL_SYM], sufficient50;
        (&3 * inv (&16) * inv (&5) * inv (ln (&2))) * &1 <=
        &314016924901 * inv (&200560490130) [sufficient48] by REWRITE_TAC [REAL_MUL_ASSOC; REAL_MUL_RID], sufficient49;
        &3 / (&16 * ln (&2 pow 5)) * &1 <= &314016924901 / &200560490130 [sufficient47] by SIMP_TAC [LN_POW; REAL_OF_NUM_LT; ARITH; real_div; REAL_INV_MUL], sufficient48;
        &3 / (&16 * ln (&32)) * &1 <= &314016924901 / &200560490130 [sufficient46] by REWRITE_TAC [SYM (REAL_RAT_REDUCE_CONV `&2 pow 5`)], sufficient47;
        &3 / (&16 * ln (&32)) * &1 / &1 <=
        (((((((((((((((((((((((((((((((if false then &1 / &1 else &0) +
                                      (if true then &1 / &2 else &0)) +
                                     (if true then &1 / &3 else &0)) +
                                    (if false then &1 / &4 else &0)) +
                                   (if true then &1 / &5 else &0)) +
                                  (if false then &1 / &6 else &0)) +
                                 (if true then &1 / &7 else &0)) +
                                (if false then &1 / &8 else &0)) +
                               (if false then &1 / &9 else &0)) +
                              (if false then &1 / &10 else &0)) +
                             (if true then &1 / &11 else &0)) +
                            (if false then &1 / &12 else &0)) +
                           (if true then &1 / &13 else &0)) +
                          (if false then &1 / &14 else &0)) +
                         (if false then &1 / &15 else &0)) +
                        (if false then &1 / &16 else &0)) +
                       (if true then &1 / &17 else &0)) +
                      (if false then &1 / &18 else &0)) +
                     (if true then &1 / &19 else &0)) +
                    (if false then &1 / &20 else &0)) +
                   (if false then &1 / &21 else &0)) +
                  (if false then &1 / &22 else &0)) +
                 (if true then &1 / &23 else &0)) +
                (if false then &1 / &24 else &0)) +
               (if false then &1 / &25 else &0)) +
              (if false then &1 / &26 else &0)) +
             (if false then &1 / &27 else &0)) +
            (if false then &1 / &28 else &0)) +
           (if true then &1 / &29 else &0)) +
          (if false then &1 / &30 else &0)) +
         (if true then &1 / &31 else &0)) +
        (if false then &1 / &32 else &0) [sufficient45] by CONV_TAC REAL_RAT_REDUCE_CONV, sufficient46;
        &3 / (&16 * ln (&32)) * &1 / &1 <=
        (((((((((((((((((((((((((((((((if prime 1 then &1 / &1 else &0) +
                                      (if prime 2 then &1 / &2 else &0)) +
                                     (if prime 3 then &1 / &3 else &0)) +
                                    (if prime 4 then &1 / &4 else &0)) +
                                   (if prime 5 then &1 / &5 else &0)) +
                                  (if prime 6 then &1 / &6 else &0)) +
                                 (if prime 7 then &1 / &7 else &0)) +
                                (if prime 8 then &1 / &8 else &0)) +
                               (if prime 9 then &1 / &9 else &0)) +
                              (if prime 10 then &1 / &10 else &0)) +
                             (if prime 11 then &1 / &11 else &0)) +
                            (if prime 12 then &1 / &12 else &0)) +
                           (if prime 13 then &1 / &13 else &0)) +
                          (if prime 14 then &1 / &14 else &0)) +
                         (if prime 15 then &1 / &15 else &0)) +
                        (if prime 16 then &1 / &16 else &0)) +
                       (if prime 17 then &1 / &17 else &0)) +
                      (if prime 18 then &1 / &18 else &0)) +
                     (if prime 19 then &1 / &19 else &0)) +
                    (if prime 20 then &1 / &20 else &0)) +
                   (if prime 21 then &1 / &21 else &0)) +
                  (if prime 22 then &1 / &22 else &0)) +
                 (if prime 23 then &1 / &23 else &0)) +
                (if prime 24 then &1 / &24 else &0)) +
               (if prime 25 then &1 / &25 else &0)) +
              (if prime 26 then &1 / &26 else &0)) +
             (if prime 27 then &1 / &27 else &0)) +
            (if prime 28 then &1 / &28 else &0)) +
           (if prime 29 then &1 / &29 else &0)) +
          (if prime 30 then &1 / &30 else &0)) +
         (if prime 31 then &1 / &31 else &0)) +
        (if prime 32 then &1 / &32 else &0) [sufficient44] by CONV_TAC (ONCE_DEPTH_CONV PRIME_CONV), sufficient45;
        &3 / (&16 * ln (&32)) * &1 / &1 <=
        (((((((((((((((((((((((((((((((\i. if prime i then &1 / &i else &0) 1 +
                                      (\i. if prime i then &1 / &i else &0) 2) +
                                     (\i. if prime i then &1 / &i else &0) 3) +
                                    (\i. if prime i then &1 / &i else &0) 4) +
                                   (\i. if prime i then &1 / &i else &0) 5) +
                                  (\i. if prime i then &1 / &i else &0) 6) +
                                 (\i. if prime i then &1 / &i else &0) 7) +
                                (\i. if prime i then &1 / &i else &0) 8) +
                               (\i. if prime i then &1 / &i else &0) 9) +
                              (\i. if prime i then &1 / &i else &0) 10) +
                             (\i. if prime i then &1 / &i else &0) 11) +
                            (\i. if prime i then &1 / &i else &0) 12) +
                           (\i. if prime i then &1 / &i else &0) 13) +
                          (\i. if prime i then &1 / &i else &0) 14) +
                         (\i. if prime i then &1 / &i else &0) 15) +
                        (\i. if prime i then &1 / &i else &0) 16) +
                       (\i. if prime i then &1 / &i else &0) 17) +
                      (\i. if prime i then &1 / &i else &0) 18) +
                     (\i. if prime i then &1 / &i else &0) 19) +
                    (\i. if prime i then &1 / &i else &0) 20) +
                   (\i. if prime i then &1 / &i else &0) 21) +
                  (\i. if prime i then &1 / &i else &0) 22) +
                 (\i. if prime i then &1 / &i else &0) 23) +
                (\i. if prime i then &1 / &i else &0) 24) +
               (\i. if prime i then &1 / &i else &0) 25) +
              (\i. if prime i then &1 / &i else &0) 26) +
             (\i. if prime i then &1 / &i else &0) 27) +
            (\i. if prime i then &1 / &i else &0) 28) +
           (\i. if prime i then &1 / &i else &0) 29) +
          (\i. if prime i then &1 / &i else &0) 30) +
         (\i. if prime i then &1 / &i else &0) 31) +
        (\i. if prime i then &1 / &i else &0) 32 [sufficient43] by REWRITE_TAC [], sufficient44;
        &3 / (&16 * ln (&32)) * &1 / &1 <=
        sum (1..32) (\i. if prime i then &1 / &i else &0) [sufficient42] by CONV_TAC (RAND_CONV SUM_CONV), sufficient43;
      qed by REWRITE_TAC [ARITH; SUM_SING_NUMSEG], sufficient42;
      thus forall n.
          1 <= n /\
          &3 / (&16 * ln (&32)) * sum (1..n) (\i. &1 / &i) <=
          sum (1..32 EXP n) (\i. if prime i then &1 / &i else &0)
          ==> &3 / (&16 * ln (&32)) * sum (1..SUC n) (\i. &1 / &i) <=
              sum (1..32 EXP SUC n) (\i. if prime i then &1 / &i else &0)
      proof
        let n be num;
        now [sufficient2]
          assume 1 <= n [hyp];
          thus &3 / (&16 * ln (&32)) * sum (1..n) (\i. &1 / &i) <=
          sum (1..32 EXP n) (\i. if prime i then &1 / &i else &0)
          ==> &3 / (&16 * ln (&32)) * sum (1..SUC n) (\i. &1 / &i) <=
              sum (1..32 EXP SUC n) (\i. if prime i then &1 / &i else &0)
          proof
            3 <= 32 EXP n [first]
            proof
              exists n'. 3 <= n' /\ n' <= 32 EXP n [sufficient7]
              proof
                take 32 EXP 1;
              qed by (ASM_REWRITE_TAC [LE_EXP] THEN REWRITE_TAC [ARITH]), hyp;
            qed by MATCH_MP_TAC LE_TRANS, sufficient7;
            pii (32 EXP n) <= &5 * &(32 EXP n) / ln (&(32 EXP n))
            ==> &3 / (&16 * ln (&32)) * &1 / &(SUC n) <=
                sum (1..32 EXP SUC n) (\i. if prime i then &1 / &i else &0) -
                sum (1..32 EXP n) (\i. if prime i then &1 / &i else &0) [second]
            proof
              3 <= 32 EXP SUC n [first2]
              proof
                exists n'. 3 <= n' /\ n' <= 32 EXP SUC n [sufficient9]
                proof
                  take 32 EXP 1;
                  3 <= 32 EXP 1 /\
                  (if 32 = 0 then 1 = 0 ==> SUC n = 0 else 32 = 1 \/ 1 <= SUC n) [sufficient10] by (REWRITE_TAC [ARITH] THEN ARITH_TAC), hyp;
                qed by ASM_REWRITE_TAC [LE_EXP], hyp, sufficient10;
              qed by MATCH_MP_TAC LE_TRANS, sufficient9;
              &1 / &2 * &(32 EXP SUC n) / ln (&(32 EXP SUC n)) <= pii (32 EXP SUC n)
              ==> pii (32 EXP n) <= &5 * &(32 EXP n) / ln (&(32 EXP n))
              ==> &3 / (&16 * ln (&32)) * &1 / &(SUC n) <=
                  sum (1..32 EXP SUC n) (\i. if prime i then &1 / &i else &0) -
                  sum (1..32 EXP n) (\i. if prime i then &1 / &i else &0) [second2]
              proof
                &1 / &2 * &32 pow SUC n / ln (&32 pow SUC n) -
                &5 * &32 pow n / ln (&32 pow n) <=
                sum (32 EXP n + 1..32 EXP SUC n) (\p. if prime p then &1 else &0)
                ==> &3 / (&16 * ln (&32)) * &1 / &(SUC n) <=
                    sum (32 EXP n + 1..32 EXP SUC n)
                    (\i. if prime i then &1 / &i else &0) [sufficient18]
                proof
                  assume &1 / &2 * &32 pow SUC n / ln (&32 pow SUC n) -
                  &5 * &32 pow n / ln (&32 pow n) <=
                  sum (32 EXP n + 1..32 EXP SUC n) (\p. if prime p then &1 else &0) [hyp2];
                  exists y.
                      &3 / (&16 * ln (&32)) * &1 / &(SUC n) <= y /\
                      y <=
                      sum (32 EXP n + 1..32 EXP SUC n)
                      (\i. if prime i then &1 / &i else &0) [sufficient19]
                  proof
                    take inv (&32 pow SUC n) *
                    sum (32 EXP n + 1..32 EXP SUC n) (\i. if prime i then &1 else &0);
                    thus &3 / (&16 * ln (&32)) * &1 / &(SUC n) <=
                    inv (&32 pow SUC n) *
                    sum (32 EXP n + 1..32 EXP SUC n) (\i. if prime i then &1 else &0)
                    proof
                      1 <= n ==> &0 < inv (&2) * (&n + &1) /\ inv (&2) * (&n + &1) <= &n [sufficient41] by (REWRITE_TAC [GSYM REAL_OF_NUM_LE] THEN REAL_ARITH_TAC);
                      &0 < inv (&2) * (&n + &1) /\ inv (&2) * (&n + &1) <= &n [sufficient40] by MATCH_MP_TAC, sufficient41, hyp;
                      inv (&n) <= inv (inv (&2) * (&n + &1)) [sufficient39] by MATCH_MP_TAC REAL_LE_INV2, sufficient40;
                      inv (&n) <= inv (inv (&2)) * inv (&n + &1) [sufficient38] by REWRITE_TAC [GSYM REAL_INV_MUL], sufficient39;
                      &6 * &1 / (&n + &1) <= &16 / (&n + &1) - &5 / &n [sufficient37] by REWRITE_TAC
                        [real_div;
                        REAL_ARITH
                          `&6 * &1 * n1 <= &16 * n1 - &5 * n <=> n <= inv(inv(&2)) * n1`], sufficient38;
                      &0 <= &32 pow n / ln (&32) /\
                      &6 * &1 / (&n + &1) <= &16 / (&n + &1) - &5 / &n [sufficient36] by SIMP_TAC [REAL_LE_DIV; REAL_POW_LE; LN_POS; REAL_OF_NUM_LE; ARITH], hyp, sufficient37;
                      &32 pow n / ln (&32) * &6 * &1 / (&n + &1) <=
                      &32 pow n / ln (&32) * (&16 / (&n + &1) - &5 / &n) [sufficient35] by MATCH_MP_TAC REAL_LE_LMUL, sufficient36;
                      (&3 / (&16 * ln (&32)) * &1 / (&n + &1)) * &32 * &32 pow n <=
                      &32 pow n / ln (&32) * (&16 / (&n + &1) - &5 / &n) [sufficient34] by REWRITE_TAC
                        [REAL_FIELD
                           `(&3 / (&16 * l) * i) * &32 * n32 = (n32 / l) * (&6 * i)`], sufficient35;
                      (&3 / (&16 * ln (&32)) * &1 / (&n + &1)) * &32 * &32 pow n <=
                      &1 / &2 * (&32 * &32 pow n) / ((&n + &1) * ln (&32)) -
                      &5 * &32 pow n / (&n * ln (&32)) [sufficient33] by REWRITE_TAC
                        [REAL_FIELD
                           `&1 / &2 * (&32 * n32) / (n1 * l) - &5 * n32 / (n * l) =
                          (n32 / l) * (&16 / n1 - &5 / n)`], sufficient34;
                      (&3 / (&16 * ln (&32)) * &1 / &(SUC n)) * &32 pow SUC n <=
                      &1 / &2 * &32 pow SUC n / (&(SUC n) * ln (&32)) -
                      &5 * &32 pow n / (&n * ln (&32)) [sufficient32] by REWRITE_TAC [real_pow; GSYM REAL_OF_NUM_SUC], sufficient33;
                      (&3 / (&16 * ln (&32)) * &1 / &(SUC n)) * &32 pow SUC n <=
                      &1 / &2 * &32 pow SUC n / ln (&32 pow SUC n) -
                      &5 * &32 pow n / ln (&32 pow n) [sufficient31] by SIMP_TAC [LN_POW; REAL_POW_LT; REAL_OF_NUM_LT; ARITH], hyp, sufficient32;
                      (&3 / (&16 * ln (&32)) * &1 / &(SUC n)) * &32 pow SUC n <=
                      sum (32 EXP n + 1..32 EXP SUC n) (\i. if prime i then &1 else &0) [sufficient30] by FIRST_X_ASSUM
                        ((o) MATCH_MP_TAC
                           (MATCH_MP (REAL_ARITH `a <= x ==> b <= a ==> b <= x`))), hyp, hyp2, sufficient31;
                      &3 / (&16 * ln (&32)) * &1 / &(SUC n) <=
                      sum (32 EXP n + 1..32 EXP SUC n) (\i. if prime i then &1 else &0) *
                      inv (&32 pow SUC n) [sufficient29] by SIMP_TAC [GSYM real_div; REAL_POW_LT; REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; ARITH], hyp, hyp2, sufficient30;
                    qed by GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM], hyp, hyp2, sufficient29;
                    thus inv (&32 pow SUC n) *
                    sum (32 EXP n + 1..32 EXP SUC n) (\i. if prime i then &1 else &0) <=
                    sum (32 EXP n + 1..32 EXP SUC n) (\i. if prime i then &1 / &i else &0)
                    proof
                      forall i.
                          32 EXP n + 1 <= i /\ i <= 32 EXP SUC n
                          ==> (\x. inv (&32 pow SUC n) * (if prime x then &1 else &0)) i <=
                              (\i. if prime i then &1 / &i else &0) i [sufficient21]
                      proof
                        let i be num;
                        assume 32 EXP n + 1 <= i /\ i <= 32 EXP SUC n [hyp3];
                        inv (&32 pow SUC n) * (if prime i then &1 else &0) <=
                        (if prime i then &1 / &i else &0) [sufficient22]
                        proof
                          cases;
                          suppose prime i [case_hyp];
                            ~(0 < i) ==> ~(32 EXP n + 1 <= i) [sufficient28] by (SIMP_TAC [ARITH_RULE `~(0 < i) <=> i = 0`] THEN REWRITE_TAC [LE; ARITH; ADD_EQ_0]), hyp, hyp2, hyp3, case_hyp;
                            32 EXP n + 1 <= i ==> 0 < i [sufficient27] by ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM], sufficient28;
                            0 < i [sufficient26] by MATCH_MP_TAC, sufficient27, hyp3;
                            &0 < &i /\ &i <= &32 pow SUC n [sufficient25] by ASM_REWRITE_TAC [REAL_OF_NUM_POW; REAL_OF_NUM_LE; REAL_OF_NUM_LT], hyp, hyp2, hyp3, case_hyp, sufficient26;
                            inv (&32 pow SUC n) <= inv (&i) [sufficient24] by MATCH_MP_TAC REAL_LE_INV2, sufficient25;
                            inv (&32 pow SUC n) * &1 <= &1 / &i [sufficient23] by REWRITE_TAC [real_div; REAL_MUL_LID; REAL_MUL_RID], sufficient24;
                            inv (&32 pow SUC n) * &1 <= (if true then &1 / &i else &0) [reduced] by REWRITE_TAC [REAL_LE_REFL; REAL_MUL_RZERO], sufficient23;
                          qed by REWRITE_TAC, case_hyp, reduced;
                          suppose ~prime i [case_hyp2];
                          qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [REAL_LE_REFL; REAL_MUL_RZERO]), hyp, hyp2, hyp3, case_hyp2;
                        end;
                      qed by REWRITE_TAC [], sufficient22;
                      sum (32 EXP n + 1..32 EXP SUC n)
                      (\x. inv (&32 pow SUC n) * (if prime x then &1 else &0)) <=
                      sum (32 EXP n + 1..32 EXP SUC n) (\i. if prime i then &1 / &i else &0) [sufficient20] by MATCH_MP_TAC SUM_LE_NUMSEG, sufficient21;
                    qed by REWRITE_TAC [GSYM SUM_LMUL], sufficient20;
                  end;
                qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient19;
                &1 / &2 * &32 pow SUC n / ln (&32 pow SUC n) -
                &5 * &32 pow n / ln (&32 pow n) <=
                sum (32 EXP n + 1..32 * 32 EXP n) (\p. if prime p then &1 else &0)
                ==> &3 / (&16 * ln (&32)) * &1 / &(SUC n) <=
                    sum (32 EXP n + 1..32 * 32 EXP n)
                    (\i. if prime i then &1 / &i else &0) [sufficient17] by REWRITE_TAC [GSYM (CONJUNCT2 EXP)], sufficient18;
                &1 / &2 * &32 pow SUC n / ln (&32 pow SUC n) -
                &5 * &32 pow n / ln (&32 pow n) <=
                sum (32 EXP n + 1..32 EXP n + 31 * 32 EXP n)
                (\p. if prime p then &1 else &0)
                ==> &3 / (&16 * ln (&32)) * &1 / &(SUC n) <=
                    sum (32 EXP n + 1..32 EXP n + 31 * 32 EXP n)
                    (\i. if prime i then &1 / &i else &0) [sufficient16] by REWRITE_TAC [ARITH_RULE `n + 31 * n = 32 * n`], sufficient17;
                &1 / &2 * &32 pow SUC n / ln (&32 pow SUC n) -
                &5 * &32 pow n / ln (&32 pow n) <=
                sum (1..32 EXP n + 31 * 32 EXP n) (\p. if prime p then &1 else &0) -
                sum (1..32 EXP n) (\p. if prime p then &1 else &0)
                ==> &3 / (&16 * ln (&32)) * &1 / &(SUC n) <=
                    sum (1..32 EXP n + 31 * 32 EXP n)
                    (\i. if prime i then &1 / &i else &0) -
                    sum (1..32 EXP n) (\i. if prime i then &1 / &i else &0) [sufficient15] by SIMP_TAC [SUM_ADD_SPLIT; ARITH_RULE `1 <= n + 1`; REAL_ADD_SUB], hyp, sufficient16;
                &1 / &2 * &32 pow SUC n / ln (&32 pow SUC n) -
                &5 * &32 pow n / ln (&32 pow n) <=
                sum (1..32 EXP SUC n) (\p. if prime p then &1 else &0) -
                sum (1..32 EXP n) (\p. if prime p then &1 else &0)
                ==> &3 / (&16 * ln (&32)) * &1 / &(SUC n) <=
                    sum (1..32 EXP SUC n) (\i. if prime i then &1 / &i else &0) -
                    sum (1..32 EXP n) (\i. if prime i then &1 / &i else &0) [sufficient14] by REWRITE_TAC [EXP; ARITH_RULE `32 * n = n + 31 * n`], sufficient15;
                &1 / &2 * &(32 EXP SUC n) / ln (&(32 EXP SUC n)) -
                &5 * &(32 EXP n) / ln (&(32 EXP n)) <=
                sum (1..32 EXP SUC n) (\p. if prime p then &1 else &0) -
                sum (1..32 EXP n) (\p. if prime p then &1 else &0)
                ==> &3 / (&16 * ln (&32)) * &1 / &(SUC n) <=
                    sum (1..32 EXP SUC n) (\i. if prime i then &1 / &i else &0) -
                    sum (1..32 EXP n) (\i. if prime i then &1 / &i else &0) [sufficient13] by REWRITE_TAC [GSYM REAL_OF_NUM_POW], sufficient14;
                &1 / &2 * &(32 EXP SUC n) / ln (&(32 EXP SUC n)) -
                &5 * &(32 EXP n) / ln (&(32 EXP n)) <=
                pii (32 EXP SUC n) - pii (32 EXP n)
                ==> &3 / (&16 * ln (&32)) * &1 / &(SUC n) <=
                    sum (1..32 EXP SUC n) (\i. if prime i then &1 / &i else &0) -
                    sum (1..32 EXP n) (\i. if prime i then &1 / &i else &0) [sufficient12] by SIMP_TAC [pii; PSUM_SUM_NUMSEG; EXP_EQ_0; ARITH; ADD_SUB2], hyp, sufficient13;
                &1 / &2 * &(32 EXP SUC n) / ln (&(32 EXP SUC n)) <= pii (32 EXP SUC n) /\
                pii (32 EXP n) <= &5 * &(32 EXP n) / ln (&(32 EXP n))
                ==> &3 / (&16 * ln (&32)) * &1 / &(SUC n) <=
                    sum (1..32 EXP SUC n) (\i. if prime i then &1 / &i else &0) -
                    sum (1..32 EXP n) (\i. if prime i then &1 / &i else &0) [sufficient11] by DISCH_THEN
                  ((o) MP_TAC
                     (MATCH_MP
                        (REAL_ARITH `a <= s1 /\ s2 <= b ==> a - b <= s1 - s2`))), hyp, sufficient12;
              qed by REWRITE_TAC [IMP_IMP], sufficient11;
              (3 <= 32 EXP SUC n
               ==> &1 / &2 * &(32 EXP SUC n) / ln (&(32 EXP SUC n)) <=
                   pii (32 EXP SUC n))
              ==> pii (32 EXP n) <= &5 * &(32 EXP n) / ln (&(32 EXP n))
              ==> &3 / (&16 * ln (&32)) * &1 / &(SUC n) <=
                  sum (1..32 EXP SUC n) (\i. if prime i then &1 / &i else &0) -
                  sum (1..32 EXP n) (\i. if prime i then &1 / &i else &0) [sufficient8] by ANTS_TAC, hyp, first2, second2;
            qed by MP_TAC (SPEC `32 EXP (SUC n)` PII_LBOUND), hyp, sufficient8;
            (3 <= 32 EXP n
             ==> pii (32 EXP n) <= &5 * &(32 EXP n) / ln (&(32 EXP n)))
            ==> &3 / (&16 * ln (&32)) * &1 / &(SUC n) <=
                sum (1..32 EXP SUC n) (\i. if prime i then &1 / &i else &0) -
                sum (1..32 EXP n) (\i. if prime i then &1 / &i else &0) [sufficient6] by ANTS_TAC, hyp, first, second;
            &3 / (&16 * ln (&32)) * &1 / &(SUC n) <=
            sum (1..32 EXP SUC n) (\i. if prime i then &1 / &i else &0) -
            sum (1..32 EXP n) (\i. if prime i then &1 / &i else &0) [sufficient5] by MP_TAC (SPEC `32 EXP n` PII_UBOUND_5), hyp, sufficient6;
            &3 / (&16 * ln (&32)) *
            (sum (1..SUC n) (\i. &1 / &i) - sum (1..n) (\i. &1 / &i)) <=
            sum (1..32 EXP SUC n) (\i. if prime i then &1 / &i else &0) -
            sum (1..32 EXP n) (\i. if prime i then &1 / &i else &0) [sufficient4] by REWRITE_TAC
              [SUM_CLAUSES_NUMSEG; REAL_ADD_SUB; ARITH_RULE `1 <= SUC n`], sufficient5;
            &3 / (&16 * ln (&32)) * sum (1..SUC n) (\i. &1 / &i) -
            &3 / (&16 * ln (&32)) * sum (1..n) (\i. &1 / &i) <=
            sum (1..32 EXP SUC n) (\i. if prime i then &1 / &i else &0) -
            sum (1..32 EXP n) (\i. if prime i then &1 / &i else &0) [sufficient3] by REWRITE_TAC [GSYM REAL_SUB_LDISTRIB], sufficient4;
          qed by MATCH_MP_TAC
            (REAL_ARITH `b - a <= s2 - s1 ==> a <= s1 ==> b <= s2`), sufficient3;
        end;
      qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient2;
    end;
  end;
qed by MATCH_MP_TAC INDUCTION_FROM_1, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence an overall lower bound.                                             *)
(* ------------------------------------------------------------------------- *)

let PRIMERECIP_LBOUND = Miz3_inline.prove
 (`!n. &3 / (&32 * ln(&32)) * &n
       <= sum (1 .. 32 EXP (2 EXP n)) (\i. if prime i then &1 / &i else &0)`,
  ("@binding:100/primerecip.ml:125:4:PRIMERECIP_LBOUND:0", {miz|!n. (&3 / (&32 * ln (&32)) * &n <=
sum (1..32 EXP (2 EXP n)) (\i. if prime i then &1 / &i else &0))
proof
  let n be num;
  exists y.
      &3 / (&32 * ln (&32)) * &n <= y /\
      y <=
      sum (1..32 EXP (2 EXP n)) (\i. if prime i then &1 / &i else &0) [sufficient]
  proof
    take &3 / (&16 * ln (&32)) * sum (1..2 EXP n) (\i. &1 / &i);
    &0 <= &3 / (&16 * ln (&32)) [sufficient5] by SIMP_TAC [REAL_LE_DIV; REAL_LE_MUL; LN_POS; REAL_OF_NUM_LE; ARITH];
    &0 <= &3 / (&16 * ln (&32)) /\
    &n / &2 <= sum (1..2 EXP n) (\i. &1 / &i) [sufficient4] by REWRITE_TAC [REWRITE_RULE [real_ge] HARMONIC_LEMMA], sufficient5;
    &3 / (&16 * ln (&32)) * &n / &2 <=
    &3 / (&16 * ln (&32)) * sum (1..2 EXP n) (\i. &1 / &i) [sufficient3] by MATCH_MP_TAC REAL_LE_LMUL, sufficient4;
    &3 / (&32 * ln (&32)) * &n <=
    &3 / (&16 * ln (&32)) * sum (1..2 EXP n) (\i. &1 / &i) [sufficient2] by REWRITE_TAC
      [REAL_FIELD
         `&3 / (&32 * ln(&32)) * &n = &3 / (&16 * ln(&32)) * (&n / &2)`], sufficient3;
  qed by REWRITE_TAC [PRIMERECIP_HARMONIC_LBOUND], sufficient2;
qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* General lemma.                                                            *)
(* ------------------------------------------------------------------------- *)

let UNBOUNDED_DIVERGENT = Miz3_inline.prove
 (`!s. (!k. ?N. !n. n >= N ==> sum(1..n) s >= k)
       ==> ~(convergent(\n. sum(1..n) s))`,
  ("@binding:100/primerecip.ml:141:4:UNBOUNDED_DIVERGENT:0", {miz|!s. ((forall k. exists N. forall n. n >= N ==> sum (1..n) s >= k)
==> ~convergent (\n. sum (1..n) s))
proof
  now [sufficient2]
    let l be real;
    let s be num->real;
    assume forall k. exists N. forall n. n >= N ==> sum (1..n) s >= k [hyp];
    assume forall e.
        &0 < e
        ==> (exists N. forall n. n >= N ==> abs (sum (1..n) s - l) < e) [hyp2];
    thus false
    proof
      &0 < &1
      ==> (exists N. forall n. n >= N ==> abs (sum (1..n) s - l) < &1) [fact] by SPEC `&1`, hyp2;
      now [sufficient5]
        let N be num;
        assume forall n. n >= N ==> abs (sum (1..n) s - l) < &1 [hyp3];
        thus false
        proof
          exists N. forall n. n >= N ==> sum (1..n) s >= l + &1 [fact2] by SPEC `l + &1`, hyp;
          now [sufficient8]
            let M be num;
            thus ~(forall n. n >= M ==> sum (1..n) s >= l + &1)
            proof
              M + N >= N ==> abs (sum (1..M + N) s - l) < &1 [fact3] by SPEC `M + N:num`, hyp3;
              (M + N >= N ==> abs (sum (1..M + N) s - l) < &1)
              ==> (M + N >= M ==> sum (1..M + N) s >= l + &1)
              ==> false [sufficient10] by (REWRITE_TAC [LE_ADD; ONCE_REWRITE_RULE [ADD_SYM] LE_ADD; GE] THEN REAL_ARITH_TAC);
              (M + N >= M ==> sum (1..M + N) s >= l + &1) ==> false [sufficient9] by MATCH_MP_TAC, sufficient10, fact3;
            qed by DISCH_THEN ((o) MP_TAC (SPEC `M + N:num`)), hyp3, sufficient9;
          end;
          forall N. ~(forall n. n >= N ==> sum (1..n) s >= l + &1) [sufficient7] by X_GEN_TAC `M:num`, hyp3, sufficient8;
          (exists N. forall n. n >= N ==> sum (1..n) s >= l + &1) ==> false [sufficient6] by REWRITE_TAC [NOT_EXISTS_THM], sufficient7;
        qed by MATCH_MP_TAC, sufficient6, fact2;
      end;
      ~(exists N. forall n. n >= N ==> abs (sum (1..n) s - l) < &1) [sufficient4] by STRIP_TAC, hyp, sufficient5;
      (&0 < &1
       ==> (exists N. forall n. n >= N ==> abs (sum (1..n) s - l) < &1))
      ==> false [sufficient3] by REWRITE_TAC [REAL_LT_01], sufficient4;
    qed by MATCH_MP_TAC, sufficient3, fact;
  end;
  forall s.
      (forall k. exists N. forall n. n >= N ==> sum (1..n) s >= k)
      ==> ~(exists l.
                forall e.
                    &0 < e
                    ==> (exists N.
                             forall n.
                                 n >= N ==> abs (sum (1..n) s - l) < e)) [sufficient] by REPEAT STRIP_TAC, sufficient2;
qed by REWRITE_TAC [convergent; SEQ], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence divergence.                                                         *)
(* ------------------------------------------------------------------------- *)

let PRIMERECIP_DIVERGES_NUMSEG = Miz3_inline.prove
 (`~(convergent (\n. sum (1..n) (\i. if prime i then &1 / &i else &0)))`,
  ("@binding:100/primerecip.ml:158:4:PRIMERECIP_DIVERGES_NUMSEG:0", {miz|~convergent (\n. sum (1..n) (\i. if prime i then &1 / &i else &0))
proof
  forall k.
      exists N.
          forall n.
              n >= N
              ==> sum (1..n) (\i. if prime i then &1 / &i else &0) >= k [sufficient]
  proof
    let k be real;
    (exists n. k < &n * &3 / (&32 * ln (&32)))
    ==> (exists N.
             forall n.
                 n >= N
                 ==> sum (1..n) (\i. if prime i then &1 / &i else &0) >= k) [sufficient4]
    proof
      assume exists n. k < &n * &3 / (&32 * ln (&32)) [given];
      consider N such that k < &N * &3 / (&32 * ln (&32)) [given_fact] by MESON_TAC, given;
      take 32 EXP (2 EXP N);
      let n be num;
      32 EXP (2 EXP N) <= n
      ==> k <= sum (1..n) (\i. if prime i then &1 / &i else &0) [sufficient5]
      proof
        assume 32 EXP (2 EXP N) <= n [hyp];
        exists y.
            k <= y /\ y <= sum (1..n) (\i. if prime i then &1 / &i else &0) [sufficient6]
        proof
          take &N * &3 / (&32 * ln (&32));
          exists y.
              &3 / (&32 * ln (&32)) * &N <= y /\
              y <= sum (1..n) (\i. if prime i then &1 / &i else &0) [sufficient9]
          proof
            take sum (1..32 EXP (2 EXP N)) (\i. if prime i then &1 / &i else &0);
            now [sufficient11]
              let d be num;
              thus sum (1..32 EXP (2 EXP N)) (\i. if prime i then &1 / &i else &0) <=
              sum (1..32 EXP (2 EXP N) + d) (\i. if prime i then &1 / &i else &0)
              proof
                forall p.
                    32 EXP (2 EXP N) + 1 <= p /\ p <= 32 EXP (2 EXP N) + d
                    ==> &0 <= (\i. if prime i then &1 / &i else &0) p [sufficient13]
                proof
                  let p be num;
                  assume 32 EXP (2 EXP N) + 1 <= p /\ p <= 32 EXP (2 EXP N) + d [hyp2];
                  &0 <= (if prime p then &1 / &p else &0) [sufficient14]
                  proof
                    cases;
                    suppose prime p [case_hyp];
                    qed by (ASM_REWRITE_TAC [] THEN SIMP_TAC [REAL_LE_DIV; REAL_POS]), given_fact, hyp2, case_hyp;
                    suppose ~prime p [case_hyp2];
                    qed by (ASM_REWRITE_TAC [] THEN SIMP_TAC [REAL_LE_DIV; REAL_POS]), given_fact, hyp2, case_hyp2;
                  end;
                qed by REWRITE_TAC [], sufficient14;
                &0 <=
                sum (32 EXP (2 EXP N) + 1..32 EXP (2 EXP N) + d)
                (\i. if prime i then &1 / &i else &0) [sufficient12] by MATCH_MP_TAC SUM_POS_LE_NUMSEG, sufficient13;
              qed by SIMP_TAC [SUM_ADD_SPLIT; ARITH_RULE `1 <= n + 1`; REAL_LE_ADDR], given_fact, sufficient12;
            end;
            sum (1..32 EXP (2 EXP N)) (\i. if prime i then &1 / &i else &0) <=
            sum (1..n) (\i. if prime i then &1 / &i else &0) [sufficient10] by FIRST_X_ASSUM ((o) (CHOOSE_THEN SUBST1_TAC) (GEN_REWRITE_RULE I [LE_EXISTS])), given_fact, hyp, sufficient11;
          qed by REWRITE_TAC [PRIMERECIP_LBOUND], sufficient10;
          &3 / (&32 * ln (&32)) * &N <=
          sum (1..n) (\i. if prime i then &1 / &i else &0) [sufficient8] by MATCH_MP_TAC REAL_LE_TRANS, sufficient9;
          &N * &3 / (&32 * ln (&32)) <=
          sum (1..n) (\i. if prime i then &1 / &i else &0) [sufficient7] by GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM], given_fact, hyp, sufficient8;
        qed by ASM_SIMP_TAC [REAL_LT_IMP_LE], given_fact, hyp, sufficient7;
      qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient6;
    qed by REWRITE_TAC [GE; real_ge], sufficient5;
    (forall y. exists n. y < &n * &3 / (&32 * ln (&32)))
    ==> (exists N.
             forall n.
                 n >= N
                 ==> sum (1..n) (\i. if prime i then &1 / &i else &0) >= k) [sufficient3] by DISCH_THEN ((o) MP_TAC (SPEC `k:real`)), sufficient4;
    (&0 < &3 / (&32 * ln (&32))
     ==> (forall y. exists n. y < &n * &3 / (&32 * ln (&32))))
    ==> (exists N.
             forall n.
                 n >= N
                 ==> sum (1..n) (\i. if prime i then &1 / &i else &0) >= k) [sufficient2] by SIMP_TAC [REAL_LT_DIV; LN_POS_LT; REAL_LT_MUL; REAL_OF_NUM_LT; ARITH], sufficient3;
  qed by MP_TAC (SPEC `&3 / (&32 * ln(&32))` REAL_ARCH), sufficient2;
qed by MATCH_MP_TAC UNBOUNDED_DIVERGENT, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A perhaps more intuitive formulation.                                     *)
(* ------------------------------------------------------------------------- *)

let PRIMERECIP_DIVERGES = Miz3_inline.prove
 (`~(convergent (\n. sum {p | prime p /\ p <= n} (\p. &1 / &p)))`,
  ("@binding:100/primerecip.ml:182:4:PRIMERECIP_DIVERGES:0", {miz|~convergent (\n. sum {p | prime p /\ p <= n} (\p. &1 / &p))
proof
  now [sufficient5]
    let n be num;
    thus sum (1..n) (\i. if prime i then &1 / &i else &0) =
    sum {p | prime p /\ p <= n} (\p. &1 / &p)
    proof
      sum (1..0) (\i. if prime i then &1 / &i else &0) =
      sum {p | prime p /\ p <= 0} (\p. &1 / &p) [base]
      proof
        {p | prime p /\ p <= 0} = {} [sufficient7] by (REWRITE_TAC [EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; LE] THEN MESON_TAC [PRIME_0]);
      qed by SUBGOAL_THEN `{p | prime p /\ p <= 0} = {}`
        (fun th -> SIMP_TAC [SUM_CLAUSES; SUM_TRIV_NUMSEG; th; ARITH]), sufficient7;
      now [step]
        let n be num;
        assume sum (1..n) (\i. if prime i then &1 / &i else &0) =
        sum {p | prime p /\ p <= n} (\p. &1 / &p) [hyp];
        thus sum (1..SUC n) (\i. if prime i then &1 / &i else &0) =
        sum {p | prime p /\ p <= SUC n} (\p. &1 / &p)
        proof
          {p | prime p /\ p <= SUC n} =
          (if prime (SUC n)
           then SUC n INSERT {p | prime p /\ p <= n}
           else {p | prime p /\ p <= n}) [first]
          proof
            forall x.
                prime x /\ x <= SUC n <=>
                x IN
                (if prime (SUC n)
                 then SUC n INSERT {p | prime p /\ p <= n}
                 else {p | prime p /\ p <= n}) [sufficient9]
            proof
              let x be num;
              cases;
              suppose prime (SUC n) [case_hyp];
                prime x /\ x <= SUC n <=> x IN SUC n INSERT {p | prime p /\ p <= n} [reduced] by (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_INSERT; LE] THEN ASM_MESON_TAC []), hyp, case_hyp;
              qed by REWRITE_TAC, case_hyp, reduced;
              suppose ~prime (SUC n) [case_hyp2];
                prime x /\ x <= SUC n <=> x IN {p | prime p /\ p <= n} [reduced2] by (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_INSERT; LE] THEN ASM_MESON_TAC []), hyp, case_hyp2;
              qed by REWRITE_TAC, case_hyp2, reduced2;
            end;
          qed by REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_INSERT], sufficient9;
          sum {p | prime p /\ p <= n} (\p. &1 / &p) +
          (if prime (SUC n) then &1 / &(SUC n) else &0) =
          sum
          (if prime (SUC n)
           then SUC n INSERT {p | prime p /\ p <= n}
           else {p | prime p /\ p <= n})
          (\p. &1 / &p) [second]
          proof
            cases;
            suppose prime (SUC n) [case_hyp3];
              FINITE {p | prime p /\ p <= n} [first2]
              proof
                exists t. FINITE t /\ {p | prime p /\ p <= n} SUBSET t [sufficient11]
                proof
                  take 1..n;
                qed by (SIMP_TAC [FINITE_NUMSEG; IN_NUMSEG; IN_ELIM_THM; SUBSET] THEN MESON_TAC [PRIME_0; ARITH_RULE `1 <= i <=> ~(i = 0)`]), hyp, case_hyp3;
              qed by MATCH_MP_TAC FINITE_SUBSET, sufficient11;
              sum {p | prime p /\ p <= n} (\p. &1 / &p) + &1 / &(SUC n) =
              (if SUC n IN {p | prime p /\ p <= n}
               then sum {p | prime p /\ p <= n} (\p. &1 / &p)
               else &1 / &(SUC n) + sum {p | prime p /\ p <= n} (\p. &1 / &p)) [second2] by REWRITE_TAC
                [IN_ELIM_THM; ARITH_RULE `~(SUC n <= n)`; REAL_ADD_AC];
              sum {p | prime p /\ p <= n} (\p. &1 / &p) + &1 / &(SUC n) =
              sum (SUC n INSERT {p | prime p /\ p <= n}) (\p. &1 / &p) [sufficient10] by SUBGOAL_THEN `FINITE {p | prime p /\ p <= n}`
                (fun th -> SIMP_TAC [SUM_CLAUSES; th]), hyp, case_hyp3, first2, second2;
              sum {p | prime p /\ p <= n} (\p. &1 / &p) + &1 / &(SUC n) =
              sum
              (if true
               then SUC n INSERT {p | prime p /\ p <= n}
               else {p | prime p /\ p <= n})
              (\p. &1 / &p) [reduced3] by ASM_REWRITE_TAC [REAL_ADD_RID], hyp, case_hyp3, sufficient10;
            qed by REWRITE_TAC, case_hyp3, reduced3;
            suppose ~prime (SUC n) [case_hyp4];
            qed by ASM_REWRITE_TAC [REAL_ADD_RID], case_hyp4;
          end;
          sum {p | prime p /\ p <= n} (\p. &1 / &p) +
          (if prime (SUC n) then &1 / &(SUC n) else &0) =
          sum {p | prime p /\ p <= SUC n} (\p. &1 / &p) [sufficient8] by SUBGOAL_THEN
            `{p | prime p /\ p <= SUC n} =
                  if prime(SUC n) then (SUC n) INSERT {p | prime p /\ p <= n}
                  else {p | prime p /\ p <= n}`
            SUBST1_TAC, hyp, first, second;
        qed by ASM_SIMP_TAC [SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC n`], hyp, sufficient8;
      end;
      forall n.
          sum (1..n) (\i. if prime i then &1 / &i else &0) =
          sum {p | prime p /\ p <= n} (\p. &1 / &p) [sufficient6] by INDUCT_TAC, base, step;
    qed by SPEC_TAC (`n:num`, `n:num`), sufficient6;
  end;
  forall x.
      sum (1..x) (\i. if prime i then &1 / &i else &0) =
      sum {p | prime p /\ p <= x} (\p. &1 / &p) [sufficient4] by X_GEN_TAC `n:num`, sufficient5;
  (\n. sum (1..n) (\i. if prime i then &1 / &i else &0)) =
  (\n. sum {p | prime p /\ p <= n} (\p. &1 / &p)) [sufficient3] by REWRITE_TAC [FUN_EQ_THM], sufficient4;
  convergent (\n. sum (1..n) (\i. if prime i then &1 / &i else &0)) <=>
  convergent (\n. sum {p | prime p /\ p <= n} (\p. &1 / &p)) [sufficient2] by AP_TERM_TAC, sufficient3;
  ~convergent (\n. sum (1..n) (\i. if prime i then &1 / &i else &0))
  ==> ~convergent (\n. sum {p | prime p /\ p <= n} (\p. &1 / &p)) [sufficient] by MATCH_MP_TAC (TAUT `(a <=> b) ==> ~a ==> ~b`), sufficient2;
qed by MP_TAC PRIMERECIP_DIVERGES_NUMSEG, sufficient;
|miz}));;

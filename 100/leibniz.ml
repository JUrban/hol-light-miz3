(* ========================================================================= *)
(* #26: Leibniz's series for pi                                              *)
(* ========================================================================= *)

needs "Library/transc.ml";;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Summability of alternating series.                                        *)
(* ------------------------------------------------------------------------- *)

let ALTERNATING_SUM_BOUNDS = Miz3_inline.prove
 (`!a. (!n. a(2 * n + 1) <= &0 /\ &0 <= a(2 * n)) /\
       (!n. abs(a(n + 1)) <= abs(a(n)))
       ==> !m n. (EVEN m ==> &0 <= sum(m,n) a /\ sum(m,n) a <= a(m)) /\
                 (ODD m ==> a(m) <= sum(m,n) a /\ sum(m,n) a <= &0)`,
  ("@binding:100/leibniz.ml:13:4:ALTERNATING_SUM_BOUNDS:0", {miz|!a. ((forall n. a (2 * n + 1) <= &0 /\ &0 <= a (2 * n)) /\
(forall n. abs (a (n + 1)) <= abs (a n))
==> (forall m n.
         (EVEN m ==> &0 <= sum (m,n) a /\ sum (m,n) a <= a m) /\
         (ODD m ==> a m <= sum (m,n) a /\ sum (m,n) a <= &0)))
proof
  let a be num->real;
  assume (forall n. a (2 * n + 1) <= &0 /\ &0 <= a (2 * n)) /\
  (forall n. abs (a (n + 1)) <= abs (a n)) [hyp];
  forall n. a (2 * n + 1) <= &0 /\ &0 <= a (2 * n) [part] by MESON_TAC, hyp;
  forall n. abs (a (n + 1)) <= abs (a n) [part2] by MESON_TAC, hyp;
  forall n m.
      (EVEN m ==> &0 <= sum (m,n) a /\ sum (m,n) a <= a m) /\
      (ODD m ==> a m <= sum (m,n) a /\ sum (m,n) a <= &0) [sufficient]
  proof
    forall m.
        (EVEN m ==> &0 <= sum (m,0) a /\ sum (m,0) a <= a m) /\
        (ODD m ==> a m <= sum (m,0) a /\ sum (m,0) a <= &0) [base] by (SIMP_TAC [sum; ODD_EXISTS; EVEN_EXISTS; LEFT_IMP_EXISTS_THM; ADD1] THEN ASM_SIMP_TAC [REAL_LE_REFL]), part, part2;
    now [step]
      let n be num;
      assume forall m.
          (EVEN m ==> &0 <= sum (m,n) a /\ sum (m,n) a <= a m) /\
          (ODD m ==> a m <= sum (m,n) a /\ sum (m,n) a <= &0) [hyp2];
      thus forall m.
          (EVEN m ==> &0 <= sum (m,SUC n) a /\ sum (m,SUC n) a <= a m) /\
          (ODD m ==> a m <= sum (m,SUC n) a /\ sum (m,SUC n) a <= &0)
      proof
        let m be num;
        (EVEN m
         ==> &0 <= sum (m,1) a + sum (m + 1,n) a /\
             sum (m,1) a + sum (m + 1,n) a <= a m) /\
        (ODD m
         ==> a m <= sum (m,1) a + sum (m + 1,n) a /\
             sum (m,1) a + sum (m + 1,n) a <= &0) [sufficient2]
        proof
          (EVEN (SUC m)
           ==> &0 <= sum (SUC m,n) a /\ sum (SUC m,n) a <= a (SUC m)) /\
          (ODD (SUC m) ==> a (SUC m) <= sum (SUC m,n) a /\ sum (SUC m,n) a <= &0)
          ==> (EVEN m
               ==> &0 <= sum (m,1) a + sum (m + 1,n) a /\
                   sum (m,1) a + sum (m + 1,n) a <= a m) /\
              (ODD m
               ==> a m <= sum (m,1) a + sum (m + 1,n) a /\
                   sum (m,1) a + sum (m + 1,n) a <= &0) [sufficient3]
          proof
            (~EVEN m ==> &0 <= sum (SUC m,n) a /\ sum (SUC m,n) a <= a (SUC m)) /\
            (~ODD m ==> a (SUC m) <= sum (SUC m,n) a /\ sum (SUC m,n) a <= &0)
            ==> (EVEN m
                 ==> &0 <= a m + sum (m + 1,n) a /\ a m + sum (m + 1,n) a <= a m) /\
                (ODD m
                 ==> a m <= a m + sum (m + 1,n) a /\ a m + sum (m + 1,n) a <= &0) [sufficient4]
            proof
              (~EVEN m ==> &0 <= sum (m + 1,n) a /\ sum (m + 1,n) a <= a (m + 1)) /\
              (EVEN m ==> a (m + 1) <= sum (m + 1,n) a /\ sum (m + 1,n) a <= &0)
              ==> (EVEN m
                   ==> &0 <= a m + sum (m + 1,n) a /\ a m + sum (m + 1,n) a <= a m) /\
                  (~EVEN m
                   ==> a m <= a m + sum (m + 1,n) a /\ a m + sum (m + 1,n) a <= &0) [sufficient5]
              proof
                abs (a (m + 1)) <= abs (a m)
                ==> (~EVEN m ==> &0 <= sum (m + 1,n) a /\ sum (m + 1,n) a <= a (m + 1)) /\
                    (EVEN m ==> a (m + 1) <= sum (m + 1,n) a /\ sum (m + 1,n) a <= &0)
                ==> (EVEN m
                     ==> &0 <= a m + sum (m + 1,n) a /\ a m + sum (m + 1,n) a <= a m) /\
                    (~EVEN m
                     ==> a m <= a m + sum (m + 1,n) a /\ a m + sum (m + 1,n) a <= &0) [sufficient6]
                proof
                  cases;
                  suppose EVEN m [case_hyp];
                    abs (a (m + 1)) <= abs (a m)
                    ==> a (m + 1) <= sum (m + 1,n) a /\ sum (m + 1,n) a <= &0
                    ==> &0 <= a m + sum (m + 1,n) a /\ a m + sum (m + 1,n) a <= a m [sufficient7]
                    proof
                      (exists m'. m = 2 * m')
                      ==> abs (a (m + 1)) <= abs (a m)
                      ==> a (m + 1) <= sum (m + 1,n) a /\ sum (m + 1,n) a <= &0
                      ==> &0 <= a m + sum (m + 1,n) a /\ a m + sum (m + 1,n) a <= a m [sufficient8]
                      proof
                        now [sufficient9]
                          let p be num;
                          thus abs (a (2 * p + 1)) <= abs (a (2 * p))
                          ==> a (2 * p + 1) <= sum (2 * p + 1,n) a /\ sum (2 * p + 1,n) a <= &0
                          ==> &0 <= a (2 * p) + sum (2 * p + 1,n) a /\
                              a (2 * p) + sum (2 * p + 1,n) a <= a (2 * p)
                          proof
                            a (2 * p + 1) <= &0 /\ &0 <= a (2 * p)
                            ==> abs (a (2 * p + 1)) <= abs (a (2 * p))
                            ==> a (2 * p + 1) <= sum (2 * p + 1,n) a /\ sum (2 * p + 1,n) a <= &0
                            ==> &0 <= a (2 * p) + sum (2 * p + 1,n) a /\
                                a (2 * p) + sum (2 * p + 1,n) a <= a (2 * p) [sufficient10] by REAL_ARITH_TAC;
                          qed by FIRST_X_ASSUM ((o) MP_TAC (SPEC `p:num`)), part, sufficient10;
                        end;
                      qed by DISCH_THEN (X_CHOOSE_THEN `p:num` SUBST_ALL_TAC), part, sufficient9;
                    qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [EVEN_EXISTS])), part, case_hyp, sufficient8;
                  qed by ASM_REWRITE_TAC [], part, case_hyp, sufficient7;
                  suppose ~EVEN m [case_hyp2];
                    abs (a (m + 1)) <= abs (a m)
                    ==> &0 <= sum (m + 1,n) a /\ sum (m + 1,n) a <= a (m + 1)
                    ==> a m <= a m + sum (m + 1,n) a /\ a m + sum (m + 1,n) a <= &0 [sufficient11]
                    proof
                      ODD m
                      ==> abs (a (m + 1)) <= abs (a m)
                      ==> &0 <= sum (m + 1,n) a /\ sum (m + 1,n) a <= a (m + 1)
                      ==> a m <= a m + sum (m + 1,n) a /\ a m + sum (m + 1,n) a <= &0 [sufficient12]
                      proof
                        (exists m'. m = SUC (2 * m'))
                        ==> abs (a (m + 1)) <= abs (a m)
                        ==> &0 <= sum (m + 1,n) a /\ sum (m + 1,n) a <= a (m + 1)
                        ==> a m <= a m + sum (m + 1,n) a /\ a m + sum (m + 1,n) a <= &0 [sufficient13]
                        proof
                          now [sufficient14]
                            let p be num;
                            thus abs (a (SUC (2 * p) + 1)) <= abs (a (SUC (2 * p)))
                            ==> &0 <= sum (SUC (2 * p) + 1,n) a /\
                                sum (SUC (2 * p) + 1,n) a <= a (SUC (2 * p) + 1)
                            ==> a (SUC (2 * p)) <= a (SUC (2 * p)) + sum (SUC (2 * p) + 1,n) a /\
                                a (SUC (2 * p)) + sum (SUC (2 * p) + 1,n) a <= &0
                            proof
                              a (2 * p + 1) <= &0 /\ &0 <= a (2 * p)
                              ==> abs (a ((2 * p + 1) + 1)) <= abs (a (2 * p + 1))
                              ==> &0 <= sum ((2 * p + 1) + 1,n) a /\
                                  sum ((2 * p + 1) + 1,n) a <= a ((2 * p + 1) + 1)
                              ==> a (2 * p + 1) <= a (2 * p + 1) + sum ((2 * p + 1) + 1,n) a /\
                                  a (2 * p + 1) + sum ((2 * p + 1) + 1,n) a <= &0 [sufficient16] by REAL_ARITH_TAC;
                              abs (a ((2 * p + 1) + 1)) <= abs (a (2 * p + 1))
                              ==> &0 <= sum ((2 * p + 1) + 1,n) a /\
                                  sum ((2 * p + 1) + 1,n) a <= a ((2 * p + 1) + 1)
                              ==> a (2 * p + 1) <= a (2 * p + 1) + sum ((2 * p + 1) + 1,n) a /\
                                  a (2 * p + 1) + sum ((2 * p + 1) + 1,n) a <= &0 [sufficient15] by FIRST_X_ASSUM ((o) MP_TAC (SPEC `p:num`)), part, sufficient16;
                            qed by REWRITE_TAC [ADD1], sufficient15;
                          end;
                        qed by DISCH_THEN (X_CHOOSE_THEN `p:num` SUBST_ALL_TAC), part, sufficient14;
                      qed by REWRITE_TAC [ODD_EXISTS], sufficient13;
                    qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NOT_EVEN])), part, case_hyp2, sufficient12;
                  qed by ASM_REWRITE_TAC [], part, case_hyp2, sufficient11;
                end;
              qed by UNDISCH_THEN `!n. abs(a(n + 1)) <= abs(a n)`
                ((o) MP_TAC (SPEC `m:num`)), part, part2, sufficient6;
            qed by REWRITE_TAC [ADD1; GSYM NOT_EVEN], sufficient5;
          qed by REWRITE_TAC [ODD; EVEN; SUM_1], sufficient4;
        qed by FIRST_X_ASSUM
          ((o) ((o) MP_TAC (check ((o) is_conj concl))) (SPEC `SUC m`)), part, part2, hyp2, sufficient3;
      qed by REWRITE_TAC [ARITH_RULE `SUC n = 1 + n`; GSYM SUM_SPLIT], sufficient2;
    end;
  qed by INDUCT_TAC, base, step;
qed by ONCE_REWRITE_TAC [SWAP_FORALL_THM], sufficient;
|miz}));;

let ALTERNATING_SUM_BOUND = Miz3_inline.prove
 (`!a. (!n. a(2 * n + 1) <= &0 /\ &0 <= a(2 * n)) /\
       (!n. abs(a(n + 1)) <= abs(a(n)))
       ==> !m n. abs(sum(m,n) a) <= abs(a m)`,
  ("@binding:100/leibniz.ml:39:4:ALTERNATING_SUM_BOUND:0", {miz|!a. ((forall n. a (2 * n + 1) <= &0 /\ &0 <= a (2 * n)) /\
(forall n. abs (a (n + 1)) <= abs (a n))
==> (forall m n. abs (sum (m,n) a) <= abs (a m)))
proof
  let a be num->real;
  (forall m n.
       (EVEN m ==> &0 <= sum (m,n) a /\ sum (m,n) a <= a m) /\
       (ODD m ==> a m <= sum (m,n) a /\ sum (m,n) a <= &0))
  ==> (forall m n. abs (sum (m,n) a) <= abs (a m)) [sufficient]
  proof
    now [sufficient2]
      let n m be num;
      thus (EVEN m ==> &0 <= sum (m,n) a /\ sum (m,n) a <= a m) /\
      (ODD m ==> a m <= sum (m,n) a /\ sum (m,n) a <= &0)
      ==> abs (sum (m,n) a) <= abs (a m)
      proof
        (EVEN m ==> &0 <= sum (m,n) a /\ sum (m,n) a <= a m) /\
        (~EVEN m ==> a m <= sum (m,n) a /\ sum (m,n) a <= &0)
        ==> abs (sum (m,n) a) <= abs (a m) [sufficient3]
        proof
          cases;
          suppose EVEN m [case_hyp];
          qed by (ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC), case_hyp;
          suppose ~EVEN m [case_hyp2];
          qed by (ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC), case_hyp2;
        end;
      qed by REWRITE_TAC [GSYM NOT_EVEN], sufficient3;
    end;
  qed by REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC), sufficient2;
qed by DISCH_THEN ((o) MP_TAC (MATCH_MP ALTERNATING_SUM_BOUNDS)), sufficient;
|miz}));;

let SUMMABLE_ALTERNATING = Miz3_inline.prove
 (`!v. (!n. a(2 * n + 1) <= &0 /\ &0 <= a(2 * n)) /\
       (!n. abs(a(n + 1)) <= abs(a(n))) /\ a tends_num_real &0
       ==> summable a`,
  ("@binding:100/leibniz.ml:48:4:SUMMABLE_ALTERNATING:0", {miz|parameter a be num->real;
!(v:?194534). ((forall n. a (2 * n + 1) <= &0 /\ &0 <= a (2 * n)) /\
(forall n. abs (a (n + 1)) <= abs (a n)) /\
a tends_num_real &0
==> summable a)
proof
  let v be ?194534;
  assume (forall n. a (2 * n + 1) <= &0 /\ &0 <= a (2 * n)) /\
  (forall n. abs (a (n + 1)) <= abs (a n)) /\
  a tends_num_real &0 [hyp];
  forall n. a (2 * n + 1) <= &0 /\ &0 <= a (2 * n) [part] by MESON_TAC, hyp;
  forall n. abs (a (n + 1)) <= abs (a n) [part2] by MESON_TAC, hyp;
  a tends_num_real &0 [part3] by MESON_TAC, hyp;
  forall e.
      &0 < e ==> (exists N. forall m n. m >= N ==> abs (sum (m,n) a) < e) [sufficient]
  proof
    let e be real;
    assume &0 < e [hyp2];
    (&0 < e ==> (exists N. forall n. n >= N ==> abs (a n - &0) < e))
    ==> (exists N. forall m n. m >= N ==> abs (sum (m,n) a) < e) [sufficient2]
    proof
      (exists N. forall n. n >= N ==> abs (a n - &0) < e)
      ==> (exists N. forall m n. m >= N ==> abs (sum (m,n) a) < e) [sufficient3]
      proof
        forall N.
            (forall n. n >= N ==> abs (a n - &0) < e)
            ==> (forall m n. m >= N ==> abs (sum (m,n) a) < e) [sufficient4]
        proof
          let N be num;
        qed by (REWRITE_TAC [REAL_SUB_RZERO] THEN ASM_MESON_TAC [ALTERNATING_SUM_BOUND; REAL_LET_TRANS]), part, part2, hyp2;
      qed by MATCH_MP_TAC MONO_EXISTS, sufficient4;
    qed by ASM_REWRITE_TAC [], part, part2, hyp2, sufficient3;
  qed by FIRST_X_ASSUM
    ((o) ((o) MP_TAC (SPEC `e:real`)) (GEN_REWRITE_RULE I [SEQ])), part, part2, part3, hyp2, sufficient2;
qed by REWRITE_TAC [SER_CAUCHY], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Another version of the atan series.                                       *)
(* ------------------------------------------------------------------------- *)

let REAL_ATN_POWSER_ALT = Miz3_inline.prove
 (`!x. abs(x) < &1
       ==> (\n. (-- &1) pow n / &(2 * n + 1) * x pow (2 * n + 1))
           sums (atn x)`,
  ("@binding:100/leibniz.ml:63:4:REAL_ATN_POWSER_ALT:0", {miz|!x. (abs x < &1
==> (\n. -- &1 pow n / &(2 * n + 1) * x pow (2 * n + 1)) sums atn x)
proof
  let x be real;
  assume abs x < &1 [hyp];
  now [sufficient]
    assume (\n. (if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n) * x pow n) sums
    atn x [hyp2];
    thus (\n. -- &1 pow n / &(2 * n + 1) * x pow (2 * n + 1)) sums atn x
    proof
      (\n.
           &0 * x pow (n * 2) +
           -- &1 pow ((n * 2) DIV 2) / &(n * 2 + 1) * x pow (n * 2 + 1)) sums
      atn x
      ==> (\n. -- &1 pow n / &(2 * n + 1) * x pow (2 * n + 1)) sums atn x [sufficient5] by (ONCE_REWRITE_TAC [ARITH_RULE `n * 2 = 2 * n`] THEN SIMP_TAC [DIV_MULT; ARITH_EQ; REAL_MUL_LZERO; REAL_ADD_LID]), hyp, hyp2;
      (\n.
           sum (n * 2,2)
           (\n.
                (if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n) *
                x pow n)) sums
      atn x
      ==> (\n. -- &1 pow n / &(2 * n + 1) * x pow (2 * n + 1)) sums atn x [sufficient4] by REWRITE_TAC [SUM_2; EVEN_MULT; EVEN_ADD; ARITH_EVEN; ADD_SUB], sufficient5;
      (\n.
           sum (n * 2,2)
           (\n.
                (if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n) *
                x pow n)) sums
      suminf
      (\n. (if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n) * x pow n)
      ==> (\n. -- &1 pow n / &(2 * n + 1) * x pow (2 * n + 1)) sums atn x [sufficient3] by FIRST_ASSUM ((o) ((o) SUBST1_TAC SYM) (MATCH_MP SUM_UNIQ)), hyp, hyp2, sufficient4;
      summable
      (\n. (if EVEN n then &0 else -- &1 pow ((n - 1) DIV 2) / &n) * x pow n) /\
      0 < 2
      ==> (\n. -- &1 pow n / &(2 * n + 1) * x pow (2 * n + 1)) sums atn x [sufficient2] by DISCH_THEN ((o) MP_TAC (MATCH_MP SER_GROUP)), hyp, hyp2, sufficient3;
    qed by FIRST_ASSUM
      ((o) ((o) MP_TAC (C CONJ (ARITH_RULE `0 < 2`)))
         (MATCH_MP SUM_SUMMABLE)), hyp, hyp2, sufficient2;
  end;
qed by FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP REAL_ATN_POWSER)), hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Summability of the same series for x = 1.                                 *)
(* ------------------------------------------------------------------------- *)

let SUMMABLE_LEIBNIZ = Miz3_inline.prove
 (`summable (\n. (-- &1) pow n / &(2 * n + 1))`,
  ("@binding:100/leibniz.ml:81:4:SUMMABLE_LEIBNIZ:0", {miz|summable (\n. -- &1 pow n / &(2 * n + 1))
proof
  (forall n.
       (\n. -- &1 pow n / &(2 * n + 1)) (2 * n + 1) <= &0 /\
       &0 <= (\n. -- &1 pow n / &(2 * n + 1)) (2 * n)) /\
  (forall n.
       abs ((\n. -- &1 pow n / &(2 * n + 1)) (n + 1)) <=
       abs ((\n. -- &1 pow n / &(2 * n + 1)) n)) /\
  (\n. -- &1 pow n / &(2 * n + 1)) tends_num_real &0 [sufficient]
  proof
    (forall n.
         -- &1 pow (2 * n + 1) / &(2 * (2 * n + 1) + 1) <= &0 /\
         &0 <= -- &1 pow (2 * n) / &(2 * 2 * n + 1)) /\
    (forall n.
         abs (-- &1 pow (n + 1) / &(2 * (n + 1) + 1)) <=
         abs (-- &1 pow n / &(2 * n + 1))) /\
    (\n. -- &1 pow n / &(2 * n + 1)) tends_num_real &0 [sufficient2]
    proof
      forall n.
          -- &1 pow (2 * n + 1) / &(2 * (2 * n + 1) + 1) <= &0 /\
          &0 <= -- &1 pow (2 * n) / &(2 * 2 * n + 1) [branch]
      proof
        forall n.
            (&1 pow n * -- &1) / &(2 * (2 * n + 1) + 1) <= &0 /\
            &0 <= &1 pow n / &(2 * 2 * n + 1) [sufficient4] by REWRITE_TAC [REAL_POW_ONE; real_div; REAL_MUL_LID; REAL_MUL_LNEG; REAL_LE_LNEG; REAL_ADD_RID; REAL_LE_INV_EQ; REAL_POS];
        forall n.
            (-- &1 pow 2 pow n * -- &1 pow 1) / &(2 * (2 * n + 1) + 1) <= &0 /\
            &0 <= -- &1 pow 2 pow n / &(2 * 2 * n + 1) [sufficient3] by CONV_TAC REAL_RAT_REDUCE_CONV, sufficient4;
      qed by REWRITE_TAC [REAL_POW_ADD; REAL_POW_MUL; GSYM REAL_POW_POW], sufficient3;
      forall n.
          abs (-- &1 pow (n + 1) / &(2 * (n + 1) + 1)) <=
          abs (-- &1 pow n / &(2 * n + 1)) [branch2]
      proof
        let n be num;
        &0 < &(2 * n + 1) /\ &(2 * n + 1) <= &(2 * (n + 1) + 1) [sufficient7] by (REWRITE_TAC [REAL_OF_NUM_LT; REAL_OF_NUM_LE] THEN ARITH_TAC);
        inv (&(2 * (n + 1) + 1)) <= inv (&(2 * n + 1)) [sufficient6] by MATCH_MP_TAC REAL_LE_INV2, sufficient7;
        abs (&1) pow (n + 1) / abs (&(2 * (n + 1) + 1)) <=
        abs (&1) pow n / abs (&(2 * n + 1)) [sufficient5] by REWRITE_TAC [REAL_ABS_NUM; REAL_POW_ONE; real_div; REAL_MUL_LID], sufficient6;
      qed by REWRITE_TAC [REAL_ABS_DIV; REAL_ABS_POW; REAL_ABS_NEG], sufficient5;
      (\n. -- &1 pow n / &(2 * n + 1)) tends_num_real &0 [branch3]
      proof
        forall e.
            &0 < e
            ==> (exists N.
                     forall n.
                         n >= N ==> abs (-- &1) pow n / abs (&(2 * n + 1)) < e) [sufficient8]
        proof
          forall e.
              &0 < e ==> (exists N. forall n. n >= N ==> &1 / &(2 * n + 1) < e) [sufficient9]
          proof
            forall e.
                &0 < e ==> (exists N. forall n. n >= N ==> &1 < e * &(2 * n + 1)) [sufficient10]
            proof
              let e be real;
              assume &0 < e [hyp];
              (exists n. &1 < &n * e)
              ==> (exists N. forall n. n >= N ==> &1 < e * &(2 * n + 1)) [sufficient11]
              proof
                forall n.
                    &1 < &n * e ==> (forall n'. n' >= n ==> &1 < e * &(2 * n' + 1)) [sufficient12]
                proof
                  forall n.
                      &1 < &n * e ==> (forall n'. n <= n' ==> &1 < e * &(2 * n' + 1)) [sufficient13]
                  proof
                    let n be num;
                    assume &1 < &n * e [hyp2];
                    let n' be num;
                    assume n <= n' [hyp3];
                    e * &n <= e * &(2 * n' + 1) [sufficient14] by (ASM_SIMP_TAC [REAL_LE_LMUL_EQ; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC), hyp, hyp3;
                  qed by FIRST_X_ASSUM
                    ((o) MATCH_MP_TAC
                       (MATCH_MP
                          (REAL_ARITH `&1 < x * e ==> e * x <= y ==> &1 < y`))), hyp, hyp2, hyp3, sufficient14;
                qed by REWRITE_TAC [GE], sufficient13;
              qed by MATCH_MP_TAC MONO_EXISTS, sufficient12;
            qed by FIRST_ASSUM ((o) ((o) MP_TAC (SPEC `&1`)) (MATCH_MP REAL_ARCH)), hyp, sufficient11;
          qed by SIMP_TAC
            [REAL_LT_LDIV_EQ; REAL_OF_NUM_LT; ARITH_RULE `0 < n + 1`], sufficient10;
        qed by REWRITE_TAC [REAL_ABS_NEG; REAL_ABS_NUM; REAL_POW_ONE], sufficient9;
      qed by REWRITE_TAC [SEQ; REAL_SUB_RZERO; REAL_ABS_DIV; REAL_ABS_POW], sufficient8;
    qed by REPEAT CONJ_TAC, branch, branch2, branch3;
  qed by REWRITE_TAC [], sufficient2;
qed by MATCH_MP_TAC SUMMABLE_ALTERNATING, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The tricky sum-bounding lemma.                                            *)
(* ------------------------------------------------------------------------- *)

let SUM_DIFFERENCES = Miz3_inline.prove
 (`!a m n. m <= n + 1 ==> sum(m..n) (\i. a(i) - a(i+1)) = a(m) - a(n + 1)`,
  ("@binding:100/leibniz.ml:108:4:SUM_DIFFERENCES:0", {miz|forall a m n.
    m <= n + 1 ==> sum (m..n) (\i. a i - a (i + 1)) = a m - a (n + 1)
proof
  let a be num->real;
  let m be num;
  m <= 0 + 1 ==> sum (m..0) (\i. a i - a (i + 1)) = a m - a (0 + 1) [base]
  proof
    m = 0 \/ m = 1 ==> sum (m..0) (\i. a i - a (i + 1)) = a m - a (0 + 1) [sufficient]
    proof
      now [first]
        assume m = 0 [hyp];
        thus sum (m..0) (\i. a i - a (i + 1)) = a m - a (0 + 1) by ASM_REWRITE_TAC [SUM_SING_NUMSEG], hyp;
      end;
      now [second]
        assume m = 1 [hyp2];
        thus sum (m..0) (\i. a i - a (i + 1)) = a m - a (0 + 1) by (ASM_REWRITE_TAC [SUM_SING_NUMSEG] THEN ASM_SIMP_TAC [SUM_TRIV_NUMSEG; ARITH; REAL_SUB_REFL]), hyp2;
      end;
    qed by STRIP_TAC, first, second;
  qed by REWRITE_TAC [ARITH_RULE `m <= 0 + 1 <=> m = 0 \/ m = 1`], sufficient;
  now [step]
    let n be num;
    assume m <= n + 1 ==> sum (m..n) (\i. a i - a (i + 1)) = a m - a (n + 1) [hyp3];
    thus m <= SUC n + 1
    ==> sum (m..SUC n) (\i. a i - a (i + 1)) = a m - a (SUC n + 1)
    proof
      m <= n + 1 \/ m = SUC n + 1
      ==> sum (m..SUC n) (\i. a i - a (i + 1)) = a m - a (SUC n + 1) [sufficient2]
      proof
        now [first2]
          assume m <= n + 1 [hyp4];
          thus sum (m..SUC n) (\i. a i - a (i + 1)) = a m - a (SUC n + 1)
          proof
            a m - a (n + 1) + a (SUC n) - a (SUC n + 1) = a m - a (SUC n + 1) [sufficient3] by (REWRITE_TAC [ADD1] THEN REAL_ARITH_TAC), hyp3, hyp4;
          qed by ASM_SIMP_TAC
            [SUM_CLAUSES_NUMSEG;
            ARITH_RULE `m <= n + 1 ==> m <= SUC n /\ m <= SUC n + 1`], hyp3, hyp4, sufficient3;
        end;
        now [second2]
          assume m = SUC n + 1 [hyp5];
          thus sum (m..SUC n) (\i. a i - a (i + 1)) = a m - a (SUC n + 1) by ASM_SIMP_TAC
            [SUM_TRIV_NUMSEG; ARITH_RULE `n < n + 1`; REAL_SUB_REFL], hyp5;
        end;
      qed by STRIP_TAC, hyp3, first2, second2;
    qed by REWRITE_TAC
      [ARITH_RULE `m <= SUC n + 1 <=> m <= n + 1 \/ m = SUC n + 1`], sufficient2;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let SUM_REARRANGE_LEMMA = Miz3_inline.prove
 (`!a v m n.
        m <= n + 1
        ==> sum(m..n+1) (\i. a i * v i) =
            sum(m..n) (\k. sum(m..k) a * (v(k) - v(k+1))) +
            sum(m..n+1) a * v(n+1)`,
  ("@binding:100/leibniz.ml:122:4:SUM_REARRANGE_LEMMA:0", {miz|!(a:num->real) (v:num->real) (m:num) (n:num).
    (m:num) <= (n:num) + 1
    ==> (sum:(num->bool)->(num->real)->real) ((m:num)..(n:num) + 1)
        (\(i:num).
             (real_mul:real->real->real) ((a:num->real) (i:num))
             ((v:num->real) (i:num))) =
        (real_add:real->real->real)
        ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
        (\(k:num).
             (real_mul:real->real->real)
             ((sum:(num->bool)->(num->real)->real) ((m:num)..(k:num))
             (a:num->real))
             ((real_sub:real->real->real) ((v:num->real) (k:num))
             ((v:num->real) ((k:num) + 1)))))
        ((real_mul:real->real->real)
         ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num) + 1)
         (a:num->real))
        ((v:num->real) ((n:num) + 1))) [1]
proof
  !(m:num) (a:num->real) (v:num->real) (n:num).
      (m:num) <= (n:num) + 1
      ==> (sum:(num->bool)->(num->real)->real) ((m:num)..(n:num) + 1)
          (\(i:num).
               (real_mul:real->real->real) ((a:num->real) (i:num))
               ((v:num->real) (i:num))) =
          (real_add:real->real->real)
          ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
          (\(k:num).
               (real_mul:real->real->real)
               ((sum:(num->bool)->(num->real)->real) ((m:num)..(k:num))
               (a:num->real))
               ((real_sub:real->real->real) ((v:num->real) (k:num))
               ((v:num->real) ((k:num) + 1)))))
          ((real_mul:real->real->real)
           ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num) + 1)
           (a:num->real))
          ((v:num->real) ((n:num) + 1))) [2]
  proof
    let m be num;
    let a v be num->real;
    (m:num) = 0
    ==> (m:num) <= (SUC:num->num) 0
    ==> (if (m:num) <= (SUC:num->num) 0
         then (real_add:real->real->real)
              (if (m:num) = 0
               then (real_mul:real->real->real) ((a:num->real) 0)
                    ((v:num->real) 0)
               else (real_of_num:num->real)0)
              ((real_mul:real->real->real)
               ((a:num->real) ((SUC:num->num) 0))
              ((v:num->real) ((SUC:num->num) 0)))
         else if (m:num) = 0
              then (real_mul:real->real->real) ((a:num->real) 0)
                   ((v:num->real) 0)
              else (real_of_num:num->real)0) =
        (real_add:real->real->real)
        (if (m:num) = 0
         then (real_mul:real->real->real)
              (if (m:num) = 0
               then (a:num->real) 0
               else (real_of_num:num->real)0)
              ((real_sub:real->real->real) ((v:num->real) 0)
              ((v:num->real) ((SUC:num->num) 0)))
         else (real_of_num:num->real)0)
        ((real_mul:real->real->real)
         (if (m:num) <= (SUC:num->num) 0
          then (real_add:real->real->real)
               (if (m:num) = 0
                then (a:num->real) 0
                else (real_of_num:num->real)0)
               ((a:num->real) ((SUC:num->num) 0))
          else if (m:num) = 0
               then (a:num->real) 0
               else (real_of_num:num->real)0)
        ((v:num->real) ((SUC:num->num) 0))) [3]
    proof
      assume (m:num) = 0 [4];
      (real_add:real->real->real)
      ((real_mul:real->real->real) ((a:num->real) 0) ((v:num->real) 0))
      ((real_mul:real->real->real) ((a:num->real) 1) ((v:num->real) 1)) =
      (real_add:real->real->real)
      ((real_mul:real->real->real) ((a:num->real) 0)
      ((real_sub:real->real->real) ((v:num->real) 0) ((v:num->real) 1)))
      ((real_mul:real->real->real)
       ((real_add:real->real->real) ((a:num->real) 0)
       ((a:num->real) 1))
      ((v:num->real) 1)) [5] by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),4;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ARITH]),4,5;
    ~((m:num) = 0)
    ==> (m:num) <= (SUC:num->num) 0
    ==> (if (m:num) <= (SUC:num->num) 0
         then (real_add:real->real->real)
              (if (m:num) = 0
               then (real_mul:real->real->real) ((a:num->real) 0)
                    ((v:num->real) 0)
               else (real_of_num:num->real)0)
              ((real_mul:real->real->real)
               ((a:num->real) ((SUC:num->num) 0))
              ((v:num->real) ((SUC:num->num) 0)))
         else if (m:num) = 0
              then (real_mul:real->real->real) ((a:num->real) 0)
                   ((v:num->real) 0)
              else (real_of_num:num->real)0) =
        (real_add:real->real->real)
        (if (m:num) = 0
         then (real_mul:real->real->real)
              (if (m:num) = 0
               then (a:num->real) 0
               else (real_of_num:num->real)0)
              ((real_sub:real->real->real) ((v:num->real) 0)
              ((v:num->real) ((SUC:num->num) 0)))
         else (real_of_num:num->real)0)
        ((real_mul:real->real->real)
         (if (m:num) <= (SUC:num->num) 0
          then (real_add:real->real->real)
               (if (m:num) = 0
                then (a:num->real) 0
                else (real_of_num:num->real)0)
               ((a:num->real) ((SUC:num->num) 0))
          else if (m:num) = 0
               then (a:num->real) 0
               else (real_of_num:num->real)0)
        ((v:num->real) ((SUC:num->num) 0))) [6]
    proof
      assume ~((m:num) = 0) [7];
      (m:num) <= 1
      ==> (if (m:num) <= 1
           then (real_add:real->real->real) ((real_of_num:num->real)0)
                ((real_mul:real->real->real) ((a:num->real) 1)
                ((v:num->real) 1))
           else (real_of_num:num->real)0) =
          (real_add:real->real->real) ((real_of_num:num->real)0)
          ((real_mul:real->real->real)
           (if (m:num) <= 1
            then (real_add:real->real->real) ((real_of_num:num->real)0)
                 ((a:num->real) 1)
            else (real_of_num:num->real)0)
          ((v:num->real) 1)) [8]
        by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),7;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ARITH]),7,8;
    (m:num) <= (SUC:num->num) 0
    ==> (if (m:num) <= (SUC:num->num) 0
         then (real_add:real->real->real)
              (if (m:num) = 0
               then (real_mul:real->real->real) ((a:num->real) 0)
                    ((v:num->real) 0)
               else (real_of_num:num->real)0)
              ((real_mul:real->real->real)
               ((a:num->real) ((SUC:num->num) 0))
              ((v:num->real) ((SUC:num->num) 0)))
         else if (m:num) = 0
              then (real_mul:real->real->real) ((a:num->real) 0)
                   ((v:num->real) 0)
              else (real_of_num:num->real)0) =
        (real_add:real->real->real)
        (if (m:num) = 0
         then (real_mul:real->real->real)
              (if (m:num) = 0
               then (a:num->real) 0
               else (real_of_num:num->real)0)
              ((real_sub:real->real->real) ((v:num->real) 0)
              ((v:num->real) ((SUC:num->num) 0)))
         else (real_of_num:num->real)0)
        ((real_mul:real->real->real)
         (if (m:num) <= (SUC:num->num) 0
          then (real_add:real->real->real)
               (if (m:num) = 0
                then (a:num->real) 0
                else (real_of_num:num->real)0)
               ((a:num->real) ((SUC:num->num) 0))
          else if (m:num) = 0
               then (a:num->real) 0
               else (real_of_num:num->real)0)
        ((v:num->real) ((SUC:num->num) 0))) [9]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "m = 0")),3,6;
    (m:num) <= 0 + 1
    ==> (sum:(num->bool)->(num->real)->real) ((m:num)..0 + 1)
        (\(i:num).
             (real_mul:real->real->real) ((a:num->real) (i:num))
             ((v:num->real) (i:num))) =
        (real_add:real->real->real)
        ((sum:(num->bool)->(num->real)->real) ((m:num)..0)
        (\(k:num).
             (real_mul:real->real->real)
             ((sum:(num->bool)->(num->real)->real) ((m:num)..(k:num))
             (a:num->real))
             ((real_sub:real->real->real) ((v:num->real) (k:num))
             ((v:num->real) ((k:num) + 1)))))
        ((real_mul:real->real->real)
         ((sum:(num->bool)->(num->real)->real) ((m:num)..0 + 1)
         (a:num->real))
        ((v:num->real) (0 + 1))) [10]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUM_CLAUSES_NUMSEG; num_CONV (parse_term "1"); ADD_CLAUSES]),9;
    !(n:num).
        ((m:num) <= (n:num) + 1
         ==> (sum:(num->bool)->(num->real)->real)
             ((m:num)..(n:num) + 1)
             (\(i:num).
                  (real_mul:real->real->real) ((a:num->real) (i:num))
                  ((v:num->real) (i:num))) =
             (real_add:real->real->real)
             ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
             (\(k:num).
                  (real_mul:real->real->real)
                  ((sum:(num->bool)->(num->real)->real)
                   ((m:num)..(k:num))
                  (a:num->real))
                  ((real_sub:real->real->real) ((v:num->real) (k:num))
                  ((v:num->real) ((k:num) + 1)))))
             ((real_mul:real->real->real)
              ((sum:(num->bool)->(num->real)->real)
               ((m:num)..(n:num) + 1)
              (a:num->real))
             ((v:num->real) ((n:num) + 1))))
        ==> (m:num) <= (SUC:num->num) (n:num) + 1
        ==> (sum:(num->bool)->(num->real)->real)
            ((m:num)..(SUC:num->num) (n:num) + 1)
            (\(i:num).
                 (real_mul:real->real->real) ((a:num->real) (i:num))
                 ((v:num->real) (i:num))) =
            (real_add:real->real->real)
            ((sum:(num->bool)->(num->real)->real)
             ((m:num)..(SUC:num->num) (n:num))
            (\(k:num).
                 (real_mul:real->real->real)
                 ((sum:(num->bool)->(num->real)->real)
                  ((m:num)..(k:num))
                 (a:num->real))
                 ((real_sub:real->real->real) ((v:num->real) (k:num))
                 ((v:num->real) ((k:num) + 1)))))
            ((real_mul:real->real->real)
             ((sum:(num->bool)->(num->real)->real)
              ((m:num)..(SUC:num->num) (n:num) + 1)
             (a:num->real))
            ((v:num->real) ((SUC:num->num) (n:num) + 1))) [11]
    proof
      let n be num;
      assume (m:num) <= (n:num) + 1
             ==> (sum:(num->bool)->(num->real)->real)
                 ((m:num)..(n:num) + 1)
                 (\(i:num).
                      (real_mul:real->real->real)
                      ((a:num->real) (i:num))
                      ((v:num->real) (i:num))) =
                 (real_add:real->real->real)
                 ((sum:(num->bool)->(num->real)->real)
                  ((m:num)..(n:num))
                 (\(k:num).
                      (real_mul:real->real->real)
                      ((sum:(num->bool)->(num->real)->real)
                       ((m:num)..(k:num))
                      (a:num->real))
                      ((real_sub:real->real->real)
                       ((v:num->real) (k:num))
                      ((v:num->real) ((k:num) + 1)))))
                 ((real_mul:real->real->real)
                  ((sum:(num->bool)->(num->real)->real)
                   ((m:num)..(n:num) + 1)
                  (a:num->real))
                 ((v:num->real) ((n:num) + 1))) [12];
      (m:num) <= (SUC:num->num) ((n:num) + 1)
      ==> (if (m:num) <= (SUC:num->num) ((n:num) + 1)
           then (real_add:real->real->real)
                ((sum:(num->bool)->(num->real)->real)
                 ((m:num)..(n:num) + 1)
                (\(i:num).
                     (real_mul:real->real->real)
                     ((a:num->real) (i:num))
                     ((v:num->real) (i:num))))
                ((real_mul:real->real->real)
                 ((a:num->real) ((SUC:num->num) ((n:num) + 1)))
                ((v:num->real) ((SUC:num->num) ((n:num) + 1))))
           else (sum:(num->bool)->(num->real)->real)
                ((m:num)..(n:num) + 1)
                (\(i:num).
                     (real_mul:real->real->real)
                     ((a:num->real) (i:num))
                     ((v:num->real) (i:num)))) =
          (real_add:real->real->real)
          (if (m:num) <= (SUC:num->num) (n:num)
           then (real_add:real->real->real)
                ((sum:(num->bool)->(num->real)->real)
                 ((m:num)..(n:num))
                (\(k:num).
                     (real_mul:real->real->real)
                     ((sum:(num->bool)->(num->real)->real)
                      ((m:num)..(k:num))
                     (a:num->real))
                     ((real_sub:real->real->real)
                      ((v:num->real) (k:num))
                     ((v:num->real) ((k:num) + 1)))))
                ((real_mul:real->real->real)
                 (if (m:num) <= (SUC:num->num) (n:num)
                  then (real_add:real->real->real)
                       ((sum:(num->bool)->(num->real)->real)
                        ((m:num)..(n:num))
                       (a:num->real))
                       ((a:num->real) ((SUC:num->num) (n:num)))
                  else (sum:(num->bool)->(num->real)->real)
                       ((m:num)..(n:num))
                       (a:num->real))
                ((real_sub:real->real->real)
                 ((v:num->real) ((SUC:num->num) (n:num)))
                ((v:num->real) ((SUC:num->num) ((n:num) + 1)))))
           else (sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
                (\(k:num).
                     (real_mul:real->real->real)
                     ((sum:(num->bool)->(num->real)->real)
                      ((m:num)..(k:num))
                     (a:num->real))
                     ((real_sub:real->real->real)
                      ((v:num->real) (k:num))
                     ((v:num->real) ((k:num) + 1)))))
          ((real_mul:real->real->real)
           (if (m:num) <= (SUC:num->num) ((n:num) + 1)
            then (real_add:real->real->real)
                 ((sum:(num->bool)->(num->real)->real)
                  ((m:num)..(n:num) + 1)
                 (a:num->real))
                 ((a:num->real) ((SUC:num->num) ((n:num) + 1)))
            else (sum:(num->bool)->(num->real)->real)
                 ((m:num)..(n:num) + 1)
                 (a:num->real))
          ((v:num->real) ((SUC:num->num) ((n:num) + 1)))) [13]
      proof
        assume (m:num) <= (SUC:num->num) ((n:num) + 1) [14];
        (m:num) = (SUC:num->num) ((n:num) + 1)
        ==> ((m:num) <= (n:num) + 1
             ==> (sum:(num->bool)->(num->real)->real)
                 ((m:num)..(n:num) + 1)
                 (\(i:num).
                      (real_mul:real->real->real)
                      ((a:num->real) (i:num))
                      ((v:num->real) (i:num))) =
                 (real_add:real->real->real)
                 ((sum:(num->bool)->(num->real)->real)
                  ((m:num)..(n:num))
                 (\(k:num).
                      (real_mul:real->real->real)
                      ((sum:(num->bool)->(num->real)->real)
                       ((m:num)..(k:num))
                      (a:num->real))
                      ((real_sub:real->real->real)
                       ((v:num->real) (k:num))
                      ((v:num->real) ((k:num) + 1)))))
                 ((real_mul:real->real->real)
                  ((sum:(num->bool)->(num->real)->real)
                   ((m:num)..(n:num) + 1)
                  (a:num->real))
                 ((v:num->real) ((n:num) + 1))))
        ==> (if (m:num) <= (SUC:num->num) ((n:num) + 1)
             then (real_add:real->real->real)
                  ((sum:(num->bool)->(num->real)->real)
                   ((m:num)..(n:num) + 1)
                  (\(i:num).
                       (real_mul:real->real->real)
                       ((a:num->real) (i:num))
                       ((v:num->real) (i:num))))
                  ((real_mul:real->real->real)
                   ((a:num->real) ((SUC:num->num) ((n:num) + 1)))
                  ((v:num->real) ((SUC:num->num) ((n:num) + 1))))
             else (sum:(num->bool)->(num->real)->real)
                  ((m:num)..(n:num) + 1)
                  (\(i:num).
                       (real_mul:real->real->real)
                       ((a:num->real) (i:num))
                       ((v:num->real) (i:num)))) =
            (real_add:real->real->real)
            (if (m:num) <= (SUC:num->num) (n:num)
             then (real_add:real->real->real)
                  ((sum:(num->bool)->(num->real)->real)
                   ((m:num)..(n:num))
                  (\(k:num).
                       (real_mul:real->real->real)
                       ((sum:(num->bool)->(num->real)->real)
                        ((m:num)..(k:num))
                       (a:num->real))
                       ((real_sub:real->real->real)
                        ((v:num->real) (k:num))
                       ((v:num->real) ((k:num) + 1)))))
                  ((real_mul:real->real->real)
                   (if (m:num) <= (SUC:num->num) (n:num)
                    then (real_add:real->real->real)
                         ((sum:(num->bool)->(num->real)->real)
                          ((m:num)..(n:num))
                         (a:num->real))
                         ((a:num->real) ((SUC:num->num) (n:num)))
                    else (sum:(num->bool)->(num->real)->real)
                         ((m:num)..(n:num))
                         (a:num->real))
                  ((real_sub:real->real->real)
                   ((v:num->real) ((SUC:num->num) (n:num)))
                  ((v:num->real) ((SUC:num->num) ((n:num) + 1)))))
             else (sum:(num->bool)->(num->real)->real)
                  ((m:num)..(n:num))
                  (\(k:num).
                       (real_mul:real->real->real)
                       ((sum:(num->bool)->(num->real)->real)
                        ((m:num)..(k:num))
                       (a:num->real))
                       ((real_sub:real->real->real)
                        ((v:num->real) (k:num))
                       ((v:num->real) ((k:num) + 1)))))
            ((real_mul:real->real->real)
             (if (m:num) <= (SUC:num->num) ((n:num) + 1)
              then (real_add:real->real->real)
                   ((sum:(num->bool)->(num->real)->real)
                    ((m:num)..(n:num) + 1)
                   (a:num->real))
                   ((a:num->real) ((SUC:num->num) ((n:num) + 1)))
              else (sum:(num->bool)->(num->real)->real)
                   ((m:num)..(n:num) + 1)
                   (a:num->real))
            ((v:num->real) ((SUC:num->num) ((n:num) + 1)))) [15]
        proof
          assume (m:num) = (SUC:num->num) ((n:num) + 1) [16];
          ((SUC:num->num) ((n:num) + 1) <= (n:num) + 1
           ==> (real_of_num:num->real)0 =
               (real_add:real->real->real) ((real_of_num:num->real)0)
               ((real_mul:real->real->real) ((real_of_num:num->real)0)
               ((v:num->real) ((n:num) + 1))))
          ==> (real_add:real->real->real) ((real_of_num:num->real)0)
              ((real_mul:real->real->real)
               ((a:num->real) ((SUC:num->num) ((n:num) + 1)))
              ((v:num->real) ((SUC:num->num) ((n:num) + 1)))) =
              (real_add:real->real->real) ((real_of_num:num->real)0)
              ((real_mul:real->real->real)
               ((real_add:real->real->real) ((real_of_num:num->real)0)
               ((a:num->real) ((SUC:num->num) ((n:num) + 1))))
              ((v:num->real) ((SUC:num->num) ((n:num) + 1)))) [17]
            by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),14,16;
          ((SUC:num->num) ((n:num) + 1) <= (n:num) + 1
           ==> (sum:(num->bool)->(num->real)->real)
               ((SUC:num->num) ((n:num) + 1)..(n:num) + 1)
               (\(i:num).
                    (real_mul:real->real->real) ((a:num->real) (i:num))
                    ((v:num->real) (i:num))) =
               (real_add:real->real->real)
               ((sum:(num->bool)->(num->real)->real)
                ((SUC:num->num) ((n:num) + 1)..(n:num))
               (\(k:num).
                    (real_mul:real->real->real)
                    ((sum:(num->bool)->(num->real)->real)
                     ((SUC:num->num) ((n:num) + 1)..(k:num))
                    (a:num->real))
                    ((real_sub:real->real->real)
                     ((v:num->real) (k:num))
                    ((v:num->real) ((k:num) + 1)))))
               ((real_mul:real->real->real)
                ((sum:(num->bool)->(num->real)->real)
                 ((SUC:num->num) ((n:num) + 1)..(n:num) + 1)
                (a:num->real))
               ((v:num->real) ((n:num) + 1))))
          ==> (real_add:real->real->real)
              ((sum:(num->bool)->(num->real)->real)
               ((SUC:num->num) ((n:num) + 1)..(n:num) + 1)
              (\(i:num).
                   (real_mul:real->real->real) ((a:num->real) (i:num))
                   ((v:num->real) (i:num))))
              ((real_mul:real->real->real)
               ((a:num->real) ((SUC:num->num) ((n:num) + 1)))
              ((v:num->real) ((SUC:num->num) ((n:num) + 1)))) =
              (real_add:real->real->real)
              ((sum:(num->bool)->(num->real)->real)
               ((SUC:num->num) ((n:num) + 1)..(n:num))
              (\(k:num).
                   (real_mul:real->real->real)
                   ((sum:(num->bool)->(num->real)->real)
                    ((SUC:num->num) ((n:num) + 1)..(k:num))
                   (a:num->real))
                   ((real_sub:real->real->real) ((v:num->real) (k:num))
                   ((v:num->real) ((k:num) + 1)))))
              ((real_mul:real->real->real)
               ((real_add:real->real->real)
                ((sum:(num->bool)->(num->real)->real)
                 ((SUC:num->num) ((n:num) + 1)..(n:num) + 1)
                (a:num->real))
               ((a:num->real) ((SUC:num->num) ((n:num) + 1))))
              ((v:num->real) ((SUC:num->num) ((n:num) + 1)))) [18]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [SUM_TRIV_NUMSEG; ARITH_RULE (parse_term "n < SUC n /\\ n < SUC(n + 1)")]),14,16,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LE_SUC; ARITH_RULE (parse_term "~(n + 1 <= n)")]),14,16,18;
        ~((m:num) = (SUC:num->num) ((n:num) + 1))
        ==> ((m:num) <= (n:num) + 1
             ==> (sum:(num->bool)->(num->real)->real)
                 ((m:num)..(n:num) + 1)
                 (\(i:num).
                      (real_mul:real->real->real)
                      ((a:num->real) (i:num))
                      ((v:num->real) (i:num))) =
                 (real_add:real->real->real)
                 ((sum:(num->bool)->(num->real)->real)
                  ((m:num)..(n:num))
                 (\(k:num).
                      (real_mul:real->real->real)
                      ((sum:(num->bool)->(num->real)->real)
                       ((m:num)..(k:num))
                      (a:num->real))
                      ((real_sub:real->real->real)
                       ((v:num->real) (k:num))
                      ((v:num->real) ((k:num) + 1)))))
                 ((real_mul:real->real->real)
                  ((sum:(num->bool)->(num->real)->real)
                   ((m:num)..(n:num) + 1)
                  (a:num->real))
                 ((v:num->real) ((n:num) + 1))))
        ==> (if (m:num) <= (SUC:num->num) ((n:num) + 1)
             then (real_add:real->real->real)
                  ((sum:(num->bool)->(num->real)->real)
                   ((m:num)..(n:num) + 1)
                  (\(i:num).
                       (real_mul:real->real->real)
                       ((a:num->real) (i:num))
                       ((v:num->real) (i:num))))
                  ((real_mul:real->real->real)
                   ((a:num->real) ((SUC:num->num) ((n:num) + 1)))
                  ((v:num->real) ((SUC:num->num) ((n:num) + 1))))
             else (sum:(num->bool)->(num->real)->real)
                  ((m:num)..(n:num) + 1)
                  (\(i:num).
                       (real_mul:real->real->real)
                       ((a:num->real) (i:num))
                       ((v:num->real) (i:num)))) =
            (real_add:real->real->real)
            (if (m:num) <= (SUC:num->num) (n:num)
             then (real_add:real->real->real)
                  ((sum:(num->bool)->(num->real)->real)
                   ((m:num)..(n:num))
                  (\(k:num).
                       (real_mul:real->real->real)
                       ((sum:(num->bool)->(num->real)->real)
                        ((m:num)..(k:num))
                       (a:num->real))
                       ((real_sub:real->real->real)
                        ((v:num->real) (k:num))
                       ((v:num->real) ((k:num) + 1)))))
                  ((real_mul:real->real->real)
                   (if (m:num) <= (SUC:num->num) (n:num)
                    then (real_add:real->real->real)
                         ((sum:(num->bool)->(num->real)->real)
                          ((m:num)..(n:num))
                         (a:num->real))
                         ((a:num->real) ((SUC:num->num) (n:num)))
                    else (sum:(num->bool)->(num->real)->real)
                         ((m:num)..(n:num))
                         (a:num->real))
                  ((real_sub:real->real->real)
                   ((v:num->real) ((SUC:num->num) (n:num)))
                  ((v:num->real) ((SUC:num->num) ((n:num) + 1)))))
             else (sum:(num->bool)->(num->real)->real)
                  ((m:num)..(n:num))
                  (\(k:num).
                       (real_mul:real->real->real)
                       ((sum:(num->bool)->(num->real)->real)
                        ((m:num)..(k:num))
                       (a:num->real))
                       ((real_sub:real->real->real)
                        ((v:num->real) (k:num))
                       ((v:num->real) ((k:num) + 1)))))
            ((real_mul:real->real->real)
             (if (m:num) <= (SUC:num->num) ((n:num) + 1)
              then (real_add:real->real->real)
                   ((sum:(num->bool)->(num->real)->real)
                    ((m:num)..(n:num) + 1)
                   (a:num->real))
                   ((a:num->real) ((SUC:num->num) ((n:num) + 1)))
              else (sum:(num->bool)->(num->real)->real)
                   ((m:num)..(n:num) + 1)
                   (a:num->real))
            ((v:num->real) ((SUC:num->num) ((n:num) + 1)))) [19]
        proof
          assume ~((m:num) = (SUC:num->num) ((n:num) + 1)) [20];
          (m:num) <= (n:num) + 1 [21]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_ARITH_TAC),14,20;
          (real_add:real->real->real)
          ((real_mul:real->real->real)
           ((v:num->real) ((SUC:num->num) (n:num)))
          ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
          (a:num->real)))
          ((real_mul:real->real->real)
           ((v:num->real) ((SUC:num->num) (n:num)))
          ((a:num->real) ((SUC:num->num) (n:num)))) =
          (real_add:real->real->real)
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((a:num->real) ((SUC:num->num) (n:num)))
           ((real_sub:real->real->real)
            ((v:num->real) ((SUC:num->num) (n:num)))
           ((v:num->real) ((SUC:num->num) ((SUC:num->num) (n:num))))))
          ((real_mul:real->real->real)
           ((a:num->real) ((SUC:num->num) (n:num)))
          ((v:num->real) ((SUC:num->num) ((SUC:num->num) (n:num))))))
          ((real_mul:real->real->real)
           ((v:num->real) ((SUC:num->num) (n:num)))
          ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
          (a:num->real))) [22]
            by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),14,20;
          (real_add:real->real->real)
          ((real_mul:real->real->real)
           ((v:num->real) ((SUC:num->num) (n:num)))
          ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
          (a:num->real)))
          ((real_mul:real->real->real)
           ((v:num->real) ((SUC:num->num) (n:num)))
          ((a:num->real) ((SUC:num->num) (n:num)))) =
          (real_add:real->real->real)
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((a:num->real) ((SUC:num->num) (n:num)))
           ((real_sub:real->real->real)
            ((v:num->real) ((SUC:num->num) (n:num)))
           ((v:num->real) ((SUC:num->num) ((SUC:num->num) (n:num))))))
          ((real_mul:real->real->real)
           ((a:num->real) ((SUC:num->num) (n:num)))
          ((v:num->real) ((SUC:num->num) ((SUC:num->num) (n:num))))))
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_sub:real->real->real)
             ((v:num->real) ((SUC:num->num) (n:num)))
            ((v:num->real) ((SUC:num->num) ((SUC:num->num) (n:num)))))
           ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
           (a:num->real)))
          ((real_mul:real->real->real)
           ((v:num->real) ((SUC:num->num) ((SUC:num->num) (n:num))))
          ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
          (a:num->real)))) [23]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_SUB_ADD; REAL_SUB_RDISTRIB]),14,20,22;
          (real_mul:real->real->real)
          ((v:num->real) ((SUC:num->num) (n:num)))
          ((real_add:real->real->real)
           ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
           (a:num->real))
          ((a:num->real) ((SUC:num->num) (n:num)))) =
          (real_add:real->real->real)
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((a:num->real) ((SUC:num->num) (n:num)))
           ((real_sub:real->real->real)
            ((v:num->real) ((SUC:num->num) (n:num)))
           ((v:num->real) ((SUC:num->num) ((SUC:num->num) (n:num))))))
          ((real_mul:real->real->real)
           ((a:num->real) ((SUC:num->num) (n:num)))
          ((v:num->real) ((SUC:num->num) ((SUC:num->num) (n:num))))))
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_sub:real->real->real)
             ((v:num->real) ((SUC:num->num) (n:num)))
            ((v:num->real) ((SUC:num->num) ((SUC:num->num) (n:num)))))
           ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
           (a:num->real)))
          ((real_mul:real->real->real)
           ((v:num->real) ((SUC:num->num) ((SUC:num->num) (n:num))))
          ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
          (a:num->real)))) [24]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [REAL_ADD_LDISTRIB; GSYM SUM_CMUL; GSYM SUM_ADD_NUMSEG]),14,20,23;
          (real_mul:real->real->real)
          ((real_add:real->real->real)
           ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
           (a:num->real))
          ((a:num->real) ((SUC:num->num) (n:num))))
          ((v:num->real) ((SUC:num->num) (n:num))) =
          (real_add:real->real->real)
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((a:num->real) ((SUC:num->num) (n:num)))
           ((real_sub:real->real->real)
            ((v:num->real) ((SUC:num->num) (n:num)))
           ((v:num->real) ((SUC:num->num) ((SUC:num->num) (n:num))))))
          ((real_mul:real->real->real)
           ((a:num->real) ((SUC:num->num) (n:num)))
          ((v:num->real) ((SUC:num->num) ((SUC:num->num) (n:num))))))
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_sub:real->real->real)
             ((v:num->real) ((SUC:num->num) (n:num)))
            ((v:num->real) ((SUC:num->num) ((SUC:num->num) (n:num)))))
           ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
           (a:num->real)))
          ((real_mul:real->real->real)
           ((v:num->real) ((SUC:num->num) ((SUC:num->num) (n:num))))
          ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
          (a:num->real)))) [25]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM]),14,20,24;
          (real_mul:real->real->real)
          ((real_add:real->real->real)
           ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
           (a:num->real))
          ((a:num->real) ((SUC:num->num) (n:num))))
          ((v:num->real) ((SUC:num->num) (n:num))) =
          (real_add:real->real->real)
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
            (a:num->real))
           ((real_sub:real->real->real)
            ((v:num->real) ((SUC:num->num) (n:num)))
           ((v:num->real) ((SUC:num->num) ((SUC:num->num) (n:num))))))
          ((real_mul:real->real->real)
           ((a:num->real) ((SUC:num->num) (n:num)))
          ((real_sub:real->real->real)
           ((v:num->real) ((SUC:num->num) (n:num)))
          ((v:num->real) ((SUC:num->num) ((SUC:num->num) (n:num)))))))
          ((real_mul:real->real->real)
           ((real_add:real->real->real)
            ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
            (a:num->real))
           ((a:num->real) ((SUC:num->num) (n:num))))
          ((v:num->real) ((SUC:num->num) ((SUC:num->num) (n:num))))) [26]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "(s1 * (v - w) + x) + (s2 + y) * w =\n    (x + y * w) + (v - w) * s1 + w * s2")]),14,20,25;
          (real_mul:real->real->real)
          (if (m:num) <= (SUC:num->num) (n:num)
           then (real_add:real->real->real)
                ((sum:(num->bool)->(num->real)->real)
                 ((m:num)..(n:num))
                (a:num->real))
                ((a:num->real) ((SUC:num->num) (n:num)))
           else (sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
                (a:num->real))
          ((v:num->real) ((SUC:num->num) (n:num))) =
          (real_add:real->real->real)
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
            (a:num->real))
           ((real_sub:real->real->real)
            ((v:num->real) ((SUC:num->num) (n:num)))
           ((v:num->real) ((SUC:num->num) ((SUC:num->num) (n:num))))))
          ((real_mul:real->real->real)
           ((a:num->real) ((SUC:num->num) (n:num)))
          ((real_sub:real->real->real)
           ((v:num->real) ((SUC:num->num) (n:num)))
          ((v:num->real) ((SUC:num->num) ((SUC:num->num) (n:num)))))))
          ((real_mul:real->real->real)
           (if (m:num) <= (SUC:num->num) (n:num)
            then (real_add:real->real->real)
                 ((sum:(num->bool)->(num->real)->real)
                  ((m:num)..(n:num))
                 (a:num->real))
                 ((a:num->real) ((SUC:num->num) (n:num)))
            else (sum:(num->bool)->(num->real)->real)
                 ((m:num)..(n:num))
                 (a:num->real))
          ((v:num->real) ((SUC:num->num) ((SUC:num->num) (n:num))))) [27]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [ARITH_RULE
     (parse_term "m <= SUC(n + 1) /\\ ~(m = SUC(n + 1)) ==> m <= SUC n")]),14,20,26;
          (real_mul:real->real->real)
          ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num) + 1)
          (a:num->real))
          ((v:num->real) ((n:num) + 1)) =
          (real_add:real->real->real)
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
            (a:num->real))
           ((real_sub:real->real->real)
            ((v:num->real) ((SUC:num->num) (n:num)))
           ((v:num->real) ((SUC:num->num) ((n:num) + 1)))))
          ((real_mul:real->real->real)
           ((a:num->real) ((SUC:num->num) (n:num)))
          ((real_sub:real->real->real)
           ((v:num->real) ((SUC:num->num) (n:num)))
          ((v:num->real) ((SUC:num->num) ((n:num) + 1))))))
          ((real_mul:real->real->real)
           ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num) + 1)
           (a:num->real))
          ((v:num->real) ((SUC:num->num) ((n:num) + 1)))) [28]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM ADD1; SUM_CLAUSES_NUMSEG]),14,20,27;
          (real_add:real->real->real)
          ((real_mul:real->real->real)
           ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num) + 1)
           (a:num->real))
          ((v:num->real) ((n:num) + 1)))
          ((real_mul:real->real->real)
           ((a:num->real) ((SUC:num->num) ((n:num) + 1)))
          ((v:num->real) ((SUC:num->num) ((n:num) + 1)))) =
          (real_add:real->real->real)
          ((real_mul:real->real->real)
           ((real_add:real->real->real)
            ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
            (a:num->real))
           ((a:num->real) ((SUC:num->num) (n:num))))
          ((real_sub:real->real->real)
           ((v:num->real) ((SUC:num->num) (n:num)))
          ((v:num->real) ((SUC:num->num) ((n:num) + 1)))))
          ((real_mul:real->real->real)
           ((real_add:real->real->real)
            ((sum:(num->bool)->(num->real)->real)
             ((m:num)..(n:num) + 1)
            (a:num->real))
           ((a:num->real) ((SUC:num->num) ((n:num) + 1))))
          ((v:num->real) ((SUC:num->num) ((n:num) + 1)))) [29]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_ADD_ASSOC; REAL_ADD_RDISTRIB; REAL_EQ_ADD_RCANCEL]),14,20,28;
          (real_add:real->real->real)
          ((real_add:real->real->real)
           ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
           (\(k:num).
                (real_mul:real->real->real)
                ((sum:(num->bool)->(num->real)->real)
                 ((m:num)..(k:num))
                (a:num->real))
                ((real_sub:real->real->real) ((v:num->real) (k:num))
                ((v:num->real) ((k:num) + 1)))))
          ((real_mul:real->real->real)
           ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num) + 1)
           (a:num->real))
          ((v:num->real) ((n:num) + 1))))
          ((real_mul:real->real->real)
           ((a:num->real) ((SUC:num->num) ((n:num) + 1)))
          ((v:num->real) ((SUC:num->num) ((n:num) + 1)))) =
          (real_add:real->real->real)
          ((real_add:real->real->real)
           ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
           (\(k:num).
                (real_mul:real->real->real)
                ((sum:(num->bool)->(num->real)->real)
                 ((m:num)..(k:num))
                (a:num->real))
                ((real_sub:real->real->real) ((v:num->real) (k:num))
                ((v:num->real) ((k:num) + 1)))))
          ((real_mul:real->real->real)
           ((real_add:real->real->real)
            ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
            (a:num->real))
           ((a:num->real) ((SUC:num->num) (n:num))))
          ((real_sub:real->real->real)
           ((v:num->real) ((SUC:num->num) (n:num)))
          ((v:num->real) ((SUC:num->num) ((n:num) + 1))))))
          ((real_mul:real->real->real)
           ((real_add:real->real->real)
            ((sum:(num->bool)->(num->real)->real)
             ((m:num)..(n:num) + 1)
            (a:num->real))
           ((a:num->real) ((SUC:num->num) ((n:num) + 1))))
          ((v:num->real) ((SUC:num->num) ((n:num) + 1)))) [30]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM REAL_ADD_ASSOC; REAL_EQ_ADD_LCANCEL]),14,20,29;
          (real_add:real->real->real)
          ((real_add:real->real->real)
           ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
           (\(k:num).
                (real_mul:real->real->real)
                ((sum:(num->bool)->(num->real)->real)
                 ((m:num)..(k:num))
                (a:num->real))
                ((real_sub:real->real->real) ((v:num->real) (k:num))
                ((v:num->real) ((k:num) + 1)))))
          ((real_mul:real->real->real)
           ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num) + 1)
           (a:num->real))
          ((v:num->real) ((n:num) + 1))))
          ((real_mul:real->real->real)
           ((a:num->real) ((SUC:num->num) ((n:num) + 1)))
          ((v:num->real) ((SUC:num->num) ((n:num) + 1)))) =
          (real_add:real->real->real)
          (if (m:num) <= (SUC:num->num) ((n:num) + 1) /\
              ~((m:num) = (SUC:num->num) ((n:num) + 1))
           then (real_add:real->real->real)
                ((sum:(num->bool)->(num->real)->real)
                 ((m:num)..(n:num))
                (\(k:num).
                     (real_mul:real->real->real)
                     ((sum:(num->bool)->(num->real)->real)
                      ((m:num)..(k:num))
                     (a:num->real))
                     ((real_sub:real->real->real)
                      ((v:num->real) (k:num))
                     ((v:num->real) ((k:num) + 1)))))
                ((real_mul:real->real->real)
                 (if (m:num) <= (SUC:num->num) ((n:num) + 1) /\
                     ~((m:num) = (SUC:num->num) ((n:num) + 1))
                  then (real_add:real->real->real)
                       ((sum:(num->bool)->(num->real)->real)
                        ((m:num)..(n:num))
                       (a:num->real))
                       ((a:num->real) ((SUC:num->num) (n:num)))
                  else (sum:(num->bool)->(num->real)->real)
                       ((m:num)..(n:num))
                       (a:num->real))
                ((real_sub:real->real->real)
                 ((v:num->real) ((SUC:num->num) (n:num)))
                ((v:num->real) ((SUC:num->num) ((n:num) + 1)))))
           else (sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
                (\(k:num).
                     (real_mul:real->real->real)
                     ((sum:(num->bool)->(num->real)->real)
                      ((m:num)..(k:num))
                     (a:num->real))
                     ((real_sub:real->real->real)
                      ((v:num->real) (k:num))
                     ((v:num->real) ((k:num) + 1)))))
          ((real_mul:real->real->real)
           ((real_add:real->real->real)
            ((sum:(num->bool)->(num->real)->real)
             ((m:num)..(n:num) + 1)
            (a:num->real))
           ((a:num->real) ((SUC:num->num) ((n:num) + 1))))
          ((v:num->real) ((SUC:num->num) ((n:num) + 1)))) [31]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),14,20,30;
          (real_add:real->real->real)
          ((real_add:real->real->real)
           ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
           (\(k:num).
                (real_mul:real->real->real)
                ((sum:(num->bool)->(num->real)->real)
                 ((m:num)..(k:num))
                (a:num->real))
                ((real_sub:real->real->real) ((v:num->real) (k:num))
                ((v:num->real) ((k:num) + 1)))))
          ((real_mul:real->real->real)
           ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num) + 1)
           (a:num->real))
          ((v:num->real) ((n:num) + 1))))
          ((real_mul:real->real->real)
           ((a:num->real) ((SUC:num->num) ((n:num) + 1)))
          ((v:num->real) ((SUC:num->num) ((n:num) + 1)))) =
          (real_add:real->real->real)
          (if (m:num) <= (SUC:num->num) (n:num)
           then (real_add:real->real->real)
                ((sum:(num->bool)->(num->real)->real)
                 ((m:num)..(n:num))
                (\(k:num).
                     (real_mul:real->real->real)
                     ((sum:(num->bool)->(num->real)->real)
                      ((m:num)..(k:num))
                     (a:num->real))
                     ((real_sub:real->real->real)
                      ((v:num->real) (k:num))
                     ((v:num->real) ((k:num) + 1)))))
                ((real_mul:real->real->real)
                 (if (m:num) <= (SUC:num->num) (n:num)
                  then (real_add:real->real->real)
                       ((sum:(num->bool)->(num->real)->real)
                        ((m:num)..(n:num))
                       (a:num->real))
                       ((a:num->real) ((SUC:num->num) (n:num)))
                  else (sum:(num->bool)->(num->real)->real)
                       ((m:num)..(n:num))
                       (a:num->real))
                ((real_sub:real->real->real)
                 ((v:num->real) ((SUC:num->num) (n:num)))
                ((v:num->real) ((SUC:num->num) ((n:num) + 1)))))
           else (sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
                (\(k:num).
                     (real_mul:real->real->real)
                     ((sum:(num->bool)->(num->real)->real)
                      ((m:num)..(k:num))
                     (a:num->real))
                     ((real_sub:real->real->real)
                      ((v:num->real) (k:num))
                     ((v:num->real) ((k:num) + 1)))))
          ((real_mul:real->real->real)
           ((real_add:real->real->real)
            ((sum:(num->bool)->(num->real)->real)
             ((m:num)..(n:num) + 1)
            (a:num->real))
           ((a:num->real) ((SUC:num->num) ((n:num) + 1))))
          ((v:num->real) ((SUC:num->num) ((n:num) + 1)))) [32]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC
  [ARITH_RULE
     (parse_term "m <= SUC n <=> m <= SUC(n + 1) /\\ ~(m = SUC(n + 1))")]),14,20,31;
          (if (m:num) <= (SUC:num->num) ((n:num) + 1)
           then (real_add:real->real->real)
                ((real_add:real->real->real)
                 ((sum:(num->bool)->(num->real)->real)
                  ((m:num)..(n:num))
                 (\(k:num).
                      (real_mul:real->real->real)
                      ((sum:(num->bool)->(num->real)->real)
                       ((m:num)..(k:num))
                      (a:num->real))
                      ((real_sub:real->real->real)
                       ((v:num->real) (k:num))
                      ((v:num->real) ((k:num) + 1)))))
                ((real_mul:real->real->real)
                 ((sum:(num->bool)->(num->real)->real)
                  ((m:num)..(n:num) + 1)
                 (a:num->real))
                ((v:num->real) ((n:num) + 1))))
                ((real_mul:real->real->real)
                 ((a:num->real) ((SUC:num->num) ((n:num) + 1)))
                ((v:num->real) ((SUC:num->num) ((n:num) + 1))))
           else (real_add:real->real->real)
                ((sum:(num->bool)->(num->real)->real)
                 ((m:num)..(n:num))
                (\(k:num).
                     (real_mul:real->real->real)
                     ((sum:(num->bool)->(num->real)->real)
                      ((m:num)..(k:num))
                     (a:num->real))
                     ((real_sub:real->real->real)
                      ((v:num->real) (k:num))
                     ((v:num->real) ((k:num) + 1)))))
                ((real_mul:real->real->real)
                 ((sum:(num->bool)->(num->real)->real)
                  ((m:num)..(n:num) + 1)
                 (a:num->real))
                ((v:num->real) ((n:num) + 1)))) =
          (real_add:real->real->real)
          (if (m:num) <= (SUC:num->num) (n:num)
           then (real_add:real->real->real)
                ((sum:(num->bool)->(num->real)->real)
                 ((m:num)..(n:num))
                (\(k:num).
                     (real_mul:real->real->real)
                     ((sum:(num->bool)->(num->real)->real)
                      ((m:num)..(k:num))
                     (a:num->real))
                     ((real_sub:real->real->real)
                      ((v:num->real) (k:num))
                     ((v:num->real) ((k:num) + 1)))))
                ((real_mul:real->real->real)
                 (if (m:num) <= (SUC:num->num) (n:num)
                  then (real_add:real->real->real)
                       ((sum:(num->bool)->(num->real)->real)
                        ((m:num)..(n:num))
                       (a:num->real))
                       ((a:num->real) ((SUC:num->num) (n:num)))
                  else (sum:(num->bool)->(num->real)->real)
                       ((m:num)..(n:num))
                       (a:num->real))
                ((real_sub:real->real->real)
                 ((v:num->real) ((SUC:num->num) (n:num)))
                ((v:num->real) ((SUC:num->num) ((n:num) + 1)))))
           else (sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
                (\(k:num).
                     (real_mul:real->real->real)
                     ((sum:(num->bool)->(num->real)->real)
                      ((m:num)..(k:num))
                     (a:num->real))
                     ((real_sub:real->real->real)
                      ((v:num->real) (k:num))
                     ((v:num->real) ((k:num) + 1)))))
          ((real_mul:real->real->real)
           (if (m:num) <= (SUC:num->num) ((n:num) + 1)
            then (real_add:real->real->real)
                 ((sum:(num->bool)->(num->real)->real)
                  ((m:num)..(n:num) + 1)
                 (a:num->real))
                 ((a:num->real) ((SUC:num->num) ((n:num) + 1)))
            else (sum:(num->bool)->(num->real)->real)
                 ((m:num)..(n:num) + 1)
                 (a:num->real))
          ((v:num->real) ((SUC:num->num) ((n:num) + 1)))) [33]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),14,20,32;
          (sum:(num->bool)->(num->real)->real) ((m:num)..(n:num) + 1)
          (\(i:num).
               (real_mul:real->real->real) ((a:num->real) (i:num))
               ((v:num->real) (i:num))) =
          (real_add:real->real->real)
          ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
          (\(k:num).
               (real_mul:real->real->real)
               ((sum:(num->bool)->(num->real)->real) ((m:num)..(k:num))
               (a:num->real))
               ((real_sub:real->real->real) ((v:num->real) (k:num))
               ((v:num->real) ((k:num) + 1)))))
          ((real_mul:real->real->real)
           ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num) + 1)
           (a:num->real))
          ((v:num->real) ((n:num) + 1)))
          ==> (if (m:num) <= (SUC:num->num) ((n:num) + 1)
               then (real_add:real->real->real)
                    ((sum:(num->bool)->(num->real)->real)
                     ((m:num)..(n:num) + 1)
                    (\(i:num).
                         (real_mul:real->real->real)
                         ((a:num->real) (i:num))
                         ((v:num->real) (i:num))))
                    ((real_mul:real->real->real)
                     ((a:num->real) ((SUC:num->num) ((n:num) + 1)))
                    ((v:num->real) ((SUC:num->num) ((n:num) + 1))))
               else (sum:(num->bool)->(num->real)->real)
                    ((m:num)..(n:num) + 1)
                    (\(i:num).
                         (real_mul:real->real->real)
                         ((a:num->real) (i:num))
                         ((v:num->real) (i:num)))) =
              (real_add:real->real->real)
              (if (m:num) <= (SUC:num->num) (n:num)
               then (real_add:real->real->real)
                    ((sum:(num->bool)->(num->real)->real)
                     ((m:num)..(n:num))
                    (\(k:num).
                         (real_mul:real->real->real)
                         ((sum:(num->bool)->(num->real)->real)
                          ((m:num)..(k:num))
                         (a:num->real))
                         ((real_sub:real->real->real)
                          ((v:num->real) (k:num))
                         ((v:num->real) ((k:num) + 1)))))
                    ((real_mul:real->real->real)
                     (if (m:num) <= (SUC:num->num) (n:num)
                      then (real_add:real->real->real)
                           ((sum:(num->bool)->(num->real)->real)
                            ((m:num)..(n:num))
                           (a:num->real))
                           ((a:num->real) ((SUC:num->num) (n:num)))
                      else (sum:(num->bool)->(num->real)->real)
                           ((m:num)..(n:num))
                           (a:num->real))
                    ((real_sub:real->real->real)
                     ((v:num->real) ((SUC:num->num) (n:num)))
                    ((v:num->real) ((SUC:num->num) ((n:num) + 1)))))
               else (sum:(num->bool)->(num->real)->real)
                    ((m:num)..(n:num))
                    (\(k:num).
                         (real_mul:real->real->real)
                         ((sum:(num->bool)->(num->real)->real)
                          ((m:num)..(k:num))
                         (a:num->real))
                         ((real_sub:real->real->real)
                          ((v:num->real) (k:num))
                         ((v:num->real) ((k:num) + 1)))))
              ((real_mul:real->real->real)
               (if (m:num) <= (SUC:num->num) ((n:num) + 1)
                then (real_add:real->real->real)
                     ((sum:(num->bool)->(num->real)->real)
                      ((m:num)..(n:num) + 1)
                     (a:num->real))
                     ((a:num->real) ((SUC:num->num) ((n:num) + 1)))
                else (sum:(num->bool)->(num->real)->real)
                     ((m:num)..(n:num) + 1)
                     (a:num->real))
              ((v:num->real) ((SUC:num->num) ((n:num) + 1)))) [34]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN SUBST1_TAC),14,20,33;
          ((m:num) <= (n:num) + 1
           ==> (sum:(num->bool)->(num->real)->real)
               ((m:num)..(n:num) + 1)
               (\(i:num).
                    (real_mul:real->real->real) ((a:num->real) (i:num))
                    ((v:num->real) (i:num))) =
               (real_add:real->real->real)
               ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
               (\(k:num).
                    (real_mul:real->real->real)
                    ((sum:(num->bool)->(num->real)->real)
                     ((m:num)..(k:num))
                    (a:num->real))
                    ((real_sub:real->real->real)
                     ((v:num->real) (k:num))
                    ((v:num->real) ((k:num) + 1)))))
               ((real_mul:real->real->real)
                ((sum:(num->bool)->(num->real)->real)
                 ((m:num)..(n:num) + 1)
                (a:num->real))
               ((v:num->real) ((n:num) + 1))))
          ==> (if (m:num) <= (SUC:num->num) ((n:num) + 1)
               then (real_add:real->real->real)
                    ((sum:(num->bool)->(num->real)->real)
                     ((m:num)..(n:num) + 1)
                    (\(i:num).
                         (real_mul:real->real->real)
                         ((a:num->real) (i:num))
                         ((v:num->real) (i:num))))
                    ((real_mul:real->real->real)
                     ((a:num->real) ((SUC:num->num) ((n:num) + 1)))
                    ((v:num->real) ((SUC:num->num) ((n:num) + 1))))
               else (sum:(num->bool)->(num->real)->real)
                    ((m:num)..(n:num) + 1)
                    (\(i:num).
                         (real_mul:real->real->real)
                         ((a:num->real) (i:num))
                         ((v:num->real) (i:num)))) =
              (real_add:real->real->real)
              (if (m:num) <= (SUC:num->num) (n:num)
               then (real_add:real->real->real)
                    ((sum:(num->bool)->(num->real)->real)
                     ((m:num)..(n:num))
                    (\(k:num).
                         (real_mul:real->real->real)
                         ((sum:(num->bool)->(num->real)->real)
                          ((m:num)..(k:num))
                         (a:num->real))
                         ((real_sub:real->real->real)
                          ((v:num->real) (k:num))
                         ((v:num->real) ((k:num) + 1)))))
                    ((real_mul:real->real->real)
                     (if (m:num) <= (SUC:num->num) (n:num)
                      then (real_add:real->real->real)
                           ((sum:(num->bool)->(num->real)->real)
                            ((m:num)..(n:num))
                           (a:num->real))
                           ((a:num->real) ((SUC:num->num) (n:num)))
                      else (sum:(num->bool)->(num->real)->real)
                           ((m:num)..(n:num))
                           (a:num->real))
                    ((real_sub:real->real->real)
                     ((v:num->real) ((SUC:num->num) (n:num)))
                    ((v:num->real) ((SUC:num->num) ((n:num) + 1)))))
               else (sum:(num->bool)->(num->real)->real)
                    ((m:num)..(n:num))
                    (\(k:num).
                         (real_mul:real->real->real)
                         ((sum:(num->bool)->(num->real)->real)
                          ((m:num)..(k:num))
                         (a:num->real))
                         ((real_sub:real->real->real)
                          ((v:num->real) (k:num))
                         ((v:num->real) ((k:num) + 1)))))
              ((real_mul:real->real->real)
               (if (m:num) <= (SUC:num->num) ((n:num) + 1)
                then (real_add:real->real->real)
                     ((sum:(num->bool)->(num->real)->real)
                      ((m:num)..(n:num) + 1)
                     (a:num->real))
                     ((a:num->real) ((SUC:num->num) ((n:num) + 1)))
                else (sum:(num->bool)->(num->real)->real)
                     ((m:num)..(n:num) + 1)
                     (a:num->real))
              ((v:num->real) ((SUC:num->num) ((n:num) + 1)))) [35]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (ANTS_TAC),14,20,21,34;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),14,20,35;
        ((m:num) <= (n:num) + 1
         ==> (sum:(num->bool)->(num->real)->real)
             ((m:num)..(n:num) + 1)
             (\(i:num).
                  (real_mul:real->real->real) ((a:num->real) (i:num))
                  ((v:num->real) (i:num))) =
             (real_add:real->real->real)
             ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
             (\(k:num).
                  (real_mul:real->real->real)
                  ((sum:(num->bool)->(num->real)->real)
                   ((m:num)..(k:num))
                  (a:num->real))
                  ((real_sub:real->real->real) ((v:num->real) (k:num))
                  ((v:num->real) ((k:num) + 1)))))
             ((real_mul:real->real->real)
              ((sum:(num->bool)->(num->real)->real)
               ((m:num)..(n:num) + 1)
              (a:num->real))
             ((v:num->real) ((n:num) + 1))))
        ==> (if (m:num) <= (SUC:num->num) ((n:num) + 1)
             then (real_add:real->real->real)
                  ((sum:(num->bool)->(num->real)->real)
                   ((m:num)..(n:num) + 1)
                  (\(i:num).
                       (real_mul:real->real->real)
                       ((a:num->real) (i:num))
                       ((v:num->real) (i:num))))
                  ((real_mul:real->real->real)
                   ((a:num->real) ((SUC:num->num) ((n:num) + 1)))
                  ((v:num->real) ((SUC:num->num) ((n:num) + 1))))
             else (sum:(num->bool)->(num->real)->real)
                  ((m:num)..(n:num) + 1)
                  (\(i:num).
                       (real_mul:real->real->real)
                       ((a:num->real) (i:num))
                       ((v:num->real) (i:num)))) =
            (real_add:real->real->real)
            (if (m:num) <= (SUC:num->num) (n:num)
             then (real_add:real->real->real)
                  ((sum:(num->bool)->(num->real)->real)
                   ((m:num)..(n:num))
                  (\(k:num).
                       (real_mul:real->real->real)
                       ((sum:(num->bool)->(num->real)->real)
                        ((m:num)..(k:num))
                       (a:num->real))
                       ((real_sub:real->real->real)
                        ((v:num->real) (k:num))
                       ((v:num->real) ((k:num) + 1)))))
                  ((real_mul:real->real->real)
                   (if (m:num) <= (SUC:num->num) (n:num)
                    then (real_add:real->real->real)
                         ((sum:(num->bool)->(num->real)->real)
                          ((m:num)..(n:num))
                         (a:num->real))
                         ((a:num->real) ((SUC:num->num) (n:num)))
                    else (sum:(num->bool)->(num->real)->real)
                         ((m:num)..(n:num))
                         (a:num->real))
                  ((real_sub:real->real->real)
                   ((v:num->real) ((SUC:num->num) (n:num)))
                  ((v:num->real) ((SUC:num->num) ((n:num) + 1)))))
             else (sum:(num->bool)->(num->real)->real)
                  ((m:num)..(n:num))
                  (\(k:num).
                       (real_mul:real->real->real)
                       ((sum:(num->bool)->(num->real)->real)
                        ((m:num)..(k:num))
                       (a:num->real))
                       ((real_sub:real->real->real)
                        ((v:num->real) (k:num))
                       ((v:num->real) ((k:num) + 1)))))
            ((real_mul:real->real->real)
             (if (m:num) <= (SUC:num->num) ((n:num) + 1)
              then (real_add:real->real->real)
                   ((sum:(num->bool)->(num->real)->real)
                    ((m:num)..(n:num) + 1)
                   (a:num->real))
                   ((a:num->real) ((SUC:num->num) ((n:num) + 1)))
              else (sum:(num->bool)->(num->real)->real)
                   ((m:num)..(n:num) + 1)
                   (a:num->real))
            ((v:num->real) ((SUC:num->num) ((n:num) + 1)))) [36]
          by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "m = SUC(n + 1)")),14,15,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (check ((o) is_imp concl)))),12,14,36;
      (m:num) <= (SUC:num->num) (n:num) + 1
      ==> (sum:(num->bool)->(num->real)->real)
          ((m:num)..(SUC:num->num) (n:num) + 1)
          (\(i:num).
               (real_mul:real->real->real) ((a:num->real) (i:num))
               ((v:num->real) (i:num))) =
          (real_add:real->real->real)
          ((sum:(num->bool)->(num->real)->real)
           ((m:num)..(SUC:num->num) (n:num))
          (\(k:num).
               (real_mul:real->real->real)
               ((sum:(num->bool)->(num->real)->real) ((m:num)..(k:num))
               (a:num->real))
               ((real_sub:real->real->real) ((v:num->real) (k:num))
               ((v:num->real) ((k:num) + 1)))))
          ((real_mul:real->real->real)
           ((sum:(num->bool)->(num->real)->real)
            ((m:num)..(SUC:num->num) (n:num) + 1)
           (a:num->real))
          ((v:num->real) ((SUC:num->num) (n:num) + 1))) [37]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ADD_CLAUSES; SUM_CLAUSES_NUMSEG]),12,13;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),12,37;
  qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),10,11;
qed by MIZ3_HOL_BRANCHES [] 1 (REPLICATE_TAC 3 GEN_TAC),2;
|miz}));;

let SUM_BOUNDS_LEMMA = Miz3_inline.prove
 (`!a v l u m n.
        m <= n /\
        (!i. m <= i /\ i <= n ==> &0 <= v(i) /\ v(i+1) <= v(i)) /\
        (!k. m <= k /\ k <= n ==> l <= sum(m..k) a /\ sum(m..k) a <= u)
        ==> l * v(m) <= sum(m..n) (\i. a(i) * v(i)) /\
            sum(m..n) (\i. a(i) * v(i)) <= u * v(m)`,
  ("@binding:100/leibniz.ml:157:4:SUM_BOUNDS_LEMMA:0", {miz|forall a v l u m n.
    m <= n /\
    (forall i. m <= i /\ i <= n ==> &0 <= v i /\ v (i + 1) <= v i) /\
    (forall k.
         m <= k /\ k <= n ==> l <= sum (m..k) a /\ sum (m..k) a <= u)
    ==> l * v m <= sum (m..n) (\i. a i * v i) /\
        sum (m..n) (\i. a i * v i) <= u * v m
proof
  let a v be num->real;
  let l u be real;
  let m be num;
  m <= 0 /\
  (forall i. m <= i /\ i <= 0 ==> &0 <= v i /\ v (i + 1) <= v i) /\
  (forall k. m <= k /\ k <= 0 ==> l <= sum (m..k) a /\ sum (m..k) a <= u)
  ==> l * v m <= sum (m..0) (\i. a i * v i) /\
      sum (m..0) (\i. a i * v i) <= u * v m [base]
  proof
    m = 0 /\
    (forall i. m <= i /\ i = 0 ==> &0 <= v i /\ v (i + 1) <= v i) /\
    (forall k. m <= k /\ k = 0 ==> l <= sum (m..k) a /\ sum (m..k) a <= u)
    ==> l * v m <= (if m = 0 then a 0 * v 0 else &0) /\
        (if m = 0 then a 0 * v 0 else &0) <= u * v m [sufficient]
    proof
      m = 0 /\
      (forall i. m = 0 /\ i = 0 ==> &0 <= v 0 /\ v (0 + 1) <= v 0) /\
      (forall k. m = 0 /\ k = 0 ==> l <= sum (0..0) a /\ sum (0..0) a <= u)
      ==> l * v 0 <= a 0 * v 0 /\ a 0 * v 0 <= u * v 0 [sufficient2]
      proof
        m = 0 /\
        (m = 0 ==> &0 <= v 0 /\ v (0 + 1) <= v 0) /\
        (m = 0 ==> l <= sum (0..0) a /\ sum (0..0) a <= u)
        ==> l * v 0 <= a 0 * v 0 /\ a 0 * v 0 <= u * v 0 [sufficient3]
        proof
          cases;
          suppose m = 0 [case_hyp];
          qed by (ASM_REWRITE_TAC [SUM_SING_NUMSEG] THEN SIMP_TAC [REAL_LE_RMUL]), case_hyp;
          suppose ~(m = 0) [case_hyp2];
          qed by ASM_REWRITE_TAC [SUM_SING_NUMSEG], case_hyp2;
        end;
      qed by REWRITE_TAC [LEFT_FORALL_IMP_THM; RIGHT_EXISTS_AND_THM; EXISTS_REFL], sufficient3;
    qed by SIMP_TAC [ARITH_RULE `m <= i /\ i = 0 <=> m = 0 /\ i = 0`], sufficient2;
  qed by REWRITE_TAC [LE; SUM_CLAUSES_NUMSEG], sufficient;
  now [step]
    let n be num;
    assume m <= n /\
    (forall i. m <= i /\ i <= n ==> &0 <= v i /\ v (i + 1) <= v i) /\
    (forall k. m <= k /\ k <= n ==> l <= sum (m..k) a /\ sum (m..k) a <= u)
    ==> l * v m <= sum (m..n) (\i. a i * v i) /\
        sum (m..n) (\i. a i * v i) <= u * v m [hyp];
    thus m <= SUC n /\
    (forall i. m <= i /\ i <= SUC n ==> &0 <= v i /\ v (i + 1) <= v i) /\
    (forall k.
         m <= k /\ k <= SUC n ==> l <= sum (m..k) a /\ sum (m..k) a <= u)
    ==> l * v m <= sum (m..SUC n) (\i. a i * v i) /\
        sum (m..SUC n) (\i. a i * v i) <= u * v m
    proof
      m <= SUC n /\
      (forall i. m <= i /\ i <= SUC n ==> &0 <= v i /\ v (i + 1) <= v i) /\
      (forall k.
           m <= k /\ k <= SUC n ==> l <= sum (m..k) a /\ sum (m..k) a <= u)
      ==> l * v m <= sum (m..SUC n) (\i. a i * v i) /\
          sum (m..SUC n) (\i. a i * v i) <= u * v m [sufficient4]
      proof
        m <= n + 1 /\
        (forall i. m <= i /\ i <= n + 1 ==> &0 <= v i /\ v (i + 1) <= v i) /\
        (forall k.
             m <= k /\ k <= n + 1 ==> l <= sum (m..k) a /\ sum (m..k) a <= u)
        ==> l * v m <= sum (m..n + 1) (\i. a i * v i) /\
            sum (m..n + 1) (\i. a i * v i) <= u * v m [sufficient5]
        proof
          m <= n + 1 /\
          (forall i. m <= i /\ i <= n + 1 ==> &0 <= v i /\ v (i + 1) <= v i) /\
          (forall k.
               m <= k /\ k <= n + 1 ==> l <= sum (m..k) a /\ sum (m..k) a <= u)
          ==> l * v m <=
              sum (m..n) (\k. sum (m..k) a * (v k - v (k + 1))) +
              sum (m..n + 1) a * v (n + 1) /\
              sum (m..n) (\k. sum (m..k) a * (v k - v (k + 1))) +
              sum (m..n + 1) a * v (n + 1) <=
              u * v m [sufficient6]
          proof
            assume m <= n + 1 /\
            (forall i. m <= i /\ i <= n + 1 ==> &0 <= v i /\ v (i + 1) <= v i) /\
            (forall k.
                 m <= k /\ k <= n + 1 ==> l <= sum (m..k) a /\ sum (m..k) a <= u) [hyp2];
            thus l * v m <=
            sum (m..n) (\k. sum (m..k) a * (v k - v (k + 1))) +
            sum (m..n + 1) a * v (n + 1)
            proof
              exists y.
                  l * v m <= y /\
                  y <=
                  sum (m..n) (\k. sum (m..k) a * (v k - v (k + 1))) +
                  sum (m..n + 1) a * v (n + 1) [sufficient14]
              proof
                take sum (m..n) (\k. l * (v k - v (k + 1))) + l * v (n + 1);
                thus l * v m <= sum (m..n) (\k. l * (v k - v (k + 1))) + l * v (n + 1) by (ASM_SIMP_TAC [SUM_LMUL; SUM_DIFFERENCES] THEN REAL_ARITH_TAC), hyp2;
                thus sum (m..n) (\k. l * (v k - v (k + 1))) + l * v (n + 1) <=
                sum (m..n) (\k. sum (m..k) a * (v k - v (k + 1))) +
                sum (m..n + 1) a * v (n + 1)
                proof
                  sum (m..n) (\k. l * (v k - v (k + 1))) <=
                  sum (m..n) (\k. sum (m..k) a * (v k - v (k + 1))) /\
                  l * v (n + 1) <= sum (m..n + 1) a * v (n + 1) [sufficient15]
                  proof
                    sum (m..n) (\k. l * (v k - v (k + 1))) <=
                    sum (m..n) (\k. sum (m..k) a * (v k - v (k + 1))) [sufficient16]
                    proof
                      forall i.
                          m <= i /\ i <= n
                          ==> (\k. l * (v k - v (k + 1))) i <=
                              (\k. sum (m..k) a * (v k - v (k + 1))) i [sufficient17]
                      proof
                        now [sufficient18]
                          let k be num;
                          thus m <= k /\ k <= n
                          ==> (\k. l * (v k - v (k + 1))) k <=
                              (\k. sum (m..k) a * (v k - v (k + 1))) k
                          proof
                            assume m <= k /\ k <= n [hyp4];
                            l <= sum (m..k) a /\ &0 <= v k - v (k + 1) [sufficient20] by ASM_SIMP_TAC [REAL_SUB_LE; ARITH_RULE `k <= n ==> k <= n + 1`], hyp2, hyp4;
                            l * (v k - v (k + 1)) <= sum (m..k) a * (v k - v (k + 1)) [sufficient19] by MATCH_MP_TAC REAL_LE_RMUL, sufficient20;
                          qed by REWRITE_TAC [], sufficient19;
                        end;
                      qed by X_GEN_TAC `k:num`, hyp2, sufficient18;
                    qed by MATCH_MP_TAC SUM_LE_NUMSEG, sufficient17;
                  qed by ASM_SIMP_TAC [REAL_LE_RMUL; LE_REFL], hyp2, sufficient16;
                qed by MATCH_MP_TAC REAL_LE_ADD2, sufficient15;
              end;
            qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient14;
            thus sum (m..n) (\k. sum (m..k) a * (v k - v (k + 1))) +
            sum (m..n + 1) a * v (n + 1) <=
            u * v m
            proof
              exists y.
                  sum (m..n) (\k. sum (m..k) a * (v k - v (k + 1))) +
                  sum (m..n + 1) a * v (n + 1) <=
                  y /\
                  y <= u * v m [sufficient7]
              proof
                take sum (m..n) (\k. u * (v k - v (k + 1))) + u * v (n + 1);
                thus sum (m..n) (\k. sum (m..k) a * (v k - v (k + 1))) +
                sum (m..n + 1) a * v (n + 1) <=
                sum (m..n) (\k. u * (v k - v (k + 1))) + u * v (n + 1)
                proof
                  sum (m..n) (\k. sum (m..k) a * (v k - v (k + 1))) <=
                  sum (m..n) (\k. u * (v k - v (k + 1))) /\
                  sum (m..n + 1) a * v (n + 1) <= u * v (n + 1) [sufficient8]
                  proof
                    sum (m..n) (\k. sum (m..k) a * (v k - v (k + 1))) <=
                    sum (m..n) (\k. u * (v k - v (k + 1))) [sufficient9]
                    proof
                      forall i.
                          m <= i /\ i <= n
                          ==> (\k. sum (m..k) a * (v k - v (k + 1))) i <=
                              (\k. u * (v k - v (k + 1))) i [sufficient10]
                      proof
                        now [sufficient11]
                          let k be num;
                          thus m <= k /\ k <= n
                          ==> (\k. sum (m..k) a * (v k - v (k + 1))) k <=
                              (\k. u * (v k - v (k + 1))) k
                          proof
                            assume m <= k /\ k <= n [hyp3];
                            sum (m..k) a <= u /\ &0 <= v k - v (k + 1) [sufficient13] by ASM_SIMP_TAC [REAL_SUB_LE; ARITH_RULE `k <= n ==> k <= n + 1`], hyp2, hyp3;
                            sum (m..k) a * (v k - v (k + 1)) <= u * (v k - v (k + 1)) [sufficient12] by MATCH_MP_TAC REAL_LE_RMUL, sufficient13;
                          qed by REWRITE_TAC [], sufficient12;
                        end;
                      qed by X_GEN_TAC `k:num`, hyp2, sufficient11;
                    qed by MATCH_MP_TAC SUM_LE_NUMSEG, sufficient10;
                  qed by ASM_SIMP_TAC [REAL_LE_RMUL; LE_REFL], hyp2, sufficient9;
                qed by MATCH_MP_TAC REAL_LE_ADD2, sufficient8;
                thus sum (m..n) (\k. u * (v k - v (k + 1))) + u * v (n + 1) <= u * v m by (ASM_SIMP_TAC [SUM_LMUL; SUM_DIFFERENCES] THEN REAL_ARITH_TAC), hyp2;
              end;
            qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient7;
          end;
        qed by SIMP_TAC [SUM_REARRANGE_LEMMA], sufficient6;
      qed by REWRITE_TAC [ADD1], sufficient5;
    qed by POP_ASSUM (K ALL_TAC), hyp, sufficient4;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let SUM_BOUND_LEMMA = Miz3_inline.prove
 (`!a v b m n.
        m <= n /\
        (!i. m <= i /\ i <= n ==> &0 <= v(i) /\ v(i+1) <= v(i)) /\
        (!k. m <= k /\ k <= n ==> abs(sum(m..k) a) <= b)
        ==> abs(sum(m..n) (\i. a(i) * v(i))) <= b * abs(v m)`,
  ("@binding:100/leibniz.ml:187:4:SUM_BOUND_LEMMA:0", {miz|forall a v b m n.
    m <= n /\
    (forall i. m <= i /\ i <= n ==> &0 <= v i /\ v (i + 1) <= v i) /\
    (forall k. m <= k /\ k <= n ==> abs (sum (m..k) a) <= b)
    ==> abs (sum (m..n) (\i. a i * v i)) <= b * abs (v m)
proof
  let a v be num->real;
  let b be real;
  let m n be num;
  assume m <= n /\
  (forall i. m <= i /\ i <= n ==> &0 <= v i /\ v (i + 1) <= v i) /\
  (forall k. m <= k /\ k <= n ==> abs (sum (m..k) a) <= b) [hyp];
  m <= n /\
  (forall i. m <= i /\ i <= n ==> &0 <= v i /\ v (i + 1) <= v i) /\
  (forall k.
       m <= k /\ k <= n ==> --b <= sum (m..k) a /\ sum (m..k) a <= b) [sufficient3] by ASM_REWRITE_TAC [REAL_BOUNDS_LE], hyp;
  --b * v m <= sum (m..n) (\i. a i * v i) /\
  sum (m..n) (\i. a i * v i) <= b * v m [sufficient2] by MATCH_MP_TAC SUM_BOUNDS_LEMMA, sufficient3;
  --b * abs (v m) <= sum (m..n) (\i. a i * v i) /\
  sum (m..n) (\i. a i * v i) <= b * abs (v m) [sufficient] by ASM_SIMP_TAC [LE_REFL; real_abs], hyp, sufficient2;
qed by MATCH_MP_TAC
  (REAL_ARITH `--b * k <= a /\ a <= b * k ==> abs(a) <= b * k`), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence the final theorem.                                                  *)
(* ------------------------------------------------------------------------- *)

let LEIBNIZ_PI = Miz3_inline.prove
 (`(\n. (-- &1) pow n / &(2 * n + 1)) sums (pi / &4)`,
  ("@binding:100/leibniz.ml:203:4:LEIBNIZ_PI:0", {miz|(\(n:num).
     (real_div:real->real->real)
     ((real_pow:real->num->real)
      ((real_neg:real->real) ((real_of_num:num->real)1))
     (n:num))
     ((real_of_num:num->real)(2 * (n:num) + 1))) sums
(real_div:real->real->real) (pi:real) ((real_of_num:num->real)4) [1]
proof
  (\(n:num).
       (real_div:real->real->real)
       ((real_pow:real->num->real)
        ((real_neg:real->real) ((real_of_num:num->real)1))
       (n:num))
       ((real_of_num:num->real)(2 * (n:num) + 1))) sums
  (suminf:(num->real)->real)
  (\(n:num).
       (real_div:real->real->real)
       ((real_pow:real->num->real)
        ((real_neg:real->real) ((real_of_num:num->real)1))
       (n:num))
       ((real_of_num:num->real)(2 * (n:num) + 1)))
  ==> (\(n:num).
           (real_div:real->real->real)
           ((real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
           (n:num))
           ((real_of_num:num->real)(2 * (n:num) + 1))) sums
      (atn:real->real) ((real_of_num:num->real)1) [2]
  proof
    assume (\(n:num).
                (real_div:real->real->real)
                ((real_pow:real->num->real)
                 ((real_neg:real->real) ((real_of_num:num->real)1))
                (n:num))
                ((real_of_num:num->real)(2 * (n:num) + 1))) sums
           (suminf:(num->real)->real)
           (\(n:num).
                (real_div:real->real->real)
                ((real_pow:real->num->real)
                 ((real_neg:real->real) ((real_of_num:num->real)1))
                (n:num))
                ((real_of_num:num->real)(2 * (n:num) + 1))) [3];
    !(s:real).
        (suminf:(num->real)->real)
        (\(n:num).
             (real_div:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             (n:num))
             ((real_of_num:num->real)(2 * (n:num) + 1))) =
        (s:real)
        ==> (\(n:num).
                 (real_div:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 (n:num))
                 ((real_of_num:num->real)(2 * (n:num) + 1))) sums
            (s:real)
        ==> (\(n:num).
                 (real_div:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 (n:num))
                 ((real_of_num:num->real)(2 * (n:num) + 1))) sums
            (atn:real->real) ((real_of_num:num->real)1) [4]
    proof
      let s be real;
      assume (suminf:(num->real)->real)
             (\(n:num).
                  (real_div:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_neg:real->real) ((real_of_num:num->real)1))
                  (n:num))
                  ((real_of_num:num->real)(2 * (n:num) + 1))) =
             (s:real) [5];
      assume (\(n:num).
                  (real_div:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_neg:real->real) ((real_of_num:num->real)1))
                  (n:num))
                  ((real_of_num:num->real)(2 * (n:num) + 1))) sums
             (s:real) [6];
      !(e:real).
          (real_abs:real->real)
          ((real_sub:real->real->real) (s:real)
          ((atn:real->real) ((real_of_num:num->real)1))) =
          (e:real)
          ==> ~(real_lt:real->real->bool) ((real_of_num:num->real)0)
               (e:real) [7]
      proof
        let e be real;
        assume (real_abs:real->real)
               ((real_sub:real->real->real) (s:real)
               ((atn:real->real) ((real_of_num:num->real)1))) =
               (e:real) [8];
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
        ==> (F:bool) [9]
        proof
          assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (e:real) [10];
          !(N:num).
              (!(m:num) (n:num).
                   (m:num) >= (N:num)
                   ==> (real_lt:real->real->bool)
                       ((real_abs:real->real)
                       ((psum:num#num->(num->real)->real)
                        ((m:num),(n:num))
                       (\(n:num).
                            (real_div:real->real->real)
                            ((real_pow:real->num->real)
                             ((real_neg:real->real)
                             ((real_of_num:num->real)1))
                            (n:num))
                            ((real_of_num:num->real)(2 * (n:num) + 1)))))
                       ((real_div:real->real->real) (e:real)
                       ((real_of_num:num->real)7)))
              ==> (F:bool) [11]
          proof
            let N be num;
            assume !(m:num) (n:num).
                       (m:num) >= (N:num)
                       ==> (real_lt:real->real->bool)
                           ((real_abs:real->real)
                           ((psum:num#num->(num->real)->real)
                            ((m:num),(n:num))
                           (\(n:num).
                                (real_div:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_neg:real->real)
                                 ((real_of_num:num->real)1))
                                (n:num))
                                ((real_of_num:num->real)(2 * (n:num) +
                                                        1)))))
                           ((real_div:real->real->real) (e:real)
                           ((real_of_num:num->real)7)) [12];
            !(k:num).
                0 <= (k:num) /\ (k:num) < 0 + (N:num)
                ==> ((\(x:real).
                          (real_mul:real->real->real)
                          ((real_div:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_neg:real->real)
                            ((real_of_num:num->real)1))
                           (k:num))
                          ((real_of_num:num->real)(2 * (k:num) + 1)))
                          ((real_pow:real->num->real) (x:real)
                          (2 * (k:num) + 1))) diffl
                     (real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_neg:real->real)
                      ((real_of_num:num->real)1))
                     (k:num))
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)1)
                     (2 * (k:num))))
                    ((real_of_num:num->real)1) [13]
            proof
              let k be num;
              (k:num) < 0 + (N:num)
              ==> 0 <= (k:num)
              ==> ((\(x:real).
                        (real_mul:real->real->real)
                        ((real_div:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_neg:real->real)
                          ((real_of_num:num->real)1))
                         (k:num))
                        ((real_of_num:num->real)(2 * (k:num) + 1)))
                        ((real_pow:real->num->real) (x:real)
                        (2 * (k:num) + 1))) diffl
                   (real_mul:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_neg:real->real) ((real_of_num:num->real)1))
                   (k:num))
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)1)
                   (2 * (k:num))))
                  ((real_of_num:num->real)1) [14]
              proof
                assume (k:num) < 0 + (N:num) [15];
                assume 0 <= (k:num) [16];
                (real_mul:real->real->real)
                ((real_inv:real->real)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)2)
                 ((real_of_num:num->real)(k:num)))
                ((real_of_num:num->real)1)))
                ((real_mul:real->real->real)
                 ((real_add:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)2)
                  ((real_of_num:num->real)(k:num)))
                 ((real_of_num:num->real)1))
                ((real_of_num:num->real)1)) =
                (real_of_num:num->real)1 [17]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (CONV_TAC REAL_FIELD),6,5,8,10,12,16,15;
                (real_mul:real->real->real)
                ((real_inv:real->real)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)2)
                 ((real_of_num:num->real)(k:num)))
                ((real_of_num:num->real)1)))
                ((real_mul:real->real->real)
                 ((real_add:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)2)
                  ((real_of_num:num->real)(k:num)))
                 ((real_of_num:num->real)1))
                ((real_pow:real->num->real) ((real_of_num:num->real)1)
                (2 * (k:num)))) =
                (real_pow:real->num->real) ((real_of_num:num->real)1)
                (2 * (k:num)) [18]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POW_ONE]),6,5,8,10,12,16,15,17;
                (real_mul:real->real->real)
                ((real_inv:real->real)
                ((real_of_num:num->real)(2 * (k:num) + 1)))
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(2 * (k:num) + 1))
                ((real_pow:real->num->real) ((real_of_num:num->real)1)
                (2 * (k:num)))) =
                (real_pow:real->num->real) ((real_of_num:num->real)1)
                (2 * (k:num)) [19]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL]),6,5,8,10,12,16,15,18;
                ((\(x:real).
                      (real_mul:real->real->real)
                      ((real_inv:real->real)
                      ((real_of_num:num->real)(2 * (k:num) + 1)))
                      ((real_pow:real->num->real) (x:real)
                      (2 * (k:num) + 1))) diffl
                 (real_mul:real->real->real)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)(2 * (k:num) + 1)))
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(2 * (k:num) + 1))
                 ((real_pow:real->num->real) ((real_of_num:num->real)1)
                 (2 * (k:num))))) =
                ((\(x:real).
                      (real_mul:real->real->real)
                      ((real_inv:real->real)
                      ((real_of_num:num->real)(2 * (k:num) + 1)))
                      ((real_pow:real->num->real) (x:real)
                      (2 * (k:num) + 1))) diffl
                 (real_pow:real->num->real) ((real_of_num:num->real)1)
                 (2 * (k:num))) [20]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),6,5,8,10,12,16,15,19;
                ((\(x:real).
                      (real_mul:real->real->real)
                      ((real_inv:real->real)
                      ((real_of_num:num->real)(2 * (k:num) + 1)))
                      ((real_pow:real->num->real) (x:real)
                      (2 * (k:num) + 1))) diffl
                 (real_mul:real->real->real)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)(2 * (k:num) + 1)))
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(2 * (k:num) + 1))
                 ((real_pow:real->num->real) ((real_of_num:num->real)1)
                 (2 * (k:num)))))
                ((real_of_num:num->real)1) =
                ((\(x:real).
                      (real_mul:real->real->real)
                      ((real_inv:real->real)
                      ((real_of_num:num->real)(2 * (k:num) + 1)))
                      ((real_pow:real->num->real) (x:real)
                      (2 * (k:num) + 1))) diffl
                 (real_pow:real->num->real) ((real_of_num:num->real)1)
                 (2 * (k:num)))
                ((real_of_num:num->real)1) [21]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (AP_THM_TAC),6,5,8,10,12,16,15,20;
                ((\(x:real).
                      (real_mul:real->real->real)
                      ((real_inv:real->real)
                      ((real_of_num:num->real)(2 * (k:num) + 1)))
                      ((\(x:real).
                            (real_pow:real->num->real) (x:real)
                            (2 * (k:num) + 1))
                      (x:real))) diffl
                 (real_mul:real->real->real)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)(2 * (k:num) + 1)))
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(2 * (k:num) + 1))
                 ((real_pow:real->num->real) ((real_of_num:num->real)1)
                 ((2 * (k:num) + 1) - 1))))
                ((real_of_num:num->real)1) =
                ((\(x:real).
                      (real_mul:real->real->real)
                      ((real_inv:real->real)
                      ((real_of_num:num->real)(2 * (k:num) + 1)))
                      ((real_pow:real->num->real) (x:real)
                      (2 * (k:num) + 1))) diffl
                 (real_pow:real->num->real) ((real_of_num:num->real)1)
                 (2 * (k:num)))
                ((real_of_num:num->real)1) [22]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_SUB])),6,5,8,10,12,16,15,21;
                ((\(x:real).
                      (real_mul:real->real->real)
                      ((real_inv:real->real)
                      ((real_of_num:num->real)(2 * (k:num) + 1)))
                      ((\(x:real).
                            (real_pow:real->num->real) (x:real)
                            (2 * (k:num) + 1))
                      (x:real))) diffl
                 (real_mul:real->real->real)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)(2 * (k:num) + 1)))
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(2 * (k:num) + 1))
                 ((real_pow:real->num->real) ((real_of_num:num->real)1)
                 ((2 * (k:num) + 1) - 1))))
                ((real_of_num:num->real)1)
                ==> ((\(x:real).
                          (real_mul:real->real->real)
                          ((real_inv:real->real)
                          ((real_of_num:num->real)(2 * (k:num) + 1)))
                          ((real_pow:real->num->real) (x:real)
                          (2 * (k:num) + 1))) diffl
                     (real_pow:real->num->real)
                     ((real_of_num:num->real)1)
                     (2 * (k:num)))
                    ((real_of_num:num->real)1) [23]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "a = b ==> a ==> b")))),6,5,8,10,12,16,15,22;
                ((\(x:real).
                      (real_pow:real->num->real) (x:real)
                      (2 * (k:num) + 1)) diffl
                 (real_mul:real->real->real)
                 ((real_of_num:num->real)(2 * (k:num) + 1))
                 ((real_pow:real->num->real) ((real_of_num:num->real)1)
                 ((2 * (k:num) + 1) - 1)))
                ((real_of_num:num->real)1)
                ==> ((\(x:real).
                          (real_mul:real->real->real)
                          ((real_inv:real->real)
                          ((real_of_num:num->real)(2 * (k:num) + 1)))
                          ((real_pow:real->num->real) (x:real)
                          (2 * (k:num) + 1))) diffl
                     (real_pow:real->num->real)
                     ((real_of_num:num->real)1)
                     (2 * (k:num)))
                    ((real_of_num:num->real)1) [24] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (SPEC (parse_term "inv(&(2 * k + 1))")))
     (MATCH_MP DIFF_CMUL))),6,5,8,10,12,16,15,23;
                ((\(x:real).
                      (real_mul:real->real->real)
                      ((real_inv:real->real)
                      ((real_of_num:num->real)(2 * (k:num) + 1)))
                      ((real_pow:real->num->real) (x:real)
                      (2 * (k:num) + 1))) diffl
                 (real_pow:real->num->real) ((real_of_num:num->real)1)
                 (2 * (k:num)))
                ((real_of_num:num->real)1) [25]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "2 * k + 1"; parse_term "&1"] DIFF_POW)),6,5,8,10,12,16,15,24;
                ((\(x:real).
                      (real_mul:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_neg:real->real)
                       ((real_of_num:num->real)1))
                      (k:num))
                      ((real_mul:real->real->real)
                       ((real_inv:real->real)
                       ((real_of_num:num->real)(2 * (k:num) + 1)))
                      ((real_pow:real->num->real) (x:real)
                      (2 * (k:num) + 1)))) diffl
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 (k:num))
                 ((real_pow:real->num->real) ((real_of_num:num->real)1)
                 (2 * (k:num))))
                ((real_of_num:num->real)1) [26]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIFF_CMUL),6,5,8,10,12,16,15,25;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; GSYM REAL_MUL_ASSOC]),6,5,8,10,12,16,15,26;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,8,10,12,14;
            !(n':num).
                0 <= (n':num) /\ (n':num) < 0 + (N:num)
                ==> ((\(x:real).
                          (real_mul:real->real->real)
                          ((real_div:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_neg:real->real)
                            ((real_of_num:num->real)1))
                           (n':num))
                          ((real_of_num:num->real)(2 * (n':num) + 1)))
                          ((real_pow:real->num->real) (x:real)
                          (2 * (n':num) + 1))) diffl
                     (real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_neg:real->real)
                      ((real_of_num:num->real)1))
                     (n':num))
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)1)
                     (2 * (n':num))))
                    ((real_of_num:num->real)1) [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "k:num")),6,5,8,10,12,13;
            ((\(x:real).
                  (psum:num#num->(num->real)->real) (0,(N:num))
                  (\(n:num).
                       (real_mul:real->real->real)
                       ((real_div:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_neg:real->real)
                         ((real_of_num:num->real)1))
                        (n:num))
                       ((real_of_num:num->real)(2 * (n:num) + 1)))
                       ((real_pow:real->num->real) (x:real)
                       (2 * (n:num) + 1)))) diffl
             (psum:num#num->(num->real)->real) (0,(N:num))
             (\(n:num).
                  (real_mul:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_neg:real->real) ((real_of_num:num->real)1))
                  (n:num))
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)1)
                  (2 * (n:num)))))
            ((real_of_num:num->real)1) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIFF_SUM),6,5,8,10,12,27;
            ?(l:real).
                ((\(x:real).
                      (psum:num#num->(num->real)->real) (0,(N:num))
                      (\(n:num).
                           (real_mul:real->real->real)
                           ((real_div:real->real->real)
                            ((real_pow:real->num->real)
                             ((real_neg:real->real)
                             ((real_of_num:num->real)1))
                            (n:num))
                           ((real_of_num:num->real)(2 * (n:num) + 1)))
                           ((real_pow:real->num->real) (x:real)
                           (2 * (n:num) + 1)))) diffl
                 (l:real))
                ((real_of_num:num->real)1) [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "sum(0,N) (\\n. (-- &1) pow n * &1 pow (2 * n))")),6,5,8,10,12,28;
            (\(x:real).
                 (psum:num#num->(num->real)->real) (0,(N:num))
                 (\(n:num).
                      (real_mul:real->real->real)
                      ((real_div:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_neg:real->real)
                        ((real_of_num:num->real)1))
                       (n:num))
                      ((real_of_num:num->real)(2 * (n:num) + 1)))
                      ((real_pow:real->num->real) (x:real)
                      (2 * (n:num) + 1)))) contl
            (real_of_num:num->real)1 [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIFF_CONT),6,5,8,10,12,29;
            (atn:real->real) contl (real_of_num:num->real)1 [31]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (MESON_TAC [DIFF_CONT; DIFF_ATN]),6,5,8,10,12;
            !(d2:real) (d1:real).
                (!(x:real).
                     (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     (x:real))) /\
                     (real_lt:real->real->bool)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real)1)
                     (x:real)))
                     (d2:real)
                     ==> (real_lt:real->real->bool)
                         ((real_abs:real->real)
                         ((psum:num#num->(num->real)->real) (0,(N:num))
                         (\(n:num).
                              (real_mul:real->real->real)
                              ((real_div:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_neg:real->real)
                                ((real_of_num:num->real)1))
                               (n:num))
                              ((real_of_num:num->real)
                              (2 * (n:num) + 1)))
                              ((real_sub:real->real->real)
                               ((real_of_num:num->real)1)
                              ((real_pow:real->num->real) (x:real)
                              (2 * (n:num) + 1))))))
                         ((real_div:real->real->real) (e:real)
                         ((real_of_num:num->real)6)))
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    (d2:real)
                ==> (!(x:real).
                         (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (x:real))) /\
                         (real_lt:real->real->bool)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (x:real)))
                         (d1:real)
                         ==> (real_lt:real->real->bool)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real)
                              ((atn:real->real)
                              ((real_of_num:num->real)1))
                             ((atn:real->real) (x:real))))
                             ((real_div:real->real->real) (e:real)
                             ((real_of_num:num->real)6)))
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    (d1:real)
                ==> (F:bool) [32]
            proof
              let d2 d1 be real;
              assume !(x:real).
                         (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (x:real))) /\
                         (real_lt:real->real->bool)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (x:real)))
                         (d2:real)
                         ==> (real_lt:real->real->bool)
                             ((real_abs:real->real)
                             ((psum:num#num->(num->real)->real)
                              (0,(N:num))
                             (\(n:num).
                                  (real_mul:real->real->real)
                                  ((real_div:real->real->real)
                                   ((real_pow:real->num->real)
                                    ((real_neg:real->real)
                                    ((real_of_num:num->real)1))
                                   (n:num))
                                  ((real_of_num:num->real)(2 * (n:num) +
                                                          1)))
                                  ((real_sub:real->real->real)
                                   ((real_of_num:num->real)1)
                                  ((real_pow:real->num->real) (x:real)
                                  (2 * (n:num) + 1))))))
                             ((real_div:real->real->real) (e:real)
                             ((real_of_num:num->real)6)) [33];
              assume (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     (d2:real) [34];
              assume !(x:real).
                         (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (x:real))) /\
                         (real_lt:real->real->bool)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         (x:real)))
                         (d1:real)
                         ==> (real_lt:real->real->bool)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real)
                              ((atn:real->real)
                              ((real_of_num:num->real)1))
                             ((atn:real->real) (x:real))))
                             ((real_div:real->real->real) (e:real)
                             ((real_of_num:num->real)6)) [35];
              assume (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     (d1:real) [36];
              !(x:real).
                  (real_sub:real->real->real)
                  ((real_of_num:num->real)1)
                  ((real_min:real->real->real)
                   ((real_min:real->real->real)
                    ((real_div:real->real->real) (d1:real)
                    ((real_of_num:num->real)2))
                   ((real_div:real->real->real) (d2:real)
                   ((real_of_num:num->real)2)))
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)1)
                  ((real_of_num:num->real)2))) =
                  (x:real)
                  ==> (F:bool) [37]
              proof
                let x be real;
                assume (real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                       ((real_min:real->real->real)
                        ((real_min:real->real->real)
                         ((real_div:real->real->real) (d1:real)
                         ((real_of_num:num->real)2))
                        ((real_div:real->real->real) (d2:real)
                        ((real_of_num:num->real)2)))
                       ((real_div:real->real->real)
                        ((real_of_num:num->real)1)
                       ((real_of_num:num->real)2))) =
                       (x:real) [38];
                (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((atn:real->real) ((real_of_num:num->real)1))
                ((atn:real->real) (x:real))))
                ((real_div:real->real->real) (e:real)
                ((real_of_num:num->real)6))
                ==> (real_lt:real->real->bool)
                    ((real_abs:real->real)
                    ((psum:num#num->(num->real)->real) (0,(N:num))
                    (\(n:num).
                         (real_mul:real->real->real)
                         ((real_div:real->real->real)
                          ((real_pow:real->num->real)
                           ((real_neg:real->real)
                           ((real_of_num:num->real)1))
                          (n:num))
                         ((real_of_num:num->real)(2 * (n:num) + 1)))
                         ((real_sub:real->real->real)
                          ((real_of_num:num->real)1)
                         ((real_pow:real->num->real) (x:real)
                         (2 * (n:num) + 1))))))
                    ((real_div:real->real->real) (e:real)
                    ((real_of_num:num->real)6))
                ==> (F:bool) [39]
                proof
                  assume (real_lt:real->real->bool)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real)
                          ((atn:real->real) ((real_of_num:num->real)1))
                         ((atn:real->real) (x:real))))
                         ((real_div:real->real->real) (e:real)
                         ((real_of_num:num->real)6)) [40];
                  assume (real_lt:real->real->bool)
                         ((real_abs:real->real)
                         ((psum:num#num->(num->real)->real) (0,(N:num))
                         (\(n:num).
                              (real_mul:real->real->real)
                              ((real_div:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_neg:real->real)
                                ((real_of_num:num->real)1))
                               (n:num))
                              ((real_of_num:num->real)(2 * (n:num) + 1)))
                              ((real_sub:real->real->real)
                               ((real_of_num:num->real)1)
                              ((real_pow:real->num->real) (x:real)
                              (2 * (n:num) + 1))))))
                         ((real_div:real->real->real) (e:real)
                         ((real_of_num:num->real)6)) [41];
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (x:real) /\
                  (real_lt:real->real->bool) (x:real)
                  ((real_of_num:num->real)1) /\
                  (real_lt:real->real->bool)
                  ((real_abs:real->real) (x:real))
                  ((real_of_num:num->real)1) [42]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,8,10,12,36,34,38,41,40;
                  (real_lt:real->real->bool)
                  ((real_abs:real->real) (x:real))
                  ((real_of_num:num->real)1)
                  ==> (real_lt:real->real->bool) (x:real)
                      ((real_of_num:num->real)1)
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      (x:real)
                  ==> (F:bool) [43]
                  proof
                    assume (real_lt:real->real->bool)
                           ((real_abs:real->real) (x:real))
                           ((real_of_num:num->real)1) [44];
                    assume (real_lt:real->real->bool) (x:real)
                           ((real_of_num:num->real)1) [45];
                    assume (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           (x:real) [46];
                    !(N1:num).
                        (!(n:num).
                             (n:num) >= (N1:num)
                             ==> (real_lt:real->real->bool)
                                 ((real_abs:real->real)
                                 ((real_sub:real->real->real)
                                  ((psum:num#num->(num->real)->real)
                                   (0,(n:num))
                                  (\(n:num).
                                       (real_mul:real->real->real)
                                       ((real_div:real->real->real)
                                        ((real_pow:real->num->real)
                                         ((real_neg:real->real)
                                         ((real_of_num:num->real)1))
                                        (n:num))
                                       ((real_of_num:num->real)
                                       (2 * (n:num) +
                                        1)))
                                       ((real_pow:real->num->real)
                                        (x:real)
                                       (2 * (n:num) + 1))))
                                 ((atn:real->real) (x:real))))
                                 ((real_div:real->real->real) (e:real)
                                 ((real_of_num:num->real)6)))
                        ==> (F:bool) [47]
                    proof
                      let N1 be num;
                      assume !(n:num).
                                 (n:num) >= (N1:num)
                                 ==> (real_lt:real->real->bool)
                                     ((real_abs:real->real)
                                     ((real_sub:real->real->real)
                                      ((psum:num#num->(num->real)->real)
                                       (0,(n:num))
                                      (\(n:num).
                                           (real_mul:real->real->real)
                                           ((real_div:real->real->real)
                                            ((real_pow:real->num->real)
                                             ((real_neg:real->real)
                                             ((real_of_num:num->real)1))
                                            (n:num))
                                           ((real_of_num:num->real)
                                           (2 * (n:num) +
                                            1)))
                                           ((real_pow:real->num->real)
                                            (x:real)
                                           (2 * (n:num) + 1))))
                                     ((atn:real->real) (x:real))))
                                     ((real_div:real->real->real)
                                      (e:real)
                                     ((real_of_num:num->real)6)) [48];
                      !(N2:num).
                          (!(n:num).
                               (n:num) >= (N2:num)
                               ==> (real_lt:real->real->bool)
                                   ((real_abs:real->real)
                                   ((real_sub:real->real->real)
                                    ((psum:num#num->(num->real)->real)
                                     (0,(n:num))
                                    (\(n:num).
                                         (real_div:real->real->real)
                                         ((real_pow:real->num->real)
                                          ((real_neg:real->real)
                                          ((real_of_num:num->real)1))
                                         (n:num))
                                         ((real_of_num:num->real)
                                         (2 * (n:num) +
                                          1))))
                                   (s:real)))
                                   ((real_div:real->real->real)
                                    (e:real)
                                   ((real_of_num:num->real)6)))
                          ==> (F:bool) [49]
                      proof
                        let N2 be num;
                        assume !(n:num).
                                   (n:num) >= (N2:num)
                                   ==> (real_lt:real->real->bool)
                                       ((real_abs:real->real)
                                       ((real_sub:real->real->real)
                                        ((psum:num#num->(num->real)->real)
                                         (0,(n:num))
                                        (\(n:num).
                                             (real_div:real->real->real)
                                             ((real_pow:real->num->real)
                                              ((real_neg:real->real)
                                              ((real_of_num:num->real)1))
                                             (n:num))
                                             ((real_of_num:num->real)
                                             (2 * (n:num) +
                                              1))))
                                       (s:real)))
                                       ((real_div:real->real->real)
                                        (e:real)
                                       ((real_of_num:num->real)6)) [50];
                        (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real)
                         ((real_add:real->real->real)
                          ((psum:num#num->(num->real)->real)
                           (0,(N:num))
                          (\(n:num).
                               (real_div:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_neg:real->real)
                                ((real_of_num:num->real)1))
                               (n:num))
                               ((real_of_num:num->real)
                               (2 * (n:num) +
                                1))))
                         ((psum:num#num->(num->real)->real)
                          ((N:num),(N1:num) + (N2:num))
                         (\(n:num).
                              (real_div:real->real->real)
                              ((real_pow:real->num->real)
                               ((real_neg:real->real)
                               ((real_of_num:num->real)1))
                              (n:num))
                              ((real_of_num:num->real)
                              (2 * (n:num) + 1)))))
                        (s:real)))
                        ((real_div:real->real->real) (e:real)
                        ((real_of_num:num->real)6))
                        ==> (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real)
                             ((real_add:real->real->real)
                              ((psum:num#num->(num->real)->real)
                               (0,(N:num))
                              (\(n:num).
                                   (real_mul:real->real->real)
                                   ((real_div:real->real->real)
                                    ((real_pow:real->num->real)
                                     ((real_neg:real->real)
                                     ((real_of_num:num->real)1))
                                    (n:num))
                                   ((real_of_num:num->real)
                                   (2 * (n:num) +
                                    1)))
                                   ((real_pow:real->num->real) (x:real)
                                   (2 * (n:num) + 1))))
                             ((psum:num#num->(num->real)->real)
                              ((N:num),(N1:num) + (N2:num))
                             (\(n:num).
                                  (real_mul:real->real->real)
                                  ((real_div:real->real->real)
                                   ((real_pow:real->num->real)
                                    ((real_neg:real->real)
                                    ((real_of_num:num->real)1))
                                   (n:num))
                                  ((real_of_num:num->real)
                                  (2 * (n:num) +
                                   1)))
                                  ((real_pow:real->num->real) (x:real)
                                  (2 * (n:num) + 1)))))
                            ((atn:real->real) (x:real))))
                            ((real_div:real->real->real) (e:real)
                            ((real_of_num:num->real)6))
                        ==> (F:bool) [51]
                        proof
                          assume (real_lt:real->real->bool)
                                 ((real_abs:real->real)
                                 ((real_sub:real->real->real)
                                  ((real_add:real->real->real)
                                   ((psum:num#num->(num->real)->real)
                                    (0,(N:num))
                                   (\(n:num).
                                        (real_div:real->real->real)
                                        ((real_pow:real->num->real)
                                         ((real_neg:real->real)
                                         ((real_of_num:num->real)1))
                                        (n:num))
                                        ((real_of_num:num->real)(2 *
                                                                 (n:num) +
                                                                 1))))
                                  ((psum:num#num->(num->real)->real)
                                   ((N:num),(N1:num) + (N2:num))
                                  (\(n:num).
                                       (real_div:real->real->real)
                                       ((real_pow:real->num->real)
                                        ((real_neg:real->real)
                                        ((real_of_num:num->real)1))
                                       (n:num))
                                       ((real_of_num:num->real)(2 *
                                                                (n:num) +
                                                                1)))))
                                 (s:real)))
                                 ((real_div:real->real->real) (e:real)
                                 ((real_of_num:num->real)6)) [52];
                          assume (real_lt:real->real->bool)
                                 ((real_abs:real->real)
                                 ((real_sub:real->real->real)
                                  ((real_add:real->real->real)
                                   ((psum:num#num->(num->real)->real)
                                    (0,(N:num))
                                   (\(n:num).
                                        (real_mul:real->real->real)
                                        ((real_div:real->real->real)
                                         ((real_pow:real->num->real)
                                          ((real_neg:real->real)
                                          ((real_of_num:num->real)1))
                                         (n:num))
                                        ((real_of_num:num->real)(2 *
                                                                 (n:num) +
                                                                 1)))
                                        ((real_pow:real->num->real)
                                         (x:real)
                                        (2 * (n:num) + 1))))
                                  ((psum:num#num->(num->real)->real)
                                   ((N:num),(N1:num) + (N2:num))
                                  (\(n:num).
                                       (real_mul:real->real->real)
                                       ((real_div:real->real->real)
                                        ((real_pow:real->num->real)
                                         ((real_neg:real->real)
                                         ((real_of_num:num->real)1))
                                        (n:num))
                                       ((real_of_num:num->real)(2 *
                                                                (n:num) +
                                                                1)))
                                       ((real_pow:real->num->real)
                                        (x:real)
                                       (2 * (n:num) + 1)))))
                                 ((atn:real->real) (x:real))))
                                 ((real_div:real->real->real) (e:real)
                                 ((real_of_num:num->real)6)) [53];
                          (N1:num) + (N2:num) = 0
                          ==> (real_lt:real->real->bool)
                              ((real_abs:real->real)
                              ((psum:num#num->(num->real)->real)
                               ((N:num),(N1:num) + (N2:num))
                              (\(n:num).
                                   (real_mul:real->real->real)
                                   ((real_div:real->real->real)
                                    ((real_pow:real->num->real)
                                     ((real_neg:real->real)
                                     ((real_of_num:num->real)1))
                                    (n:num))
                                   ((real_of_num:num->real)
                                   (2 * (n:num) +
                                    1)))
                                   ((real_pow:real->num->real) (x:real)
                                   (2 * (n:num) + 1)))))
                              ((real_div:real->real->real) (e:real)
                              ((real_of_num:num->real)6)) [54]
                          proof
                            assume (N1:num) + (N2:num) = 0 [55];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [sum; REAL_LT_DIV; REAL_OF_NUM_LT; REAL_ABS_NUM; ARITH]),5,8,10,12,36,34,38,41,40,46,45,53,52,55;
                          ~((N1:num) + (N2:num) = 0)
                          ==> (real_lt:real->real->bool)
                              ((real_abs:real->real)
                              ((psum:num#num->(num->real)->real)
                               ((N:num),(N1:num) + (N2:num))
                              (\(n:num).
                                   (real_mul:real->real->real)
                                   ((real_div:real->real->real)
                                    ((real_pow:real->num->real)
                                     ((real_neg:real->real)
                                     ((real_of_num:num->real)1))
                                    (n:num))
                                   ((real_of_num:num->real)
                                   (2 * (n:num) +
                                    1)))
                                   ((real_pow:real->num->real) (x:real)
                                   (2 * (n:num) + 1)))))
                              ((real_div:real->real->real) (e:real)
                              ((real_of_num:num->real)6)) [56]
                          proof
                            assume ~((N1:num) + (N2:num) = 0) [57];
                            ~((N1:num) + (N2:num) = 0)
                            ==> (N:num) <=
                                ((N:num) + (N1:num) + (N2:num)) - 1 [58]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),5,8,10,12,36,34,38,41,40,46,45,53,52;
                            (N:num) <=
                            ((N:num) + (N1:num) + (N2:num)) - 1 [59]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(N1 + N2 = 0)")),5,8,10,12,36,34,38,41,40,46,45,53,52,57,58;
                            !(n':num).
                                (n':num) <=
                                ((N:num) + (N1:num) + (N2:num)) - 1
                                ==> (N:num) <= (n':num)
                                ==> (real_le:real->real->bool)
                                    ((real_of_num:num->real)0)
                                    ((real_pow:real->num->real)
                                     (x:real)
                                    (2 * (n':num) + 1)) [60]
                            proof
                              let n' be num;
                              assume (n':num) <=
                                     ((N:num) + (N1:num) + (N2:num)) -
                                     1 [61];
                              assume (N:num) <= (n':num) [62];
                            qed
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [REAL_LT_IMP_LE; REAL_POW_LT]),5,8,10,12,36,34,38,41,40,46,45,53,52,57,62,61;
                            !(n':num).
                                (n':num) <=
                                ((N:num) + (N1:num) + (N2:num)) - 1
                                ==> (N:num) <= (n':num)
                                ==> (real_le:real->real->bool)
                                    ((real_pow:real->num->real)
                                     (x:real)
                                    (2 * ((n':num) + 1) + 1))
                                    ((real_pow:real->num->real)
                                     (x:real)
                                    (2 * (n':num) + 1)) [63]
                            proof
                              let n' be num;
                              assume (n':num) <=
                                     ((N:num) + (N1:num) + (N2:num)) -
                                     1 [64];
                              assume (N:num) <= (n':num) [65];
                              (real_le:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((real_pow:real->num->real) (x:real)
                              (2 * (n':num) + 1)) /\
                              (real_le:real->real->bool)
                              ((real_pow:real->num->real) (x:real) 2)
                              ((real_of_num:num->real)1) [66]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [REAL_POW_LE; REAL_POW_1_LE; REAL_LT_IMP_LE]),5,8,10,12,36,34,38,41,40,46,45,53,52,57,65,64;
                              (real_le:real->real->bool)
                              ((real_mul:real->real->real)
                               ((real_pow:real->num->real) (x:real)
                               (2 * (n':num) + 1))
                              ((real_pow:real->num->real) (x:real) 2))
                              ((real_mul:real->real->real)
                               ((real_pow:real->num->real) (x:real)
                               (2 * (n':num) + 1))
                              ((real_of_num:num->real)1)) [67]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),5,8,10,12,36,34,38,41,40,46,45,53,52,57,65,64,66;
                              (real_le:real->real->bool)
                              ((real_mul:real->real->real)
                               ((real_pow:real->num->real) (x:real)
                               (2 * (n':num) + 1))
                              ((real_pow:real->num->real) (x:real) 2))
                              ((real_pow:real->num->real) (x:real)
                              (2 * (n':num) + 1)) [68]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID]),5,8,10,12,36,34,38,41,40,46,45,53,52,57,65,64,67;
                              (real_le:real->real->bool)
                              ((real_pow:real->num->real) (x:real)
                              ((2 * (n':num) + 1) + 2))
                              ((real_pow:real->num->real) (x:real)
                              (2 * (n':num) + 1)) [69]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [REAL_POW_ADD]),5,8,10,12,36,34,38,41,40,46,45,53,52,57,65,64,68;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "2 * (m + 1) + 1 = (2 * m + 1) + 2")]),5,8,10,12,36,34,38,41,40,46,45,53,52,57,65,64,69;
                            !(k:num).
                                (k:num) <=
                                ((N:num) + (N1:num) + (N2:num)) - 1
                                ==> (N:num) <= (k:num)
                                ==> (real_le:real->real->bool)
                                    ((real_abs:real->real)
                                    ((sum:(num->bool)->(num->real)->real)
                                     ((N:num)..(k:num))
                                    (\(n:num).
                                         (real_div:real->real->real)
                                         ((real_pow:real->num->real)
                                          ((real_neg:real->real)
                                          ((real_of_num:num->real)1))
                                         (n:num))
                                         ((real_of_num:num->real)
                                         (2 * (n:num) +
                                          1)))))
                                    ((real_div:real->real->real)
                                     (e:real)
                                    ((real_of_num:num->real)7)) [70]
                            proof
                              let k be num;
                              assume (k:num) <=
                                     ((N:num) + (N1:num) + (N2:num)) -
                                     1 [71];
                              assume (N:num) <= (k:num) [72];
                              ((N:num) >= (N:num)
                               ==> (real_lt:real->real->bool)
                                   ((real_abs:real->real)
                                   ((sum:(num->bool)->(num->real)->real)
                                    ((N:num)..(k:num))
                                   (\(n:num).
                                        (real_div:real->real->real)
                                        ((real_pow:real->num->real)
                                         ((real_neg:real->real)
                                         ((real_of_num:num->real)1))
                                        (n:num))
                                        ((real_of_num:num->real)
                                        (2 * (n:num) +
                                         1)))))
                                   ((real_div:real->real->real)
                                    (e:real)
                                   ((real_of_num:num->real)7)))
                              ==> (real_lt:real->real->bool)
                                  ((real_abs:real->real)
                                  ((sum:(num->bool)->(num->real)->real)
                                   ((N:num)..(k:num))
                                  (\(n:num).
                                       (real_div:real->real->real)
                                       ((real_pow:real->num->real)
                                        ((real_neg:real->real)
                                        ((real_of_num:num->real)1))
                                       (n:num))
                                       ((real_of_num:num->real)
                                       (2 * (n:num) +
                                        1)))))
                                  ((real_div:real->real->real) (e:real)
                                  ((real_of_num:num->real)7)) [73]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [GE; LE_REFL; REAL_LT_IMP_LE]),5,8,10,36,34,38,41,40,46,45,53,52,57,72,71;
                              ((N:num) >= (N:num)
                               ==> (real_lt:real->real->bool)
                                   ((real_abs:real->real)
                                   ((sum:(num->bool)->(num->real)->real)
                                    ((N:num)..
                                     ((N:num) + (k:num) - (N:num) + 1) -
                                     1)
                                   (\(n:num).
                                        (real_div:real->real->real)
                                        ((real_pow:real->num->real)
                                         ((real_neg:real->real)
                                         ((real_of_num:num->real)1))
                                        (n:num))
                                        ((real_of_num:num->real)
                                        (2 * (n:num) +
                                         1)))))
                                   ((real_div:real->real->real)
                                    (e:real)
                                   ((real_of_num:num->real)7)))
                              ==> (real_lt:real->real->bool)
                                  ((real_abs:real->real)
                                  ((sum:(num->bool)->(num->real)->real)
                                   ((N:num)..(k:num))
                                  (\(n:num).
                                       (real_div:real->real->real)
                                       ((real_pow:real->num->real)
                                        ((real_neg:real->real)
                                        ((real_of_num:num->real)1))
                                       (n:num))
                                       ((real_of_num:num->real)
                                       (2 * (n:num) +
                                        1)))))
                                  ((real_div:real->real->real) (e:real)
                                  ((real_of_num:num->real)7)) [74]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "N <= k ==> (N + (k - N) + 1) - 1 = k")]),5,8,10,36,34,38,41,40,46,45,53,52,57,72,71,73;
                              ((N:num) >= (N:num)
                               ==> (real_lt:real->real->bool)
                                   ((real_abs:real->real)
                                   ((psum:num#num->(num->real)->real)
                                    ((N:num),(k:num) - (N:num) + 1)
                                   (\(n:num).
                                        (real_div:real->real->real)
                                        ((real_pow:real->num->real)
                                         ((real_neg:real->real)
                                         ((real_of_num:num->real)1))
                                        (n:num))
                                        ((real_of_num:num->real)
                                        (2 * (n:num) +
                                         1)))))
                                   ((real_div:real->real->real)
                                    (e:real)
                                   ((real_of_num:num->real)7)))
                              ==> (real_lt:real->real->bool)
                                  ((real_abs:real->real)
                                  ((sum:(num->bool)->(num->real)->real)
                                   ((N:num)..(k:num))
                                  (\(n:num).
                                       (real_div:real->real->real)
                                       ((real_pow:real->num->real)
                                        ((real_neg:real->real)
                                        ((real_of_num:num->real)1))
                                       (n:num))
                                       ((real_of_num:num->real)
                                       (2 * (n:num) +
                                        1)))))
                                  ((real_div:real->real->real) (e:real)
                                  ((real_of_num:num->real)7)) [75]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [PSUM_SUM_NUMSEG; ADD_EQ_0; ARITH_EQ]),5,8,10,36,34,38,41,40,46,45,53,52,57,72,71,74;
                              (real_lt:real->real->bool)
                              ((real_abs:real->real)
                              ((sum:(num->bool)->(num->real)->real)
                               ((N:num)..(k:num))
                              (\(n:num).
                                   (real_div:real->real->real)
                                   ((real_pow:real->num->real)
                                    ((real_neg:real->real)
                                    ((real_of_num:num->real)1))
                                   (n:num))
                                   ((real_of_num:num->real)
                                   (2 * (n:num) +
                                    1)))))
                              ((real_div:real->real->real) (e:real)
                              ((real_of_num:num->real)7)) [76]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPECL [parse_term "N:num"; parse_term "(k - N:num) + 1"]))),5,8,10,12,36,34,38,41,40,46,45,53,52,57,72,71,75;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_IMP_LE),5,8,10,12,36,34,38,41,40,46,45,53,52,57,72,71,76;
                            (!(n':num).
                                 (N:num) <= (n':num) /\
                                 (n':num) <=
                                 ((N:num) + (N1:num) + (N2:num)) - 1
                                 ==> (real_le:real->real->bool)
                                     ((real_of_num:num->real)0)
                                     ((real_pow:real->num->real)
                                      (x:real)
                                     (2 * (n':num) + 1)) /\
                                     (real_le:real->real->bool)
                                     ((real_pow:real->num->real)
                                      (x:real)
                                     (2 * ((n':num) + 1) + 1))
                                     ((real_pow:real->num->real)
                                      (x:real)
                                     (2 * (n':num) + 1))) /\
                            (!(k:num).
                                 (N:num) <= (k:num) /\
                                 (k:num) <=
                                 ((N:num) + (N1:num) + (N2:num)) - 1
                                 ==> (real_le:real->real->bool)
                                     ((real_abs:real->real)
                                     ((sum:(num->bool)->(num->real)->real)
                                      ((N:num)..(k:num))
                                     (\(n:num).
                                          (real_div:real->real->real)
                                          ((real_pow:real->num->real)
                                           ((real_neg:real->real)
                                           ((real_of_num:num->real)1))
                                          (n:num))
                                          ((real_of_num:num->real)
                                          (2 * (n:num) +
                                           1)))))
                                     ((real_div:real->real->real)
                                      (e:real)
                                     ((real_of_num:num->real)7))) [77]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT STRIP_TAC),5,8,10,12,36,34,38,41,40,46,45,53,52,57,60,63,70;
                            (N:num) <=
                            ((N:num) + (N1:num) + (N2:num)) - 1 /\
                            (!(n':num).
                                 (N:num) <= (n':num) /\
                                 (n':num) <=
                                 ((N:num) + (N1:num) + (N2:num)) - 1
                                 ==> (real_le:real->real->bool)
                                     ((real_of_num:num->real)0)
                                     ((real_pow:real->num->real)
                                      (x:real)
                                     (2 * (n':num) + 1)) /\
                                     (real_le:real->real->bool)
                                     ((real_pow:real->num->real)
                                      (x:real)
                                     (2 * ((n':num) + 1) + 1))
                                     ((real_pow:real->num->real)
                                      (x:real)
                                     (2 * (n':num) + 1))) /\
                            (!(k:num).
                                 (N:num) <= (k:num) /\
                                 (k:num) <=
                                 ((N:num) + (N1:num) + (N2:num)) - 1
                                 ==> (real_le:real->real->bool)
                                     ((real_abs:real->real)
                                     ((sum:(num->bool)->(num->real)->real)
                                      ((N:num)..(k:num))
                                     (\(n:num).
                                          (real_div:real->real->real)
                                          ((real_pow:real->num->real)
                                           ((real_neg:real->real)
                                           ((real_of_num:num->real)1))
                                          (n:num))
                                          ((real_of_num:num->real)
                                          (2 * (n:num) +
                                           1)))))
                                     ((real_div:real->real->real)
                                      (e:real)
                                     ((real_of_num:num->real)7))) [78]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,8,10,12,36,34,38,41,40,46,45,53,52,57,59,77;
                            (real_le:real->real->bool)
                            ((real_abs:real->real)
                            ((sum:(num->bool)->(num->real)->real)
                             ((N:num)..
                              ((N:num) + (N1:num) + (N2:num)) - 1)
                            (\(n:num).
                                 (real_mul:real->real->real)
                                 ((real_div:real->real->real)
                                  ((real_pow:real->num->real)
                                   ((real_neg:real->real)
                                   ((real_of_num:num->real)1))
                                  (n:num))
                                 ((real_of_num:num->real)
                                 (2 * (n:num) +
                                  1)))
                                 ((real_pow:real->num->real) (x:real)
                                 (2 * (n:num) + 1)))))
                            ((real_mul:real->real->real)
                             ((real_div:real->real->real) (e:real)
                             ((real_of_num:num->real)7))
                            ((real_abs:real->real)
                            ((real_pow:real->num->real) (x:real)
                            (2 * (N:num) + 1)))) [79]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_BOUND_LEMMA),5,8,10,12,36,34,38,41,40,46,45,53,52,57,78;
                            (real_le:real->real->bool)
                            ((real_abs:real->real)
                            ((psum:num#num->(num->real)->real)
                             ((N:num),(N1:num) + (N2:num))
                            (\(n:num).
                                 (real_mul:real->real->real)
                                 ((real_div:real->real->real)
                                  ((real_pow:real->num->real)
                                   ((real_neg:real->real)
                                   ((real_of_num:num->real)1))
                                  (n:num))
                                 ((real_of_num:num->real)
                                 (2 * (n:num) +
                                  1)))
                                 ((real_pow:real->num->real) (x:real)
                                 (2 * (n:num) + 1)))))
                            ((real_mul:real->real->real)
                             ((real_div:real->real->real) (e:real)
                             ((real_of_num:num->real)7))
                            ((real_abs:real->real)
                            ((real_pow:real->num->real) (x:real)
                            (2 * (N:num) + 1)))) [80]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [PSUM_SUM_NUMSEG]),5,8,10,12,36,34,38,41,40,46,45,53,52,57,79;
                            (real_lt:real->real->bool) (x:real)
                            ((real_of_num:num->real)1)
                            ==> (real_lt:real->real->bool)
                                ((real_of_num:num->real)0)
                                (x:real)
                            ==> (real_le:real->real->bool)
                                ((real_of_num:num->real)0)
                                ((real_abs:real->real) (x:real)) /\
                                (real_le:real->real->bool)
                                ((real_abs:real->real) (x:real))
                                ((real_of_num:num->real)1) [81]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,8,10,12,36,34,38,41,40,53,52,57;
                            (real_le:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((real_abs:real->real) (x:real)) /\
                            (real_le:real->real->bool)
                            ((real_abs:real->real) (x:real))
                            ((real_of_num:num->real)1) [82]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC [parse_term "&0 < x"; parse_term "x < &1"]),5,8,10,12,36,34,38,41,40,46,45,53,52,57,81;
                            (real_le:real->real->bool)
                            ((real_pow:real->num->real)
                             ((real_abs:real->real) (x:real))
                            (2 * (N:num) + 1))
                            ((real_of_num:num->real)1) [83]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_1_LE),5,8,10,12,36,34,38,41,40,46,45,53,52,57,82;
                            (real_le:real->real->bool)
                            ((real_abs:real->real)
                            ((real_pow:real->num->real) (x:real)
                            (2 * (N:num) + 1)))
                            ((real_of_num:num->real)1) [84]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_POW; REAL_ABS_NUM]),5,8,10,12,36,34,38,41,40,46,45,53,52,57,83;
                            (real_le:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((real_div:real->real->real) (e:real)
                            ((real_of_num:num->real)7)) /\
                            (real_le:real->real->bool)
                            ((real_abs:real->real)
                            ((real_pow:real->num->real) (x:real)
                            (2 * (N:num) + 1)))
                            ((real_of_num:num->real)1) [85]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LT_IMP_LE; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH]),5,8,10,12,36,34,38,41,40,46,45,53,52,57,84;
                            (real_le:real->real->bool)
                            ((real_mul:real->real->real)
                             ((real_div:real->real->real) (e:real)
                             ((real_of_num:num->real)7))
                            ((real_abs:real->real)
                            ((real_pow:real->num->real) (x:real)
                            (2 * (N:num) + 1))))
                            ((real_mul:real->real->real)
                             ((real_div:real->real->real) (e:real)
                             ((real_of_num:num->real)7))
                            ((real_of_num:num->real)1)) [86]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),5,8,10,12,36,34,38,41,40,46,45,53,52,57,85;
                            (real_le:real->real->bool)
                            ((real_mul:real->real->real)
                             ((real_div:real->real->real) (e:real)
                             ((real_of_num:num->real)7))
                            ((real_abs:real->real)
                            ((real_pow:real->num->real) (x:real)
                            (2 * (N:num) + 1))))
                            ((real_div:real->real->real) (e:real)
                            ((real_of_num:num->real)7)) [87]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID]),5,8,10,12,36,34,38,41,40,46,45,53,52,57,86;
                            (real_le:real->real->bool)
                            ((real_abs:real->real)
                            ((psum:num#num->(num->real)->real)
                             ((N:num),(N1:num) + (N2:num))
                            (\(n:num).
                                 (real_mul:real->real->real)
                                 ((real_div:real->real->real)
                                  ((real_pow:real->num->real)
                                   ((real_neg:real->real)
                                   ((real_of_num:num->real)1))
                                  (n:num))
                                 ((real_of_num:num->real)
                                 (2 * (n:num) +
                                  1)))
                                 ((real_pow:real->num->real) (x:real)
                                 (2 * (n:num) + 1)))))
                            ((real_mul:real->real->real)
                             ((real_div:real->real->real) (e:real)
                             ((real_of_num:num->real)7))
                            ((real_abs:real->real)
                            ((real_pow:real->num->real) (x:real)
                            (2 * (N:num) + 1)))) /\
                            (real_le:real->real->bool)
                            ((real_mul:real->real->real)
                             ((real_div:real->real->real) (e:real)
                             ((real_of_num:num->real)7))
                            ((real_abs:real->real)
                            ((real_pow:real->num->real) (x:real)
                            (2 * (N:num) + 1))))
                            ((real_div:real->real->real) (e:real)
                            ((real_of_num:num->real)7)) [88]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,8,10,12,36,34,38,41,40,46,45,53,52,57,80,87;
                            ?(y:real).
                                (real_le:real->real->bool)
                                ((real_abs:real->real)
                                ((psum:num#num->(num->real)->real)
                                 ((N:num),(N1:num) + (N2:num))
                                (\(n:num).
                                     (real_mul:real->real->real)
                                     ((real_div:real->real->real)
                                      ((real_pow:real->num->real)
                                       ((real_neg:real->real)
                                       ((real_of_num:num->real)1))
                                      (n:num))
                                     ((real_of_num:num->real)
                                     (2 * (n:num) +
                                      1)))
                                     ((real_pow:real->num->real)
                                      (x:real)
                                     (2 * (n:num) + 1)))))
                                (y:real) /\
                                (real_le:real->real->bool) (y:real)
                                ((real_div:real->real->real) (e:real)
                                ((real_of_num:num->real)7)) [89]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "e / &7 * abs(x pow (2 * N + 1))")),5,8,10,12,36,34,38,41,40,46,45,53,52,57,88;
                            (real_le:real->real->bool)
                            ((real_abs:real->real)
                            ((psum:num#num->(num->real)->real)
                             ((N:num),(N1:num) + (N2:num))
                            (\(n:num).
                                 (real_mul:real->real->real)
                                 ((real_div:real->real->real)
                                  ((real_pow:real->num->real)
                                   ((real_neg:real->real)
                                   ((real_of_num:num->real)1))
                                  (n:num))
                                 ((real_of_num:num->real)
                                 (2 * (n:num) +
                                  1)))
                                 ((real_pow:real->num->real) (x:real)
                                 (2 * (n:num) + 1)))))
                            ((real_div:real->real->real) (e:real)
                            ((real_of_num:num->real)7)) [90]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),5,8,10,12,36,34,38,41,40,46,45,53,52,57,89;
                            (real_le:real->real->bool)
                            ((real_abs:real->real)
                            ((psum:num#num->(num->real)->real)
                             ((N:num),(N1:num) + (N2:num))
                            (\(n:num).
                                 (real_mul:real->real->real)
                                 ((real_div:real->real->real)
                                  ((real_pow:real->num->real)
                                   ((real_neg:real->real)
                                   ((real_of_num:num->real)1))
                                  (n:num))
                                 ((real_of_num:num->real)
                                 (2 * (n:num) +
                                  1)))
                                 ((real_pow:real->num->real) (x:real)
                                 (2 * (n:num) + 1)))))
                            ((real_div:real->real->real) (e:real)
                            ((real_of_num:num->real)7)) /\
                            (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            (e:real) [91]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,8,10,12,36,34,38,41,40,46,45,53,52,57,90;
                            (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((psum:num#num->(num->real)->real)
                             ((N:num),(N1:num) + (N2:num))
                            (\(n:num).
                                 (real_mul:real->real->real)
                                 ((real_div:real->real->real)
                                  ((real_pow:real->num->real)
                                   ((real_neg:real->real)
                                   ((real_of_num:num->real)1))
                                  (n:num))
                                 ((real_of_num:num->real)
                                 (2 * (n:num) +
                                  1)))
                                 ((real_pow:real->num->real) (x:real)
                                 (2 * (n:num) + 1)))))
                            ((real_div:real->real->real) (e:real)
                            ((real_of_num:num->real)6)) [92]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "x <= e / &7 /\\ &0 < e ==> x < e / &6"))),5,8,10,12,36,34,38,41,40,46,45,53,52,57,91;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,8,10,12,36,34,38,41,40,46,45,53,52,57,92;
                          (real_lt:real->real->bool)
                          ((real_abs:real->real)
                          ((psum:num#num->(num->real)->real)
                           ((N:num),(N1:num) + (N2:num))
                          (\(n:num).
                               (real_mul:real->real->real)
                               ((real_div:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_neg:real->real)
                                 ((real_of_num:num->real)1))
                                (n:num))
                               ((real_of_num:num->real)
                               (2 * (n:num) +
                                1)))
                               ((real_pow:real->num->real) (x:real)
                               (2 * (n:num) + 1)))))
                          ((real_div:real->real->real) (e:real)
                          ((real_of_num:num->real)6)) [93]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "N1 + N2 = 0")),5,8,10,12,36,34,38,41,40,46,45,53,52,54,56;
                          (real_lt:real->real->bool)
                          ((real_abs:real->real)
                          ((psum:num#num->(num->real)->real)
                           ((N:num),(N1:num) + (N2:num))
                          (\(n:num).
                               (real_mul:real->real->real)
                               ((real_div:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_neg:real->real)
                                 ((real_of_num:num->real)1))
                                (n:num))
                               ((real_of_num:num->real)
                               (2 * (n:num) +
                                1)))
                               ((real_pow:real->num->real) (x:real)
                               (2 * (n:num) + 1)))))
                          ((real_div:real->real->real) (e:real)
                          ((real_of_num:num->real)6))
                          ==> (F:bool) [94]
                          proof
                            assume (real_lt:real->real->bool)
                                   ((real_abs:real->real)
                                   ((psum:num#num->(num->real)->real)
                                    ((N:num),(N1:num) + (N2:num))
                                   (\(n:num).
                                        (real_mul:real->real->real)
                                        ((real_div:real->real->real)
                                         ((real_pow:real->num->real)
                                          ((real_neg:real->real)
                                          ((real_of_num:num->real)1))
                                         (n:num))
                                        ((real_of_num:num->real)
                                        (2 * (n:num) +
                                         1)))
                                        ((real_pow:real->num->real)
                                         (x:real)
                                        (2 * (n:num) + 1)))))
                                   ((real_div:real->real->real)
                                    (e:real)
                                   ((real_of_num:num->real)6)) [95];
                            (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((psum:num#num->(num->real)->real)
                             ((N:num),(N1:num) + (N2:num))
                            (\(n:num).
                                 (real_mul:real->real->real)
                                 ((real_div:real->real->real)
                                  ((real_pow:real->num->real)
                                   ((real_neg:real->real)
                                   ((real_of_num:num->real)1))
                                  (n:num))
                                 ((real_of_num:num->real)
                                 (2 * (n:num) +
                                  1)))
                                 ((real_pow:real->num->real) (x:real)
                                 (2 * (n:num) + 1)))))
                            ((real_div:real->real->real) (e:real)
                            ((real_of_num:num->real)6))
                            ==> (real_lt:real->real->bool)
                                ((real_abs:real->real)
                                ((real_sub:real->real->real)
                                 ((real_add:real->real->real)
                                  ((psum:num#num->(num->real)->real)
                                   (0,(N:num))
                                  (\(n:num).
                                       (real_mul:real->real->real)
                                       ((real_div:real->real->real)
                                        ((real_pow:real->num->real)
                                         ((real_neg:real->real)
                                         ((real_of_num:num->real)1))
                                        (n:num))
                                       ((real_of_num:num->real)
                                       (2 * (n:num) +
                                        1)))
                                       ((real_pow:real->num->real)
                                        (x:real)
                                       (2 * (n:num) + 1))))
                                 ((psum:num#num->(num->real)->real)
                                  ((N:num),(N1:num) + (N2:num))
                                 (\(n:num).
                                      (real_mul:real->real->real)
                                      ((real_div:real->real->real)
                                       ((real_pow:real->num->real)
                                        ((real_neg:real->real)
                                        ((real_of_num:num->real)1))
                                       (n:num))
                                      ((real_of_num:num->real)
                                      (2 * (n:num) +
                                       1)))
                                      ((real_pow:real->num->real)
                                       (x:real)
                                      (2 * (n:num) + 1)))))
                                ((atn:real->real) (x:real))))
                                ((real_div:real->real->real) (e:real)
                                ((real_of_num:num->real)6))
                            ==> (real_lt:real->real->bool) (x:real)
                                ((real_of_num:num->real)1)
                            ==> (real_lt:real->real->bool)
                                ((real_of_num:num->real)0)
                                (x:real)
                            ==> (real_lt:real->real->bool)
                                ((real_abs:real->real)
                                ((real_sub:real->real->real)
                                 ((atn:real->real)
                                 ((real_of_num:num->real)1))
                                ((atn:real->real) (x:real))))
                                ((real_div:real->real->real) (e:real)
                                ((real_of_num:num->real)6))
                            ==> (real_lt:real->real->bool)
                                ((real_abs:real->real)
                                ((real_sub:real->real->real)
                                 ((psum:num#num->(num->real)->real)
                                  (0,(N:num))
                                 (\(n:num).
                                      (real_div:real->real->real)
                                      ((real_pow:real->num->real)
                                       ((real_neg:real->real)
                                       ((real_of_num:num->real)1))
                                      (n:num))
                                      ((real_of_num:num->real)
                                      (2 * (n:num) +
                                       1))))
                                ((psum:num#num->(num->real)->real)
                                 (0,(N:num))
                                (\(n:num).
                                     (real_mul:real->real->real)
                                     ((real_div:real->real->real)
                                      ((real_pow:real->num->real)
                                       ((real_neg:real->real)
                                       ((real_of_num:num->real)1))
                                      (n:num))
                                     ((real_of_num:num->real)
                                     (2 * (n:num) +
                                      1)))
                                     ((real_pow:real->num->real)
                                      (x:real)
                                     (2 * (n:num) + 1))))))
                                ((real_div:real->real->real) (e:real)
                                ((real_of_num:num->real)6))
                            ==> ~(real_lt:real->real->bool)
                                 ((real_abs:real->real)
                                 ((real_sub:real->real->real)
                                  ((psum:num#num->(num->real)->real)
                                   (0,(N:num))
                                  (\(n:num).
                                       (real_div:real->real->real)
                                       ((real_pow:real->num->real)
                                        ((real_neg:real->real)
                                        ((real_of_num:num->real)1))
                                       (n:num))
                                       ((real_of_num:num->real)
                                       (2 * (n:num) +
                                        1))))
                                 (s:real)))
                                 ((real_div:real->real->real) (e:real)
                                 ((real_of_num:num->real)3)) [96]
                            proof
                              assume (real_lt:real->real->bool)
                                     ((real_abs:real->real)
                                     ((psum:num#num->(num->real)->real)
                                      ((N:num),(N1:num) + (N2:num))
                                     (\(n:num).
                                          (real_mul:real->real->real)
                                          ((real_div:real->real->real)
                                           ((real_pow:real->num->real)
                                            ((real_neg:real->real)
                                            ((real_of_num:num->real)1))
                                           (n:num))
                                          ((real_of_num:num->real)
                                          (2 * (n:num) +
                                           1)))
                                          ((real_pow:real->num->real)
                                           (x:real)
                                          (2 * (n:num) + 1)))))
                                     ((real_div:real->real->real)
                                      (e:real)
                                     ((real_of_num:num->real)6)) [97];
                              assume (real_lt:real->real->bool)
                                     ((real_abs:real->real)
                                     ((real_sub:real->real->real)
                                      ((real_add:real->real->real)
                                       ((psum:num#num->(num->real)->real)
                                        (0,(N:num))
                                       (\(n:num).
                                            (real_mul:real->real->real)
                                            ((real_div:real->real->real)
                                             ((real_pow:real->num->real)
                                              ((real_neg:real->real)
                                              ((real_of_num:num->real)1))
                                             (n:num))
                                            ((real_of_num:num->real)
                                            (2 * (n:num) +
                                             1)))
                                            ((real_pow:real->num->real)
                                             (x:real)
                                            (2 * (n:num) + 1))))
                                      ((psum:num#num->(num->real)->real)
                                       ((N:num),(N1:num) + (N2:num))
                                      (\(n:num).
                                           (real_mul:real->real->real)
                                           ((real_div:real->real->real)
                                            ((real_pow:real->num->real)
                                             ((real_neg:real->real)
                                             ((real_of_num:num->real)1))
                                            (n:num))
                                           ((real_of_num:num->real)
                                           (2 * (n:num) +
                                            1)))
                                           ((real_pow:real->num->real)
                                            (x:real)
                                           (2 * (n:num) + 1)))))
                                     ((atn:real->real) (x:real))))
                                     ((real_div:real->real->real)
                                      (e:real)
                                     ((real_of_num:num->real)6)) [98];
                              assume (real_lt:real->real->bool)
                                     (x:real)
                                     ((real_of_num:num->real)1) [99];
                              assume (real_lt:real->real->bool)
                                     ((real_of_num:num->real)0)
                                     (x:real) [100];
                              assume (real_lt:real->real->bool)
                                     ((real_abs:real->real)
                                     ((real_sub:real->real->real)
                                      ((atn:real->real)
                                      ((real_of_num:num->real)1))
                                     ((atn:real->real) (x:real))))
                                     ((real_div:real->real->real)
                                      (e:real)
                                     ((real_of_num:num->real)6)) [101];
                              assume (real_lt:real->real->bool)
                                     ((real_abs:real->real)
                                     ((real_sub:real->real->real)
                                      ((psum:num#num->(num->real)->real)
                                       (0,(N:num))
                                      (\(n:num).
                                           (real_div:real->real->real)
                                           ((real_pow:real->num->real)
                                            ((real_neg:real->real)
                                            ((real_of_num:num->real)1))
                                           (n:num))
                                           ((real_of_num:num->real)
                                           (2 * (n:num) +
                                            1))))
                                     ((psum:num#num->(num->real)->real)
                                      (0,(N:num))
                                     (\(n:num).
                                          (real_mul:real->real->real)
                                          ((real_div:real->real->real)
                                           ((real_pow:real->num->real)
                                            ((real_neg:real->real)
                                            ((real_of_num:num->real)1))
                                           (n:num))
                                          ((real_of_num:num->real)
                                          (2 * (n:num) +
                                           1)))
                                          ((real_pow:real->num->real)
                                           (x:real)
                                          (2 * (n:num) + 1))))))
                                     ((real_div:real->real->real)
                                      (e:real)
                                     ((real_of_num:num->real)6)) [102];
                              ~(real_lt:real->real->bool)
                               ((real_abs:real->real)
                               ((real_sub:real->real->real)
                                ((psum:num#num->(num->real)->real)
                                 (0,(N:num))
                                (\(n:num).
                                     (real_mul:real->real->real)
                                     ((real_div:real->real->real)
                                      ((real_pow:real->num->real)
                                       ((real_neg:real->real)
                                       ((real_of_num:num->real)1))
                                      (n:num))
                                     ((real_of_num:num->real)
                                     (2 * (n:num) +
                                      1)))
                                     ((real_pow:real->num->real)
                                      (x:real)
                                     (2 * (n:num) + 1))))
                               (s:real)))
                               ((real_div:real->real->real) (e:real)
                               ((real_of_num:num->real)2)) [103]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),5,8,10,36,34,38,101,100,99,98,97;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP
        (REAL_ARITH
           (parse_term
              "abs(s1 - sx) < e / &6\n    ==> ~(abs(sx - s) < e / &2) ==> ~(abs(s1 - s) < e / &3)"))))),5,8,10,36,34,38,102,101,100,99,98,97,103;
                            ~(real_lt:real->real->bool)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real)
                              ((psum:num#num->(num->real)->real)
                               (0,(N:num))
                              (\(n:num).
                                   (real_div:real->real->real)
                                   ((real_pow:real->num->real)
                                    ((real_neg:real->real)
                                    ((real_of_num:num->real)1))
                                   (n:num))
                                   ((real_of_num:num->real)
                                   (2 * (n:num) +
                                    1))))
                             (s:real)))
                             ((real_div:real->real->real) (e:real)
                             ((real_of_num:num->real)3)) [104]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [REAL_SUB_LDISTRIB; SUM_SUB; REAL_MUL_RID])),5,8,10,36,34,38,41,40,46,45,53,95,96;
                            ~(real_lt:real->real->bool)
                             ((real_abs:real->real)
                             ((psum:num#num->(num->real)->real)
                              ((N:num),(N1:num) + (N2:num))
                             (\(n:num).
                                  (real_div:real->real->real)
                                  ((real_pow:real->num->real)
                                   ((real_neg:real->real)
                                   ((real_of_num:num->real)1))
                                  (n:num))
                                  ((real_of_num:num->real)
                                  (2 * (n:num) +
                                   1)))))
                             ((real_div:real->real->real) (e:real)
                             ((real_of_num:num->real)7)) [105]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP
        (REAL_ARITH
           (parse_term
              "abs((slo + shi) - s) < e / &6\n    ==> ~(abs(slo - s) < e / &3) ==> ~(abs(shi) < e / &7)"))))),5,8,10,36,34,38,41,40,46,45,53,52,95,104;
                            ((N:num) >= (N:num)
                             ==> (real_lt:real->real->bool)
                                 ((real_abs:real->real)
                                 ((psum:num#num->(num->real)->real)
                                  ((N:num),(N1:num) + (N2:num))
                                 (\(n:num).
                                      (real_div:real->real->real)
                                      ((real_pow:real->num->real)
                                       ((real_neg:real->real)
                                       ((real_of_num:num->real)1))
                                      (n:num))
                                      ((real_of_num:num->real)
                                      (2 * (n:num) +
                                       1)))))
                                 ((real_div:real->real->real) (e:real)
                                 ((real_of_num:num->real)7)))
                            ==> (F:bool) [106]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GE; LE_REFL]),5,8,10,36,34,38,41,40,46,45,53,52,95,105;
                            (F:bool) [107]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPECL [parse_term "N:num"; parse_term "N1 + N2:num"]))),5,8,10,12,36,34,38,41,40,46,45,53,52,95,106;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,8,10,12,36,34,38,41,40,46,45,53,52,95,107;
                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "abs(sum(N,N1+N2) (\\n. -- &1 pow n / &(2 * n + 1) * x pow (2 * n + 1)))\n     < e / &6")
  ASSUME_TAC),5,8,10,12,36,34,38,41,40,46,45,53,52,93,94;
                        (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real)
                         ((real_add:real->real->real)
                          ((psum:num#num->(num->real)->real)
                           (0,(N:num))
                          (\(n:num).
                               (real_mul:real->real->real)
                               ((real_div:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_neg:real->real)
                                 ((real_of_num:num->real)1))
                                (n:num))
                               ((real_of_num:num->real)
                               (2 * (n:num) +
                                1)))
                               ((real_pow:real->num->real) (x:real)
                               (2 * (n:num) + 1))))
                         ((psum:num#num->(num->real)->real)
                          ((N:num),(N1:num) + (N2:num))
                         (\(n:num).
                              (real_mul:real->real->real)
                              ((real_div:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_neg:real->real)
                                ((real_of_num:num->real)1))
                               (n:num))
                              ((real_of_num:num->real)
                              (2 * (n:num) + 1)))
                              ((real_pow:real->num->real) (x:real)
                              (2 * (n:num) + 1)))))
                        ((atn:real->real) (x:real))))
                        ((real_div:real->real->real) (e:real)
                        ((real_of_num:num->real)6))
                        ==> ~(real_lt:real->real->bool)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real)
                              ((real_add:real->real->real)
                               ((psum:num#num->(num->real)->real)
                                (0,(N:num))
                               (\(n:num).
                                    (real_div:real->real->real)
                                    ((real_pow:real->num->real)
                                     ((real_neg:real->real)
                                     ((real_of_num:num->real)1))
                                    (n:num))
                                    ((real_of_num:num->real)
                                    (2 * (n:num) +
                                     1))))
                              ((psum:num#num->(num->real)->real)
                               ((N:num),(N1:num) + (N2:num))
                              (\(n:num).
                                   (real_div:real->real->real)
                                   ((real_pow:real->num->real)
                                    ((real_neg:real->real)
                                    ((real_of_num:num->real)1))
                                   (n:num))
                                   ((real_of_num:num->real)
                                   (2 * (n:num) +
                                    1)))))
                             (s:real)))
                             ((real_div:real->real->real) (e:real)
                             ((real_of_num:num->real)6)) [108]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),5,8,10,12,36,34,38,41,40,46,45,51;
                        (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real)
                         ((real_add:real->real->real)
                          ((psum:num#num->(num->real)->real)
                           (0,(N:num))
                          (\(n:num).
                               (real_mul:real->real->real)
                               ((real_div:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_neg:real->real)
                                 ((real_of_num:num->real)1))
                                (n:num))
                               ((real_of_num:num->real)
                               (2 * (n:num) +
                                1)))
                               ((real_pow:real->num->real) (x:real)
                               (2 * (n:num) + 1))))
                         ((psum:num#num->(num->real)->real)
                          (0 + (N:num),(N1:num) + (N2:num))
                         (\(n:num).
                              (real_mul:real->real->real)
                              ((real_div:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_neg:real->real)
                                ((real_of_num:num->real)1))
                               (n:num))
                              ((real_of_num:num->real)
                              (2 * (n:num) + 1)))
                              ((real_pow:real->num->real) (x:real)
                              (2 * (n:num) + 1)))))
                        ((atn:real->real) (x:real))))
                        ((real_div:real->real->real) (e:real)
                        ((real_of_num:num->real)6))
                        ==> ~(real_lt:real->real->bool)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real)
                              ((real_add:real->real->real)
                               ((psum:num#num->(num->real)->real)
                                (0,(N:num))
                               (\(n:num).
                                    (real_div:real->real->real)
                                    ((real_pow:real->num->real)
                                     ((real_neg:real->real)
                                     ((real_of_num:num->real)1))
                                    (n:num))
                                    ((real_of_num:num->real)
                                    (2 * (n:num) +
                                     1))))
                              ((psum:num#num->(num->real)->real)
                               (0 + (N:num),(N1:num) + (N2:num))
                              (\(n:num).
                                   (real_div:real->real->real)
                                   ((real_pow:real->num->real)
                                    ((real_neg:real->real)
                                    ((real_of_num:num->real)1))
                                   (n:num))
                                   ((real_of_num:num->real)
                                   (2 * (n:num) +
                                    1)))))
                             (s:real)))
                             ((real_div:real->real->real) (e:real)
                             ((real_of_num:num->real)6)) [109]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES]),5,8,10,12,36,34,38,41,40,46,45,108;
                        (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real)
                         ((psum:num#num->(num->real)->real)
                          (0,(N:num) + (N1:num) + (N2:num))
                         (\(n:num).
                              (real_mul:real->real->real)
                              ((real_div:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_neg:real->real)
                                ((real_of_num:num->real)1))
                               (n:num))
                              ((real_of_num:num->real)
                              (2 * (n:num) + 1)))
                              ((real_pow:real->num->real) (x:real)
                              (2 * (n:num) + 1))))
                        ((atn:real->real) (x:real))))
                        ((real_div:real->real->real) (e:real)
                        ((real_of_num:num->real)6))
                        ==> ~(real_lt:real->real->bool)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real)
                              ((psum:num#num->(num->real)->real)
                               (0,(N:num) + (N1:num) + (N2:num))
                              (\(n:num).
                                   (real_div:real->real->real)
                                   ((real_pow:real->num->real)
                                    ((real_neg:real->real)
                                    ((real_of_num:num->real)1))
                                   (n:num))
                                   ((real_of_num:num->real)
                                   (2 * (n:num) +
                                    1))))
                             (s:real)))
                             ((real_div:real->real->real) (e:real)
                             ((real_of_num:num->real)6)) [110]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM SUM_SPLIT]),5,8,10,12,36,34,38,41,40,46,45,109;
                        (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real)
                         ((psum:num#num->(num->real)->real)
                          (0,(N:num) + (N1:num) + (N2:num))
                         (\(n:num).
                              (real_mul:real->real->real)
                              ((real_div:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_neg:real->real)
                                ((real_of_num:num->real)1))
                               (n:num))
                              ((real_of_num:num->real)
                              (2 * (n:num) + 1)))
                              ((real_pow:real->num->real) (x:real)
                              (2 * (n:num) + 1))))
                        ((atn:real->real) (x:real))))
                        ((real_div:real->real->real) (e:real)
                        ((real_of_num:num->real)6))
                        ==> (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real)
                             ((psum:num#num->(num->real)->real)
                              (0,(N:num) + (N1:num) + (N2:num))
                             (\(n:num).
                                  (real_div:real->real->real)
                                  ((real_pow:real->num->real)
                                   ((real_neg:real->real)
                                   ((real_of_num:num->real)1))
                                  (n:num))
                                  ((real_of_num:num->real)
                                  (2 * (n:num) +
                                   1))))
                            (s:real)))
                            ((real_div:real->real->real) (e:real)
                            ((real_of_num:num->real)6))
                        ==> (F:bool) [111]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),5,8,10,12,36,34,38,41,40,46,45,110;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (thenl_
     (then_
        (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "N + N1 + N2:num"))))
        ANTS_TAC) [ARITH_TAC; ALL_TAC])),5,8,10,12,36,34,38,41,40,46,45,48,50,111;
                      ~(?(N:num).
                            !(n:num).
                                (n:num) >= (N:num)
                                ==> (real_lt:real->real->bool)
                                    ((real_abs:real->real)
                                    ((real_sub:real->real->real)
                                     ((psum:num#num->(num->real)->real)
                                      (0,(n:num))
                                     (\(n:num).
                                          (real_div:real->real->real)
                                          ((real_pow:real->num->real)
                                           ((real_neg:real->real)
                                           ((real_of_num:num->real)1))
                                          (n:num))
                                          ((real_of_num:num->real)
                                          (2 * (n:num) +
                                           1))))
                                    (s:real)))
                                    ((real_div:real->real->real)
                                     (e:real)
                                    ((real_of_num:num->real)6))) [112]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "N2:num"))),5,8,10,12,36,34,38,41,40,46,45,48,49;
                      ((real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       ((real_div:real->real->real) (e:real)
                       ((real_of_num:num->real)6))
                       ==> (?(N:num).
                                !(n:num).
                                    (n:num) >= (N:num)
                                    ==> (real_lt:real->real->bool)
                                        ((real_abs:real->real)
                                        ((real_sub:real->real->real)
                                         ((psum:num#num->(num->real)->real)
                                          (0,(n:num))
                                         (\(n:num).
                                              (real_div:real->real->real)
                                              ((real_pow:real->num->real)
                                               ((real_neg:real->real)
                                               ((real_of_num:num->real)1))
                                              (n:num))
                                              ((real_of_num:num->real)
                                              (2 * (n:num) +
                                               1))))
                                        (s:real)))
                                        ((real_div:real->real->real)
                                         (e:real)
                                        ((real_of_num:num->real)6))))
                      ==> (F:bool) [113]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LT_DIV; REAL_OF_NUM_LT; ARITH]),5,8,10,12,36,34,38,41,40,46,45,48,112;
                      ~(!(e:real).
                            (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            (e:real)
                            ==> (?(N:num).
                                     !(n:num).
                                         (n:num) >= (N:num)
                                         ==> (real_lt:real->real->bool)
                                             ((real_abs:real->real)
                                             ((real_sub:real->real->real)
                                              ((psum:num#num->(num->real)->real)
                                               (0,(n:num))
                                              (\(n:num).
                                                  (real_div:real->real->real)
                                                  (
                                                  (real_pow:real->num->real)
                                                  (
                                                  (real_neg:real->real)
                                                  (
                                                  (real_of_num:num->real)1))
                                                  (n:num))
                                                  (
                                                  (real_of_num:num->real)
                                                  (2 * (n:num) +
                                                  1))))
                                             (s:real)))
                                             (e:real))) [114]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "e / &6")))),5,8,10,12,36,34,38,41,40,46,45,48,113;
                      (\(n:num).
                           (psum:num#num->(num->real)->real)
                           (0,(n:num))
                           (\(n:num).
                                (real_div:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_neg:real->real)
                                 ((real_of_num:num->real)1))
                                (n:num))
                                ((real_of_num:num->real)
                                (2 * (n:num) +
                                 1)))) tends_num_real
                      (s:real)
                      ==> (F:bool) [115]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SEQ]),5,8,10,12,36,34,38,41,40,46,45,48,114;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [sums]))),6,5,8,10,12,36,34,38,41,40,46,45,48,115;
                    ~(?(N:num).
                          !(n:num).
                              (n:num) >= (N:num)
                              ==> (real_lt:real->real->bool)
                                  ((real_abs:real->real)
                                  ((real_sub:real->real->real)
                                   ((psum:num#num->(num->real)->real)
                                    (0,(n:num))
                                   (\(n:num).
                                        (real_mul:real->real->real)
                                        ((real_div:real->real->real)
                                         ((real_pow:real->num->real)
                                          ((real_neg:real->real)
                                          ((real_of_num:num->real)1))
                                         (n:num))
                                        ((real_of_num:num->real)
                                        (2 * (n:num) +
                                         1)))
                                        ((real_pow:real->num->real)
                                         (x:real)
                                        (2 * (n:num) + 1))))
                                  ((atn:real->real) (x:real))))
                                  ((real_div:real->real->real) (e:real)
                                  ((real_of_num:num->real)6))) [116]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "N1:num"))),6,5,8,10,12,36,34,38,41,40,46,45,47;
                    ((real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((real_div:real->real->real) (e:real)
                     ((real_of_num:num->real)6))
                     ==> (?(N:num).
                              !(n:num).
                                  (n:num) >= (N:num)
                                  ==> (real_lt:real->real->bool)
                                      ((real_abs:real->real)
                                      ((real_sub:real->real->real)
                                       ((psum:num#num->(num->real)->real)
                                        (0,(n:num))
                                       (\(n:num).
                                            (real_mul:real->real->real)
                                            ((real_div:real->real->real)
                                             ((real_pow:real->num->real)
                                              ((real_neg:real->real)
                                              ((real_of_num:num->real)1))
                                             (n:num))
                                            ((real_of_num:num->real)
                                            (2 * (n:num) +
                                             1)))
                                            ((real_pow:real->num->real)
                                             (x:real)
                                            (2 * (n:num) + 1))))
                                      ((atn:real->real) (x:real))))
                                      ((real_div:real->real->real)
                                       (e:real)
                                      ((real_of_num:num->real)6))))
                    ==> (F:bool) [117]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LT_DIV; REAL_OF_NUM_LT; ARITH]),6,5,8,10,12,36,34,38,41,40,46,45,116;
                    ~(!(e:real).
                          (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          (e:real)
                          ==> (?(N:num).
                                   !(n:num).
                                       (n:num) >= (N:num)
                                       ==> (real_lt:real->real->bool)
                                           ((real_abs:real->real)
                                           ((real_sub:real->real->real)
                                            ((psum:num#num->(num->real)->real)
                                             (0,(n:num))
                                            (\(n:num).
                                                (real_mul:real->real->real)
                                                (
                                                (real_div:real->real->real)
                                                (
                                                (real_pow:real->num->real)
                                                (
                                                (real_neg:real->real)
                                                (
                                                (real_of_num:num->real)1))
                                                (n:num))
                                                (
                                                (real_of_num:num->real)
                                                (2 * (n:num) +
                                                1)))
                                                (
                                                (real_pow:real->num->real)
                                                (x:real)
                                                (2 * (n:num) + 1))))
                                           ((atn:real->real) (x:real))))
                                           (e:real))) [118]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "e / &6")))),6,5,8,10,12,36,34,38,41,40,46,45,117;
                    (\(n:num).
                         (real_mul:real->real->real)
                         ((real_div:real->real->real)
                          ((real_pow:real->num->real)
                           ((real_neg:real->real)
                           ((real_of_num:num->real)1))
                          (n:num))
                         ((real_of_num:num->real)(2 * (n:num) + 1)))
                         ((real_pow:real->num->real) (x:real)
                         (2 * (n:num) + 1))) sums
                    (atn:real->real) (x:real)
                    ==> (F:bool) [119]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [sums; SEQ]),6,5,8,10,12,36,34,38,41,40,46,45,118;
                    (F:bool) [120]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP REAL_ATN_POWSER_ALT))),6,5,8,10,12,36,34,38,41,40,46,45,44,119;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,5,8,10,12,36,34,38,41,40,46,45,44,120;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&0 < x /\\ x < &1 /\\ abs x < &1") STRIP_ASSUME_TAC),6,5,8,10,12,36,34,38,41,40,42,43;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (thenl_
     (then_ (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "x:real"))))
        ANTS_TAC) [ASM_REAL_ARITH_TAC; DISCH_TAC])),6,5,8,10,12,36,35,34,33,38,39;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "x = &1 - min (min (d1 / &2) (d2 / &2)) (&1 / &2)")),6,5,8,10,12,36,35,34,33,37;
            ~((?(d:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (d:real) /\
                   (!(x:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (x:real))) /\
                        (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (x:real)))
                        (d:real)
                        ==> (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real)
                             ((atn:real->real)
                             ((real_of_num:num->real)1))
                            ((atn:real->real) (x:real))))
                            ((real_div:real->real->real) (e:real)
                            ((real_of_num:num->real)6)))) /\
              (?(d:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (d:real) /\
                   (!(x:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (x:real))) /\
                        (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (x:real)))
                        (d:real)
                        ==> (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((psum:num#num->(num->real)->real)
                             (0,(N:num))
                            (\(n:num).
                                 (real_mul:real->real->real)
                                 ((real_div:real->real->real)
                                  ((real_pow:real->num->real)
                                   ((real_neg:real->real)
                                   ((real_of_num:num->real)1))
                                  (n:num))
                                 ((real_of_num:num->real)
                                 (2 * (n:num) +
                                  1)))
                                 ((real_sub:real->real->real)
                                  ((real_of_num:num->real)1)
                                 ((real_pow:real->num->real) (x:real)
                                 (2 * (n:num) + 1))))))
                            ((real_div:real->real->real) (e:real)
                            ((real_of_num:num->real)6))))) [121]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term "d1:real") STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN (parse_term "d2:real") STRIP_ASSUME_TAC))),6,5,8,10,12,32;
            ~((?(d:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (d:real) /\
                   (!(x:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (x:real))) /\
                        (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (x:real)))
                        (d:real)
                        ==> (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real)
                             ((atn:real->real)
                             ((real_of_num:num->real)1))
                            ((atn:real->real) (x:real))))
                            ((real_div:real->real->real) (e:real)
                            ((real_of_num:num->real)6)))) /\
              (?(d:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (d:real) /\
                   (!(x:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (x:real))) /\
                        (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real)
                         ((real_of_num:num->real)1)
                        (x:real)))
                        (d:real)
                        ==> (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((psum:num#num->(num->real)->real)
                             (0,(N:num))
                            (\(n:num).
                                 (real_sub:real->real->real)
                                 ((real_mul:real->real->real)
                                  ((real_div:real->real->real)
                                   ((real_pow:real->num->real)
                                    ((real_neg:real->real)
                                    ((real_of_num:num->real)1))
                                   (n:num))
                                  ((real_of_num:num->real)
                                  (2 * (n:num) +
                                   1)))
                                 ((real_pow:real->num->real)
                                  ((real_of_num:num->real)1)
                                 (2 * (n:num) + 1)))
                                 ((real_mul:real->real->real)
                                  ((real_div:real->real->real)
                                   ((real_pow:real->num->real)
                                    ((real_neg:real->real)
                                    ((real_of_num:num->real)1))
                                   (n:num))
                                  ((real_of_num:num->real)
                                  (2 * (n:num) +
                                   1)))
                                 ((real_pow:real->num->real) (x:real)
                                 (2 * (n:num) + 1))))))
                            ((real_div:real->real->real) (e:real)
                            ((real_of_num:num->real)6))))) [122]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POW_ONE; GSYM REAL_SUB_LDISTRIB]),6,5,8,10,12,121;
            ~((?(d:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (d:real) /\
                   (!(x:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_abs:real->real)
                        ((real_neg:real->real)
                        ((real_sub:real->real->real) (x:real)
                        ((real_of_num:num->real)1)))) /\
                        (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_neg:real->real)
                        ((real_sub:real->real->real) (x:real)
                        ((real_of_num:num->real)1))))
                        (d:real)
                        ==> (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_neg:real->real)
                            ((real_sub:real->real->real)
                             ((atn:real->real) (x:real))
                            ((atn:real->real)
                            ((real_of_num:num->real)1)))))
                            ((real_div:real->real->real) (e:real)
                            ((real_of_num:num->real)6)))) /\
              (?(d:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (d:real) /\
                   (!(x:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_abs:real->real)
                        ((real_neg:real->real)
                        ((real_sub:real->real->real) (x:real)
                        ((real_of_num:num->real)1)))) /\
                        (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_neg:real->real)
                        ((real_sub:real->real->real) (x:real)
                        ((real_of_num:num->real)1))))
                        (d:real)
                        ==> (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_neg:real->real)
                            ((psum:num#num->(num->real)->real)
                             (0,(N:num))
                            (\(n:num).
                                 (real_sub:real->real->real)
                                 ((real_mul:real->real->real)
                                  ((real_div:real->real->real)
                                   ((real_pow:real->num->real)
                                    ((real_neg:real->real)
                                    ((real_of_num:num->real)1))
                                   (n:num))
                                  ((real_of_num:num->real)
                                  (2 * (n:num) +
                                   1)))
                                 ((real_pow:real->num->real) (x:real)
                                 (2 * (n:num) + 1)))
                                 ((real_mul:real->real->real)
                                  ((real_div:real->real->real)
                                   ((real_pow:real->num->real)
                                    ((real_neg:real->real)
                                    ((real_of_num:num->real)1))
                                   (n:num))
                                  ((real_of_num:num->real)
                                  (2 * (n:num) +
                                   1)))
                                 ((real_pow:real->num->real)
                                  ((real_of_num:num->real)1)
                                 (2 * (n:num) + 1)))))))
                            ((real_div:real->real->real) (e:real)
                            ((real_of_num:num->real)6))))) [123]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM SUM_NEG; REAL_NEG_SUB; GSYM REAL_MUL_RNEG]),6,5,8,10,12,122;
            ~((?(d:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (d:real) /\
                   (!(x:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x:real)
                        ((real_of_num:num->real)1))) /\
                        (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x:real)
                        ((real_of_num:num->real)1)))
                        (d:real)
                        ==> (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real)
                             ((atn:real->real) (x:real))
                            ((atn:real->real)
                            ((real_of_num:num->real)1))))
                            ((real_div:real->real->real) (e:real)
                            ((real_of_num:num->real)6)))) /\
              (?(d:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (d:real) /\
                   (!(x:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x:real)
                        ((real_of_num:num->real)1))) /\
                        (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x:real)
                        ((real_of_num:num->real)1)))
                        (d:real)
                        ==> (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((psum:num#num->(num->real)->real)
                             (0,(N:num))
                            (\(n:num).
                                 (real_sub:real->real->real)
                                 ((real_mul:real->real->real)
                                  ((real_div:real->real->real)
                                   ((real_pow:real->num->real)
                                    ((real_neg:real->real)
                                    ((real_of_num:num->real)1))
                                   (n:num))
                                  ((real_of_num:num->real)
                                  (2 * (n:num) +
                                   1)))
                                 ((real_pow:real->num->real) (x:real)
                                 (2 * (n:num) + 1)))
                                 ((real_mul:real->real->real)
                                  ((real_div:real->real->real)
                                   ((real_pow:real->num->real)
                                    ((real_neg:real->real)
                                    ((real_of_num:num->real)1))
                                   (n:num))
                                  ((real_of_num:num->real)
                                  (2 * (n:num) +
                                   1)))
                                 ((real_pow:real->num->real)
                                  ((real_of_num:num->real)1)
                                 (2 * (n:num) + 1))))))
                            ((real_div:real->real->real) (e:real)
                            ((real_of_num:num->real)6))))) [124]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM REAL_ABS_NEG]),6,5,8,10,12,123;
            ((real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((real_div:real->real->real) (e:real)
             ((real_of_num:num->real)6))
             ==> (?(d:real).
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      (d:real) /\
                      (!(x:real).
                           (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (x:real)
                           ((real_of_num:num->real)1))) /\
                           (real_lt:real->real->bool)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (x:real)
                           ((real_of_num:num->real)1)))
                           (d:real)
                           ==> (real_lt:real->real->bool)
                               ((real_abs:real->real)
                               ((real_sub:real->real->real)
                                ((atn:real->real) (x:real))
                               ((atn:real->real)
                               ((real_of_num:num->real)1))))
                               ((real_div:real->real->real) (e:real)
                               ((real_of_num:num->real)6))))) /\
            ((real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((real_div:real->real->real) (e:real)
             ((real_of_num:num->real)6))
             ==> (?(d:real).
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      (d:real) /\
                      (!(x:real).
                           (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (x:real)
                           ((real_of_num:num->real)1))) /\
                           (real_lt:real->real->bool)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (x:real)
                           ((real_of_num:num->real)1)))
                           (d:real)
                           ==> (real_lt:real->real->bool)
                               ((real_abs:real->real)
                               ((real_sub:real->real->real)
                                ((psum:num#num->(num->real)->real)
                                 (0,(N:num))
                                (\(n:num).
                                     (real_mul:real->real->real)
                                     ((real_div:real->real->real)
                                      ((real_pow:real->num->real)
                                       ((real_neg:real->real)
                                       ((real_of_num:num->real)1))
                                      (n:num))
                                     ((real_of_num:num->real)
                                     (2 * (n:num) +
                                      1)))
                                     ((real_pow:real->num->real)
                                      (x:real)
                                     (2 * (n:num) + 1))))
                               ((psum:num#num->(num->real)->real)
                                (0,(N:num))
                               (\(n:num).
                                    (real_mul:real->real->real)
                                    ((real_div:real->real->real)
                                     ((real_pow:real->num->real)
                                      ((real_neg:real->real)
                                      ((real_of_num:num->real)1))
                                     (n:num))
                                    ((real_of_num:num->real)
                                    (2 * (n:num) +
                                     1)))
                                    ((real_pow:real->num->real)
                                     ((real_of_num:num->real)1)
                                    (2 * (n:num) + 1))))))
                               ((real_div:real->real->real) (e:real)
                               ((real_of_num:num->real)6)))))
            ==> (F:bool) [125]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LT_DIV; REAL_OF_NUM_LT; ARITH; GSYM SUM_SUB]),6,5,8,10,12,124;
            ~(!(e:real).
                  ((real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (e:real)
                   ==> (?(d:real).
                            (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            (d:real) /\
                            (!(x:real).
                                 (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((real_abs:real->real)
                                 ((real_sub:real->real->real) (x:real)
                                 ((real_of_num:num->real)1))) /\
                                 (real_lt:real->real->bool)
                                 ((real_abs:real->real)
                                 ((real_sub:real->real->real) (x:real)
                                 ((real_of_num:num->real)1)))
                                 (d:real)
                                 ==> (real_lt:real->real->bool)
                                     ((real_abs:real->real)
                                     ((real_sub:real->real->real)
                                      ((atn:real->real) (x:real))
                                     ((atn:real->real)
                                     ((real_of_num:num->real)1))))
                                     (e:real)))) /\
                  ((real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (e:real)
                   ==> (?(d:real).
                            (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            (d:real) /\
                            (!(x:real).
                                 (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((real_abs:real->real)
                                 ((real_sub:real->real->real) (x:real)
                                 ((real_of_num:num->real)1))) /\
                                 (real_lt:real->real->bool)
                                 ((real_abs:real->real)
                                 ((real_sub:real->real->real) (x:real)
                                 ((real_of_num:num->real)1)))
                                 (d:real)
                                 ==> (real_lt:real->real->bool)
                                     ((real_abs:real->real)
                                     ((real_sub:real->real->real)
                                      ((psum:num#num->(num->real)->real)
                                       (0,(N:num))
                                      (\(n:num).
                                        (real_mul:real->real->real)
                                        (
                                        (real_div:real->real->real)
                                        (
                                        (real_pow:real->num->real)
                                        (
                                        (real_neg:real->real)
                                        ((real_of_num:num->real)1))
                                        (n:num))
                                        (
                                        (real_of_num:num->real)
                                        (2 * (n:num) +
                                        1)))
                                        (
                                        (real_pow:real->num->real)
                                        (x:real)
                                        (2 * (n:num) + 1))))
                                     ((psum:num#num->(num->real)->real)
                                      (0,(N:num))
                                     (\(n:num).
                                        (real_mul:real->real->real)
                                        (
                                        (real_div:real->real->real)
                                        (
                                        (real_pow:real->num->real)
                                        (
                                        (real_neg:real->real)
                                        ((real_of_num:num->real)1))
                                        (n:num))
                                        (
                                        (real_of_num:num->real)
                                        (2 * (n:num) +
                                        1)))
                                        (
                                        (real_pow:real->num->real)
                                        ((real_of_num:num->real)1)
                                        (2 * (n:num) + 1))))))
                                     (e:real))))) [126]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "e / &6")))),6,5,8,10,12,125;
            (!(e:real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (e:real)
                 ==> (?(d:real).
                          (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          (d:real) /\
                          (!(x:real).
                               (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               ((real_abs:real->real)
                               ((real_sub:real->real->real) (x:real)
                               ((real_of_num:num->real)1))) /\
                               (real_lt:real->real->bool)
                               ((real_abs:real->real)
                               ((real_sub:real->real->real) (x:real)
                               ((real_of_num:num->real)1)))
                               (d:real)
                               ==> (real_lt:real->real->bool)
                                   ((real_abs:real->real)
                                   ((real_sub:real->real->real)
                                    ((atn:real->real) (x:real))
                                   ((atn:real->real)
                                   ((real_of_num:num->real)1))))
                                   (e:real))))
            ==> ~(!(e:real).
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      (e:real)
                      ==> (?(d:real).
                               (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               (d:real) /\
                               (!(x:real).
                                    (real_lt:real->real->bool)
                                    ((real_of_num:num->real)0)
                                    ((real_abs:real->real)
                                    ((real_sub:real->real->real)
                                     (x:real)
                                    ((real_of_num:num->real)1))) /\
                                    (real_lt:real->real->bool)
                                    ((real_abs:real->real)
                                    ((real_sub:real->real->real)
                                     (x:real)
                                    ((real_of_num:num->real)1)))
                                    (d:real)
                                    ==> (real_lt:real->real->bool)
                                        (
                                        (real_abs:real->real)
                                        (
                                        (real_sub:real->real->real)
                                        (
                                        (psum:num#num->(num->real)->real)
                                        (0,(N:num))
                                        (\(n:num).
                                        (real_mul:real->real->real)
                                        (
                                        (real_div:real->real->real)
                                        (
                                        (real_pow:real->num->real)
                                        (
                                        (real_neg:real->real)
                                        ((real_of_num:num->real)1))
                                        (n:num))
                                        (
                                        (real_of_num:num->real)
                                        (2 * (n:num) +
                                        1)))
                                        (
                                        (real_pow:real->num->real)
                                        (x:real)
                                        (2 * (n:num) + 1))))
                                        (
                                        (psum:num#num->(num->real)->real)
                                        (0,(N:num))
                                        (\(n:num).
                                        (real_mul:real->real->real)
                                        (
                                        (real_div:real->real->real)
                                        (
                                        (real_pow:real->num->real)
                                        (
                                        (real_neg:real->real)
                                        ((real_of_num:num->real)1))
                                        (n:num))
                                        (
                                        (real_of_num:num->real)
                                        (2 * (n:num) +
                                        1)))
                                        (
                                        (real_pow:real->num->real)
                                        ((real_of_num:num->real)1)
                                        (2 * (n:num) + 1))))))
                                        (e:real)))) [127]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "a ==> ~b <=> ~(a /\\ b)"); AND_FORALL_THM]),6,5,8,10,12,126;
            (atn:real->real) contl (real_of_num:num->real)1
            ==> (\(x:real).
                     (psum:num#num->(num->real)->real) (0,(N:num))
                     (\(n:num).
                          (real_mul:real->real->real)
                          ((real_div:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_neg:real->real)
                            ((real_of_num:num->real)1))
                           (n:num))
                          ((real_of_num:num->real)(2 * (n:num) + 1)))
                          ((real_pow:real->num->real) (x:real)
                          (2 * (n:num) + 1)))) contl
                (real_of_num:num->real)1
            ==> (F:bool) [128]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONTL_LIM; LIM]),6,5,8,10,12,127;
            (\(x:real).
                 (psum:num#num->(num->real)->real) (0,(N:num))
                 (\(n:num).
                      (real_mul:real->real->real)
                      ((real_div:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_neg:real->real)
                        ((real_of_num:num->real)1))
                       (n:num))
                      ((real_of_num:num->real)(2 * (n:num) + 1)))
                      ((real_pow:real->num->real) (x:real)
                      (2 * (n:num) + 1)))) contl
            (real_of_num:num->real)1
            ==> (F:bool) [129]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "atn contl (&1)") MP_TAC),6,5,8,10,12,31,128;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(\\x. sum(0,N) (\\n. (-- &1) pow n / &(2 * n + 1) * x pow (2 * n + 1)))\n    contl (&1)")
  MP_TAC),6,5,8,10,12,30,129;
          ~(?(N:num).
                !(m:num) (n:num).
                    (m:num) >= (N:num)
                    ==> (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((psum:num#num->(num->real)->real)
                         ((m:num),(n:num))
                        (\(n:num).
                             (real_div:real->real->real)
                             ((real_pow:real->num->real)
                              ((real_neg:real->real)
                              ((real_of_num:num->real)1))
                             (n:num))
                             ((real_of_num:num->real)(2 * (n:num) + 1)))))
                        ((real_div:real->real->real) (e:real)
                        ((real_of_num:num->real)7))) [130]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "N:num") STRIP_ASSUME_TAC)),6,5,8,10,11;
          ((real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((real_div:real->real->real) (e:real)
           ((real_of_num:num->real)7))
           ==> (?(N:num).
                    !(m:num) (n:num).
                        (m:num) >= (N:num)
                        ==> (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((psum:num#num->(num->real)->real)
                             ((m:num),(n:num))
                            (\(n:num).
                                 (real_div:real->real->real)
                                 ((real_pow:real->num->real)
                                  ((real_neg:real->real)
                                  ((real_of_num:num->real)1))
                                 (n:num))
                                 ((real_of_num:num->real)
                                 (2 * (n:num) +
                                  1)))))
                            ((real_div:real->real->real) (e:real)
                            ((real_of_num:num->real)7))))
          ==> (F:bool) [131]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LT_DIV; REAL_OF_NUM_LT; ARITH]),6,5,8,10,130;
          ~(!(e:real).
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (e:real)
                ==> (?(N:num).
                         !(m:num) (n:num).
                             (m:num) >= (N:num)
                             ==> (real_lt:real->real->bool)
                                 ((real_abs:real->real)
                                 ((psum:num#num->(num->real)->real)
                                  ((m:num),(n:num))
                                 (\(n:num).
                                      (real_div:real->real->real)
                                      (
                                      (real_pow:real->num->real)
                                      (
                                      (real_neg:real->real)
                                      ((real_of_num:num->real)1))
                                      (n:num))
                                      (
                                      (real_of_num:num->real)
                                      (2 * (n:num) +
                                      1)))))
                                 (e:real))) [132]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "e / &7")))),6,5,8,10,131;
          (summable:(num->real)->bool)
          (\(n:num).
               (real_div:real->real->real)
               ((real_pow:real->num->real)
                ((real_neg:real->real) ((real_of_num:num->real)1))
               (n:num))
               ((real_of_num:num->real)(2 * (n:num) + 1)))
          ==> (F:bool) [133]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [SER_CAUCHY]),6,5,8,10,132;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP SUM_SUMMABLE))),6,5,8,10,133;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),6,5,8,9;
      ~(real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_abs:real->real)
       ((real_sub:real->real->real) (s:real)
       ((atn:real->real) ((real_of_num:num->real)1)))) [134]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ABBREV_TAC (parse_term "e = abs(s - atn(&1))")),6,5,7;
      (s:real) = (atn:real->real) ((real_of_num:num->real)1) [135]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "~(&0 < abs(x - y)) ==> x = y"))),6,5,134;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SUBGOAL_THEN (parse_term "s = atn(&1)") (fun th -> ASM_MESON_TAC [th])),6,5,135;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ABBREV_TAC (parse_term "s = suminf(\\n. (-- &1) pow n / &(2 * n + 1))")),3,4;
  (\(n:num).
       (real_div:real->real->real)
       ((real_pow:real->num->real)
        ((real_neg:real->real) ((real_of_num:num->real)1))
       (n:num))
       ((real_of_num:num->real)(2 * (n:num) + 1))) sums
  (atn:real->real) ((real_of_num:num->real)1) [136]
    by MIZ3_HOL_BRANCHES [] 1 (ASSUME_TAC (MATCH_MP SUMMABLE_SUM SUMMABLE_LEIBNIZ)),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM ATN_1]),136;
|miz}));;

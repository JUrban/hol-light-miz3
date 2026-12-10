(* ========================================================================= *)
(* Binomial coefficients and the binomial theorem.                           *)
(* ========================================================================= *)

let binom = define
  `(!n. binom(n,0) = 1) /\
   (!k. binom(0,SUC(k)) = 0) /\
   (!n k. binom(SUC(n),SUC(k)) = binom(n,SUC(k)) + binom(n,k))`;;

let BINOM_0 = Miz3_inline.prove
 (`!n. binom(0,n) = if n = 0 then 1 else 0`,
  ("@binding:Library/binomial.ml:10:4:BINOM_0:0", {miz|!(n:num). (binom (0,n) = (if n = 0 then 1 else 0))
proof
  binom (0,0) = (if 0 = 0 then 1 else 0) [base] by REWRITE_TAC [binom; NOT_SUC];
  now [step]
    let n be num;
    assume binom (0,n) = (if n = 0 then 1 else 0) [hyp];
    thus binom (0,SUC n) = (if SUC n = 0 then 1 else 0) by REWRITE_TAC [binom; NOT_SUC], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let BINOM_LT = Miz3_inline.prove
 (`!n k. n < k ==> binom(n,k) = 0`,
  ("@binding:Library/binomial.ml:14:4:BINOM_LT:0", {miz|!(n:num) (k:num). (n < k ==> binom (n,k) = 0)
proof
  forall k. 0 < k ==> binom (0,k) = 0 [base]
  proof
    0 < 0 ==> binom (0,0) = 0 [base2] by REWRITE_TAC [binom; ARITH; LT_SUC; LT];
    now [step]
      let k be num;
      assume 0 < k ==> binom (0,k) = 0 [hyp];
      thus 0 < SUC k ==> binom (0,SUC k) = 0 by REWRITE_TAC [binom; ARITH; LT_SUC; LT], hyp;
    end;
  qed by INDUCT_TAC, base2, step;
  now [step2]
    let n be num;
    assume forall k. n < k ==> binom (n,k) = 0 [hyp2];
    thus forall k. SUC n < k ==> binom (SUC n,k) = 0
    proof
      SUC n < 0 ==> binom (SUC n,0) = 0 [base3] by REWRITE_TAC [binom; ARITH; LT_SUC; LT], hyp2;
      now [step3]
        let k be num;
        assume SUC n < k ==> binom (SUC n,k) = 0 [hyp3];
        thus SUC n < SUC k ==> binom (SUC n,SUC k) = 0 by (REWRITE_TAC [binom; ARITH; LT_SUC; LT] THEN ASM_SIMP_TAC [ARITH_RULE (parse_term "n < k ==> n < SUC(k)"); ARITH]), hyp2, hyp3;
      end;
    qed by INDUCT_TAC, base3, step3;
  end;
qed by INDUCT_TAC, base, step2;
|miz}));;

let BINOM_REFL = Miz3_inline.prove
 (`!n. binom(n,n) = 1`,
  ("@binding:Library/binomial.ml:19:4:BINOM_REFL:0", {miz|!(n:num). (binom (n,n) = 1)
proof
  binom (0,0) = 1 [base] by ASM_SIMP_TAC [binom; BINOM_LT; LT; ARITH];
  now [step]
    let n be num;
    assume binom (n,n) = 1 [hyp];
    thus binom (SUC n,SUC n) = 1 by ASM_SIMP_TAC [binom; BINOM_LT; LT; ARITH], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let BINOM_1 = Miz3_inline.prove
 (`!n. binom(n,1) = n`,
  ("@binding:Library/binomial.ml:23:4:BINOM_1:0", {miz|!(n:num). (binom (n,1) = n)
proof
  forall n. binom (n,SUC 0) = n [sufficient]
  proof
    binom (0,SUC 0) = 0 [base] by ASM_REWRITE_TAC [binom];
    now [step]
      let n be num;
      assume binom (n,SUC 0) = n [hyp];
      thus binom (SUC n,SUC 0) = SUC n by (ASM_REWRITE_TAC [binom] THEN ARITH_TAC), hyp;
    end;
  qed by INDUCT_TAC, base, step;
qed by REWRITE_TAC [num_CONV (parse_term "1")], sufficient;
|miz}));;

let BINOM_FACT = Miz3_inline.prove
 (`!n k. FACT n * FACT k * binom(n+k,k) = FACT(n + k)`,
  ("@binding:Library/binomial.ml:28:4:BINOM_FACT:0", {miz|!(n:num) (k:num).
    (FACT:num->num) (n:num) *
    (FACT:num->num) (k:num) *
    (binom:num#num->num) ((n:num) + (k:num),(k:num)) =
    (FACT:num->num) ((n:num) + (k:num)) [1]
proof
  !(k:num).
      (FACT:num->num) 0 *
      (FACT:num->num) (k:num) *
      (binom:num#num->num) (0 + (k:num),(k:num)) =
      (FACT:num->num) (0 + (k:num)) [2]
    by REWRITE_TAC [FACT; ADD_CLAUSES; MULT_CLAUSES; BINOM_REFL];
  !(n:num).
      (!(k:num).
           (FACT:num->num) (n:num) *
           (FACT:num->num) (k:num) *
           (binom:num#num->num) ((n:num) + (k:num),(k:num)) =
           (FACT:num->num) ((n:num) + (k:num)))
      ==> (!(k:num).
               (FACT:num->num) ((SUC:num->num) (n:num)) *
               (FACT:num->num) (k:num) *
               (binom:num#num->num)
               ((SUC:num->num) (n:num) + (k:num),(k:num)) =
               (FACT:num->num) ((SUC:num->num) (n:num) + (k:num))) [3]
  proof
    let n be num;
    assume !(k:num).
               (FACT:num->num) (n:num) *
               (FACT:num->num) (k:num) *
               (binom:num#num->num) ((n:num) + (k:num),(k:num)) =
               (FACT:num->num) ((n:num) + (k:num)) [4];
    ((n:num) * (FACT:num->num) (n:num) + (FACT:num->num) (n:num)) *
    (FACT:num->num) 0 *
    (binom:num#num->num) ((SUC:num->num) ((n:num) + 0),0) =
    ((n:num) + 0) * (FACT:num->num) ((n:num) + 0) +
    (FACT:num->num) ((n:num) + 0) [5]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ADD_CLAUSES; FACT; MULT_CLAUSES; binom]),4;
    !(k:num).
        ((n:num) * (FACT:num->num) (n:num) + (FACT:num->num) (n:num)) *
        (FACT:num->num) (k:num) *
        (binom:num#num->num)
        ((SUC:num->num) ((n:num) + (k:num)),(k:num)) =
        ((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
        (FACT:num->num) ((n:num) + (k:num))
        ==> ((n:num) * (FACT:num->num) (n:num) +
             (FACT:num->num) (n:num)) *
            (FACT:num->num) ((SUC:num->num) (k:num)) *
            (binom:num#num->num)
            ((SUC:num->num) ((n:num) + (SUC:num->num) (k:num)),
             (SUC:num->num) (k:num)) =
            ((n:num) + (SUC:num->num) (k:num)) *
            (FACT:num->num) ((n:num) + (SUC:num->num) (k:num)) +
            (FACT:num->num) ((n:num) + (SUC:num->num) (k:num)) [6]
    proof
      let k be num;
      assume ((n:num) * (FACT:num->num) (n:num) +
              (FACT:num->num) (n:num)) *
             (FACT:num->num) (k:num) *
             (binom:num#num->num)
             ((SUC:num->num) ((n:num) + (k:num)),(k:num)) =
             ((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
             (FACT:num->num) ((n:num) + (k:num)) [7];
      ((n:num) * (FACT:num->num) (n:num) + (FACT:num->num) (n:num)) *
      (FACT:num->num) (k:num) *
      (binom:num#num->num) ((SUC:num->num) ((n:num) + (k:num)),(k:num)) =
      ((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
      (FACT:num->num) ((n:num) + (k:num))
      ==> (FACT:num->num) (n:num) *
          ((SUC:num->num) (k:num) * (FACT:num->num) (k:num)) *
          ((binom:num#num->num)
           ((n:num) + (k:num),(SUC:num->num) (k:num)) +
           (binom:num#num->num) ((n:num) + (k:num),(k:num))) =
          (SUC:num->num) ((n:num) + (k:num)) *
          (FACT:num->num) ((n:num) + (k:num))
      ==> ((n:num) * (FACT:num->num) (n:num) + (FACT:num->num) (n:num)) *
          ((k:num) * (FACT:num->num) (k:num) + (FACT:num->num) (k:num)) *
          (((binom:num#num->num)
            ((n:num) + (k:num),(SUC:num->num) (k:num)) +
            (binom:num#num->num) ((n:num) + (k:num),(k:num))) +
           (binom:num#num->num)
           ((SUC:num->num) ((n:num) + (k:num)),(k:num))) =
          (((n:num) + (k:num)) *
           (((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
            (FACT:num->num) ((n:num) + (k:num))) +
           ((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
           (FACT:num->num) ((n:num) + (k:num))) +
          ((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
          (FACT:num->num) ((n:num) + (k:num)) [8] by CONV_TAC NUM_RING;
      ((n:num) * (FACT:num->num) (n:num) + (FACT:num->num) (n:num)) *
      (FACT:num->num) (k:num) *
      (binom:num#num->num) ((SUC:num->num) ((n:num) + (k:num)),(k:num)) =
      ((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
      (FACT:num->num) ((n:num) + (k:num))
      ==> (FACT:num->num) (n:num) *
          (FACT:num->num) ((SUC:num->num) (k:num)) *
          (binom:num#num->num)
          ((n:num) + (SUC:num->num) (k:num),(SUC:num->num) (k:num)) =
          (FACT:num->num) ((n:num) + (SUC:num->num) (k:num))
      ==> ((n:num) * (FACT:num->num) (n:num) + (FACT:num->num) (n:num)) *
          ((k:num) * (FACT:num->num) (k:num) + (FACT:num->num) (k:num)) *
          (((binom:num#num->num)
            ((n:num) + (k:num),(SUC:num->num) (k:num)) +
            (binom:num#num->num) ((n:num) + (k:num),(k:num))) +
           (binom:num#num->num)
           ((SUC:num->num) ((n:num) + (k:num)),(k:num))) =
          (((n:num) + (k:num)) *
           (((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
            (FACT:num->num) ((n:num) + (k:num))) +
           ((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
           (FACT:num->num) ((n:num) + (k:num))) +
          ((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
          (FACT:num->num) ((n:num) + (k:num)) [9]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ADD_CLAUSES; FACT; binom]),8;
      (FACT:num->num) (n:num) *
      (FACT:num->num) ((SUC:num->num) (k:num)) *
      (binom:num#num->num)
      ((n:num) + (SUC:num->num) (k:num),(SUC:num->num) (k:num)) =
      (FACT:num->num) ((n:num) + (SUC:num->num) (k:num))
      ==> ((n:num) * (FACT:num->num) (n:num) + (FACT:num->num) (n:num)) *
          ((k:num) * (FACT:num->num) (k:num) + (FACT:num->num) (k:num)) *
          (((binom:num#num->num)
            ((n:num) + (k:num),(SUC:num->num) (k:num)) +
            (binom:num#num->num) ((n:num) + (k:num),(k:num))) +
           (binom:num#num->num)
           ((SUC:num->num) ((n:num) + (k:num)),(k:num))) =
          (((n:num) + (k:num)) *
           (((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
            (FACT:num->num) ((n:num) + (k:num))) +
           ((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
           (FACT:num->num) ((n:num) + (k:num))) +
          ((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
          (FACT:num->num) ((n:num) + (k:num)) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),7,9;
      ((n:num) * (FACT:num->num) (n:num) + (FACT:num->num) (n:num)) *
      ((k:num) * (FACT:num->num) (k:num) + (FACT:num->num) (k:num)) *
      (((binom:num#num->num) ((n:num) + (k:num),(SUC:num->num) (k:num)) +
        (binom:num#num->num) ((n:num) + (k:num),(k:num))) +
       (binom:num#num->num)
       ((SUC:num->num) ((n:num) + (k:num)),(k:num))) =
      (((n:num) + (k:num)) *
       (((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
        (FACT:num->num) ((n:num) + (k:num))) +
       ((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
       (FACT:num->num) ((n:num) + (k:num))) +
      ((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
      (FACT:num->num) ((n:num) + (k:num)) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "SUC k")))),4,7,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ADD_CLAUSES; FACT; MULT_CLAUSES; binom]),4,7,11;
    !(k:num).
        ((n:num) * (FACT:num->num) (n:num) + (FACT:num->num) (n:num)) *
        (FACT:num->num) (k:num) *
        (binom:num#num->num)
        ((SUC:num->num) ((n:num) + (k:num)),(k:num)) =
        ((n:num) + (k:num)) * (FACT:num->num) ((n:num) + (k:num)) +
        (FACT:num->num) ((n:num) + (k:num)) [12]
      by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),4,5,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FACT; ADD_CLAUSES; MULT_CLAUSES; BINOM_REFL]),4,12;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let BINOM_EQ_0 = Miz3_inline.prove
 (`!n k. binom(n,k) = 0 <=> n < k`,
  ("@binding:Library/binomial.ml:35:4:BINOM_EQ_0:0", {miz|!(n:num) (k:num). (binom (n,k) = 0 <=> n < k)
proof
  let n k be num;
  binom (n,k) = 0 ==> n < k [forward]
  proof
    ~(n < k) ==> ~(binom (n,k) = 0) [sufficient]
    proof
      (exists d. n = k + d) ==> ~(binom (n,k) = 0) [sufficient2]
      proof
        (exists d. n = d + k) ==> ~(binom (n,k) = 0) [sufficient3]
        proof
          now [sufficient4]
            let d be num;
            thus ~(binom (d + k,k) = 0)
            proof
              now [sufficient5]
                assume binom (d + k,k) = 0 [hyp];
                thus false by (MP_TAC (SYM (SPECL [parse_term "d:num"; parse_term "k:num"] BINOM_FACT)) THEN ASM_REWRITE_TAC [GSYM LT_NZ; MULT_CLAUSES; FACT_LT]), hyp;
              end;
            qed by DISCH_TAC, sufficient5;
          end;
        qed by DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC), sufficient4;
      qed by ONCE_REWRITE_TAC [ADD_SYM], sufficient3;
    qed by REWRITE_TAC [NOT_LT; LE_EXISTS], sufficient2;
  qed by ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM], sufficient;
  n < k ==> binom (n,k) = 0 [backward] by MESON_TAC [BINOM_LT];
qed by EQ_TAC, forward, backward;
|miz}));;

let BINOM_PENULT = Miz3_inline.prove
 (`!n. binom(SUC n,n) = SUC n`,
  ("@binding:Library/binomial.ml:44:4:BINOM_PENULT:0", {miz|!(n:num). (binom (SUC n,n) = SUC n)
proof
  binom (SUC 0,0) = SUC 0 [base] by ASM_REWRITE_TAC [binom; ONE; BINOM_REFL];
  now [step]
    let n be num;
    assume binom (SUC n,n) = SUC n [hyp];
    thus binom (SUC (SUC n),SUC n) = SUC (SUC n)
    proof
      (binom (n,SUC n) + SUC 0) + SUC n = SUC (SUC n) [sufficient]
      proof
        binom (n,SUC n) = 0 [first] by REWRITE_TAC [BINOM_EQ_0; LT], hyp;
        (0 + SUC 0) + SUC n = SUC (SUC n) [second] by REWRITE_TAC [ADD; ADD_0; ADD_SUC; SUC_INJ], hyp;
      qed by SUBGOAL_THEN (parse_term "binom(n,SUC n) = 0") SUBST1_TAC, hyp, first, second;
    qed by ASM_REWRITE_TAC [binom; ONE; BINOM_REFL], hyp, sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let BINOM_GE_TOP = Miz3_inline.prove
 (`!m n. 1 <= m /\ m < n ==> n <= binom(n,m)`,
  ("@binding:Library/binomial.ml:50:4:BINOM_GE_TOP:0", {miz|!(m:num) (n:num). (1 <= m /\ m < n ==> n <= binom (n,m))
proof
  forall n. 1 <= 0 /\ 0 < n ==> n <= binom (n,0) [base]
  proof
    1 <= 0 /\ 0 < 0 ==> 0 <= binom (0,0) [base2] by (REWRITE_TAC [binom] THEN CONV_TAC NUM_REDUCE_CONV);
    now [step]
      let n be num;
      assume 1 <= 0 /\ 0 < n ==> n <= binom (n,0) [hyp];
      thus 1 <= 0 /\ 0 < SUC n ==> SUC n <= binom (SUC n,0) by (REWRITE_TAC [binom] THEN CONV_TAC NUM_REDUCE_CONV), hyp;
    end;
  qed by INDUCT_TAC, base2, step;
  now [step2]
    let m be num;
    assume forall n. 1 <= m /\ m < n ==> n <= binom (n,m) [hyp2];
    thus forall n. 1 <= SUC m /\ SUC m < n ==> n <= binom (n,SUC m)
    proof
      1 <= SUC m /\ SUC m < 0 ==> 0 <= binom (0,SUC m) [base3] by (REWRITE_TAC [binom] THEN CONV_TAC NUM_REDUCE_CONV), hyp2;
      now [step3]
        let n be num;
        assume 1 <= SUC m /\ SUC m < n ==> n <= binom (n,SUC m) [hyp3];
        thus 1 <= SUC m /\ SUC m < SUC n ==> SUC n <= binom (SUC n,SUC m)
        proof
          1 <= SUC m /\ SUC m < SUC n ==> SUC n <= binom (n,SUC m) + binom (n,m) [sufficient]
          proof
            assume 1 <= SUC m /\ SUC m < SUC n [hyp4];
            1 <= SUC m [part] by MESON_TAC, hyp4;
            SUC m < SUC n [part2] by MESON_TAC, hyp4;
            cases;
            suppose m = 0 [case_hyp];
            qed by (ASM_SIMP_TAC [BINOM_1; ARITH_SUC; binom] THEN REWRITE_TAC [ADD1; LE_REFL]), hyp2, hyp3, part, part2, case_hyp;
            suppose ~(m = 0) [case_hyp2];
              n + 1 <= binom (n,m + 1) + binom (n,m) [sufficient2]
              proof
                (1 <= m /\ m < n ==> n <= binom (n,m))
                ==> n + 1 <= binom (n,m + 1) + binom (n,m) [sufficient3]
                proof
                  1 <= m /\ m < n [first] by ASM_ARITH_TAC, hyp3, part, part2, case_hyp2;
                  n <= binom (n,m) ==> n + 1 <= binom (n,m + 1) + binom (n,m) [second]
                  proof
                    ~(binom (n,m + 1) = 0) [sufficient4] by (REWRITE_TAC [BINOM_EQ_0] THEN ASM_ARITH_TAC), hyp3, part, part2, case_hyp2;
                  qed by MATCH_MP_TAC
                    (ARITH_RULE (parse_term "~(c = 0) ==> n <= b ==> n + 1 <= c + b")), hyp3, part, part2, case_hyp2, sufficient4;
                qed by ANTS_TAC, hyp3, part, part2, case_hyp2, first, second;
              qed by FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "n:num"))), hyp2, hyp3, part, part2, case_hyp2, sufficient3;
            qed by REWRITE_TAC [ADD1; LE_REFL], sufficient2;
          end;
        qed by REWRITE_TAC [binom], sufficient;
      end;
    qed by INDUCT_TAC, base3, step3;
  end;
qed by INDUCT_TAC, base, step2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* More potentially useful lemmas.                                           *)
(* ------------------------------------------------------------------------- *)

let BINOM_TOP_STEP = Miz3_inline.prove
 (`!n k. ((n + 1) - k) * binom(n + 1,k) = (n + 1) * binom(n,k)`,
  ("@binding:Library/binomial.ml:64:4:BINOM_TOP_STEP:0", {miz|!(n:num) (k:num).
    (((n:num) + 1) - (k:num)) *
    (binom:num#num->num) ((n:num) + 1,(k:num)) =
    ((n:num) + 1) * (binom:num#num->num) ((n:num),(k:num)) [1]
proof
  let n k be num;
  (n:num) < (k:num)
  ==> (((n:num) + 1) - (k:num)) *
      (binom:num#num->num) ((n:num) + 1,(k:num)) =
      ((n:num) + 1) * (binom:num#num->num) ((n:num),(k:num)) [2]
  proof
    assume (n:num) < (k:num) [3];
    (n:num) + 1 = (k:num)
    ==> (((n:num) + 1) - (k:num)) *
        (binom:num#num->num) ((n:num) + 1,(k:num)) =
        ((n:num) + 1) * (binom:num#num->num) ((n:num),(k:num)) [4]
    proof
      assume (n:num) + 1 = (k:num) [5];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [BINOM_LT; SUB_REFL; MULT_CLAUSES]),3,5;
    (n:num) + 1 < (k:num)
    ==> (((n:num) + 1) - (k:num)) *
        (binom:num#num->num) ((n:num) + 1,(k:num)) =
        ((n:num) + 1) * (binom:num#num->num) ((n:num),(k:num)) [6]
    proof
      assume (n:num) + 1 < (k:num) [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [BINOM_LT; SUB_REFL; MULT_CLAUSES]),3,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (FIRST_ASSUM
  ((o) DISJ_CASES_TAC
     (MATCH_MP (ARITH_RULE (parse_term "n < k ==> n + 1 = k \\/ n + 1 < k"))))),3,4,6;
  ~((n:num) < (k:num))
  ==> (((n:num) + 1) - (k:num)) *
      (binom:num#num->num) ((n:num) + 1,(k:num)) =
      ((n:num) + 1) * (binom:num#num->num) ((n:num),(k:num)) [8]
  proof
    assume ~((n:num) < (k:num)) [9];
    !(d:num).
        ((((k:num) + (d:num)) + 1) - (k:num)) *
        (binom:num#num->num) (((k:num) + (d:num)) + 1,(k:num)) =
        (((k:num) + (d:num)) + 1) *
        (binom:num#num->num) ((k:num) + (d:num),(k:num)) [10]
    proof
      let d be num;
      ~((FACT:num->num) (k:num) = 0)
      ==> ~((FACT:num->num) (d:num) = 0)
      ==> (FACT:num->num) (d:num) *
          (FACT:num->num) (k:num) *
          (binom:num#num->num) ((d:num) + (k:num),(k:num)) =
          (FACT:num->num) ((d:num) + (k:num))
      ==> ((SUC:num->num) (d:num) * (FACT:num->num) (d:num)) *
          (FACT:num->num) (k:num) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(k:num)) =
          (SUC:num->num) ((d:num) + (k:num)) *
          (FACT:num->num) ((d:num) + (k:num))
      ==> (SUC:num->num) (d:num) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(k:num)) =
          (SUC:num->num) ((d:num) + (k:num)) *
          (binom:num#num->num) ((d:num) + (k:num),(k:num)) [11]
        by CONV_TAC NUM_RING;
      0 < (FACT:num->num) (k:num)
      ==> 0 < (FACT:num->num) (d:num)
      ==> (FACT:num->num) (d:num) *
          (FACT:num->num) (k:num) *
          (binom:num#num->num) ((d:num) + (k:num),(k:num)) =
          (FACT:num->num) ((d:num) + (k:num))
      ==> ((SUC:num->num) (d:num) * (FACT:num->num) (d:num)) *
          (FACT:num->num) (k:num) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(k:num)) =
          (SUC:num->num) ((d:num) + (k:num)) *
          (FACT:num->num) ((d:num) + (k:num))
      ==> (SUC:num->num) (d:num) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(k:num)) =
          (SUC:num->num) ((d:num) + (k:num)) *
          (binom:num#num->num) ((d:num) + (k:num),(k:num)) [12]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LT_NZ]),11;
      (FACT:num->num) (d:num) *
      (FACT:num->num) (k:num) *
      (binom:num#num->num) ((d:num) + (k:num),(k:num)) =
      (FACT:num->num) ((d:num) + (k:num))
      ==> ((SUC:num->num) (d:num) * (FACT:num->num) (d:num)) *
          (FACT:num->num) (k:num) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(k:num)) =
          (SUC:num->num) ((d:num) + (k:num)) *
          (FACT:num->num) ((d:num) + (k:num))
      ==> (SUC:num->num) (d:num) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(k:num)) =
          (SUC:num->num) ((d:num) + (k:num)) *
          (binom:num#num->num) ((d:num) + (k:num),(k:num)) [13] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY (fun t -> MP_TAC (SPEC t FACT_LT))
  [parse_term "d:num"; parse_term "k:num"]),12;
      (FACT:num->num) (d:num) *
      (FACT:num->num) (k:num) *
      (binom:num#num->num) ((d:num) + (k:num),(k:num)) =
      (FACT:num->num) ((d:num) + (k:num))
      ==> (FACT:num->num) ((d:num) + 1) *
          (FACT:num->num) (k:num) *
          (binom:num#num->num) (((d:num) + 1) + (k:num),(k:num)) =
          (FACT:num->num) (((d:num) + 1) + (k:num))
      ==> ((d:num) + 1) *
          (binom:num#num->num) ((k:num) + (d:num) + 1,(k:num)) =
          ((k:num) + (d:num) + 1) *
          (binom:num#num->num) ((k:num) + (d:num),(k:num)) [14]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM ADD1; ADD_CLAUSES; FACT; ADD_AC]),13;
      (FACT:num->num) ((d:num) + 1) *
      (FACT:num->num) (k:num) *
      (binom:num#num->num) (((d:num) + 1) + (k:num),(k:num)) =
      (FACT:num->num) (((d:num) + 1) + (k:num))
      ==> ((d:num) + 1) *
          (binom:num#num->num) ((k:num) + (d:num) + 1,(k:num)) =
          ((k:num) + (d:num) + 1) *
          (binom:num#num->num) ((k:num) + (d:num),(k:num)) [15]
        by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPECL [parse_term "d:num"; parse_term "k:num"] BINOM_FACT)),14;
      ((d:num) + 1) *
      (binom:num#num->num) ((k:num) + (d:num) + 1,(k:num)) =
      ((k:num) + (d:num) + 1) *
      (binom:num#num->num) ((k:num) + (d:num),(k:num)) [16]
        by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPECL [parse_term "d + 1"; parse_term "k:num"] BINOM_FACT)),15;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM ADD_ASSOC; ADD_SUB; ADD_SUB2]),16;
    (?(d:num). (n:num) = (k:num) + (d:num))
    ==> (((n:num) + 1) - (k:num)) *
        (binom:num#num->num) ((n:num) + 1,(k:num)) =
        ((n:num) + 1) * (binom:num#num->num) ((n:num),(k:num)) [17]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)),10;
    (((n:num) + 1) - (k:num)) *
    (binom:num#num->num) ((n:num) + 1,(k:num)) =
    ((n:num) + 1) * (binom:num#num->num) ((n:num),(k:num)) [18]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM ((o) MP_TAC (REWRITE_RULE [NOT_LT; LE_EXISTS]))),9,17;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),9,18;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n < k:num")),2,8;
|miz}));;

let BINOM_BOTTOM_STEP = Miz3_inline.prove
 (`!n k. (k + 1) * binom(n,k + 1) = (n - k) * binom(n,k)`,
  ("@binding:Library/binomial.ml:80:4:BINOM_BOTTOM_STEP:0", {miz|!(n:num) (k:num).
    ((k:num) + 1) * (binom:num#num->num) ((n:num),(k:num) + 1) =
    ((n:num) - (k:num)) * (binom:num#num->num) ((n:num),(k:num)) [1]
proof
  let n k be num;
  (n:num) < (k:num) + 1
  ==> ((k:num) + 1) * (binom:num#num->num) ((n:num),(k:num) + 1) =
      ((n:num) - (k:num)) * (binom:num#num->num) ((n:num),(k:num)) [2]
  proof
    assume (n:num) < (k:num) + 1 [3];
    (n:num) = (k:num)
    ==> ((k:num) + 1) * (binom:num#num->num) ((n:num),(k:num) + 1) =
        ((n:num) - (k:num)) * (binom:num#num->num) ((n:num),(k:num)) [4]
    proof
      assume (n:num) = (k:num) [5];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [BINOM_LT; SUB_REFL; MULT_CLAUSES]),3,5;
    (n:num) < (k:num)
    ==> ((k:num) + 1) * (binom:num#num->num) ((n:num),(k:num) + 1) =
        ((n:num) - (k:num)) * (binom:num#num->num) ((n:num),(k:num)) [6]
    proof
      assume (n:num) < (k:num) [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [BINOM_LT; SUB_REFL; MULT_CLAUSES]),3,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (FIRST_ASSUM
  ((o) DISJ_CASES_TAC
     (MATCH_MP (ARITH_RULE (parse_term "n < k + 1 ==> n = k \\/ n < k"))))),3,4,6;
  ~((n:num) < (k:num) + 1)
  ==> ((k:num) + 1) * (binom:num#num->num) ((n:num),(k:num) + 1) =
      ((n:num) - (k:num)) * (binom:num#num->num) ((n:num),(k:num)) [8]
  proof
    assume ~((n:num) < (k:num) + 1) [9];
    !(d:num).
        ((k:num) + 1) *
        (binom:num#num->num) (((k:num) + 1) + (d:num),(k:num) + 1) =
        ((((k:num) + 1) + (d:num)) - (k:num)) *
        (binom:num#num->num) (((k:num) + 1) + (d:num),(k:num)) [10]
    proof
      let d be num;
      ~((FACT:num->num) (k:num) = 0)
      ==> ~((FACT:num->num) (d:num) = 0)
      ==> (FACT:num->num) (d:num) *
          ((SUC:num->num) (k:num) * (FACT:num->num) (k:num)) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(SUC:num->num) (k:num)) =
          (SUC:num->num) ((d:num) + (k:num)) *
          (FACT:num->num) ((d:num) + (k:num))
      ==> ((SUC:num->num) (d:num) * (FACT:num->num) (d:num)) *
          (FACT:num->num) (k:num) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(k:num)) =
          (SUC:num->num) ((d:num) + (k:num)) *
          (FACT:num->num) ((d:num) + (k:num))
      ==> (SUC:num->num) (k:num) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(SUC:num->num) (k:num)) =
          (SUC:num->num) (d:num) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(k:num)) [11]
        by CONV_TAC NUM_RING;
      0 < (FACT:num->num) (k:num)
      ==> 0 < (FACT:num->num) (d:num)
      ==> (FACT:num->num) (d:num) *
          ((SUC:num->num) (k:num) * (FACT:num->num) (k:num)) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(SUC:num->num) (k:num)) =
          (SUC:num->num) ((d:num) + (k:num)) *
          (FACT:num->num) ((d:num) + (k:num))
      ==> ((SUC:num->num) (d:num) * (FACT:num->num) (d:num)) *
          (FACT:num->num) (k:num) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(k:num)) =
          (SUC:num->num) ((d:num) + (k:num)) *
          (FACT:num->num) ((d:num) + (k:num))
      ==> (SUC:num->num) (k:num) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(SUC:num->num) (k:num)) =
          (SUC:num->num) (d:num) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(k:num)) [12]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LT_NZ]),11;
      (FACT:num->num) (d:num) *
      ((SUC:num->num) (k:num) * (FACT:num->num) (k:num)) *
      (binom:num#num->num)
      ((SUC:num->num) ((d:num) + (k:num)),(SUC:num->num) (k:num)) =
      (SUC:num->num) ((d:num) + (k:num)) *
      (FACT:num->num) ((d:num) + (k:num))
      ==> ((SUC:num->num) (d:num) * (FACT:num->num) (d:num)) *
          (FACT:num->num) (k:num) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(k:num)) =
          (SUC:num->num) ((d:num) + (k:num)) *
          (FACT:num->num) ((d:num) + (k:num))
      ==> (SUC:num->num) (k:num) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(SUC:num->num) (k:num)) =
          (SUC:num->num) (d:num) *
          (binom:num#num->num)
          ((SUC:num->num) ((d:num) + (k:num)),(k:num)) [13] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY (fun t -> MP_TAC (SPEC t FACT_LT))
  [parse_term "d:num"; parse_term "k:num"]),12;
      (FACT:num->num) (d:num) *
      (FACT:num->num) ((k:num) + 1) *
      (binom:num#num->num) ((d:num) + (k:num) + 1,(k:num) + 1) =
      (FACT:num->num) ((d:num) + (k:num) + 1)
      ==> (FACT:num->num) ((d:num) + 1) *
          (FACT:num->num) (k:num) *
          (binom:num#num->num) (((d:num) + 1) + (k:num),(k:num)) =
          (FACT:num->num) (((d:num) + 1) + (k:num))
      ==> ((k:num) + 1) *
          (binom:num#num->num) ((k:num) + 1 + (d:num),(k:num) + 1) =
          (1 + (d:num)) *
          (binom:num#num->num) ((k:num) + 1 + (d:num),(k:num)) [14]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM ADD1; ADD_CLAUSES; FACT; ADD_AC]),13;
      (FACT:num->num) ((d:num) + 1) *
      (FACT:num->num) (k:num) *
      (binom:num#num->num) (((d:num) + 1) + (k:num),(k:num)) =
      (FACT:num->num) (((d:num) + 1) + (k:num))
      ==> ((k:num) + 1) *
          (binom:num#num->num) ((k:num) + 1 + (d:num),(k:num) + 1) =
          (1 + (d:num)) *
          (binom:num#num->num) ((k:num) + 1 + (d:num),(k:num)) [15]
        by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPECL [parse_term "d:num"; parse_term "k + 1"] BINOM_FACT)),14;
      ((k:num) + 1) *
      (binom:num#num->num) ((k:num) + 1 + (d:num),(k:num) + 1) =
      (1 + (d:num)) *
      (binom:num#num->num) ((k:num) + 1 + (d:num),(k:num)) [16]
        by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPECL [parse_term "d + 1"; parse_term "k:num"] BINOM_FACT)),15;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM ADD_ASSOC; ADD_SUB; ADD_SUB2]),16;
    (?(d:num). (n:num) = ((k:num) + 1) + (d:num))
    ==> ((k:num) + 1) * (binom:num#num->num) ((n:num),(k:num) + 1) =
        ((n:num) - (k:num)) * (binom:num#num->num) ((n:num),(k:num)) [17]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)),10;
    ((k:num) + 1) * (binom:num#num->num) ((n:num),(k:num) + 1) =
    ((n:num) - (k:num)) * (binom:num#num->num) ((n:num),(k:num)) [18]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM ((o) MP_TAC (REWRITE_RULE [NOT_LT; LE_EXISTS]))),9,17;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),9,18;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n < k + 1")),2,8;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The "number of combinations", number of size-m subsets of a size-n set.   *)
(* ------------------------------------------------------------------------- *)

let HAS_SIZE_RESTRICTED_POWERSET = Miz3_inline.prove
 (`!n m s:A->bool.
        s HAS_SIZE n ==> {t | t SUBSET s /\ t HAS_SIZE m} HAS_SIZE binom(n,m)`,
  ("@binding:Library/binomial.ml:100:4:HAS_SIZE_RESTRICTED_POWERSET:0", {miz|!(n:num) (m:num) (s:A->bool).
    (s:A->bool) HAS_SIZE (n:num)
    ==> {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                       (t:A->bool) HAS_SIZE (m:num)} HAS_SIZE
        (binom:num#num->num) ((n:num),(m:num)) [1]
proof
  !(m:num) (s:A->bool).
      (s:A->bool) HAS_SIZE (m:num)
      ==> {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                         (t:A->bool) HAS_SIZE 0} HAS_SIZE
          1 [2]
  proof
    let m be num;
    let s be A->bool;
    assume (s:A->bool) HAS_SIZE (m:num) [3];
    !(x:A->bool).
        ((x:A->bool) SUBSET (s:A->bool) /\ (x:A->bool) = {}) =
        (!(x':A). ~((x':A) IN (x:A->bool))) [4]
      by MIZ3_HOL_CONTEXT [""] (SET_TAC []),3;
    !(x:A->bool).
        ((x:A->bool) SUBSET (s:A->bool) /\ (x:A->bool) HAS_SIZE 0) =
        (!(x':A). ((x':A) IN (x:A->bool)) = ((x':A) IN {})) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_IN_EMPTY; HAS_SIZE_0]),3,4;
    {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                   (t:A->bool) HAS_SIZE 0} =
    {{}} [6]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [EXTENSION; IN_SING; IN_ELIM_THM]),3,5;
    ?(a:A->bool).
        {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                       (t:A->bool) HAS_SIZE 0} =
        {(a:A->bool)} [7]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "{}:A->bool")),3,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC HAS_SIZE_CONV),3,7;
  !(k:num) (s:A->bool).
      (s:A->bool) = {}
      ==> {(t:A->bool) | (t:A->bool) = {} /\
                         ~((t:A->bool) = {}) /\
                         (!(a:A).
                              (a:A) IN (t:A->bool)
                              ==> (t:A->bool) DELETE (a:A) HAS_SIZE
                                  (k:num))} =
          {} [8] by SET_TAC [];
  !(k:num) (s:A->bool).
      (s:A->bool) HAS_SIZE 0
      ==> {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                         (t:A->bool) HAS_SIZE (SUC:num->num) (k:num)} HAS_SIZE
          0 [9]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [HAS_SIZE_0; SUBSET_EMPTY; HAS_SIZE_SUC]),8;
  (((!) :(num->bool)->bool)
   (\(n :num).
    (((!) :(num->bool)->bool)
     (\(m :num).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((!) :((A->bool)->bool)->bool)
           (\(s :A->bool).
            ((((==>) :bool->bool->bool)
              ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
               (n :num)))
             ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
               ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                (\(v :A->bool).
                 (((?) :((A->bool)->bool)->bool)
                  (\(t :A->bool).
                   ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                      (v :A->bool))
                     ((((/\) :bool->bool->bool)
                       ((((SUBSET) :(A->bool)->(A->bool)->bool)
                         (t :A->bool)) (s :A->bool)))
                      ((((HAS_SIZE) :(A->bool)->num->bool)
                        (t :A->bool)) ((SUC :num->num) (m :num)))))
                    (t :A->bool)))))))
              ((binom :num#num->num)
               ((((,) :num->num->num#num) (n :num))
                ((SUC :num->num) (m :num)))))))))
         (((!) :((A->bool)->bool)->bool)
          (\(s :A->bool).
           ((((==>) :bool->bool->bool)
             ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
              (n :num)))
            ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
              ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
               (\(v :A->bool).
                (((?) :((A->bool)->bool)->bool)
                 (\(t :A->bool).
                  ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                     (v :A->bool))
                    ((((/\) :bool->bool->bool)
                      ((((SUBSET) :(A->bool)->(A->bool)->bool)
                        (t :A->bool)) (s :A->bool)))
                     ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
                      (m :num)))) (t :A->bool)))))))
             ((binom :num#num->num)
              ((((,) :num->num->num#num) (n :num)) (m :num)))))))))
       (((!) :((A->bool)->bool)->bool)
        (\(s :A->bool).
         ((((==>) :bool->bool->bool)
           ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
            ((SUC :num->num) (n :num))))
          ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :((A->bool)->bool)->bool)
               (\(t :A->bool).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                   (v :A->bool))
                  ((((/\) :bool->bool->bool)
                    ((((SUBSET) :(A->bool)->(A->bool)->bool)
                      (t :A->bool)) (s :A->bool)))
                   ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
                    ((SUC :num->num) (m :num))))) (t :A->bool)))))))
           ((((+) :num->num->num)
             ((binom :num#num->num)
              ((((,) :num->num->num#num) (n :num))
               ((SUC :num->num) (m :num)))))
            ((binom :num#num->num)
             ((((,) :num->num->num#num) (n :num)) (m :num))))))))))))) [10]
  proof
    let n m be num;
    ((((==>) :bool->bool->bool)
      (((!) :((A->bool)->bool)->bool)
       (\(s :A->bool).
        ((((==>) :bool->bool->bool)
          ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool)) (n :num)))
         ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
           ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
            (\(v :A->bool).
             (((?) :((A->bool)->bool)->bool)
              (\(t :A->bool).
               ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                  (v :A->bool))
                 ((((/\) :bool->bool->bool)
                   ((((SUBSET) :(A->bool)->(A->bool)->bool)
                     (t :A->bool)) (s :A->bool)))
                  ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
                   (m :num)))) (t :A->bool)))))))
          ((binom :num#num->num)
           ((((,) :num->num->num#num) (n :num)) (m :num))))))))
     ((((==>) :bool->bool->bool)
       (((!) :((A->bool)->bool)->bool)
        (\(s :A->bool).
         ((((==>) :bool->bool->bool)
           ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool)) (n :num)))
          ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :((A->bool)->bool)->bool)
               (\(t :A->bool).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                   (v :A->bool))
                  ((((/\) :bool->bool->bool)
                    ((((SUBSET) :(A->bool)->(A->bool)->bool)
                      (t :A->bool)) (s :A->bool)))
                   ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
                    ((SUC :num->num) (m :num))))) (t :A->bool)))))))
           ((binom :num#num->num)
            ((((,) :num->num->num#num) (n :num))
             ((SUC :num->num) (m :num)))))))))
      (((!) :((A->bool)->bool)->bool)
       (\(s :A->bool).
        ((((==>) :bool->bool->bool)
          ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
           ((SUC :num->num) (n :num))))
         ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
           ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
            (\(v :A->bool).
             (((?) :((A->bool)->bool)->bool)
              (\(t :A->bool).
               ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                  (v :A->bool))
                 ((((/\) :bool->bool->bool)
                   ((((SUBSET) :(A->bool)->(A->bool)->bool)
                     (t :A->bool)) (s :A->bool)))
                  ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
                   ((SUC :num->num) (m :num))))) (t :A->bool)))))))
          ((((+) :num->num->num)
            ((binom :num#num->num)
             ((((,) :num->num->num#num) (n :num))
              ((SUC :num->num) (m :num)))))
           ((binom :num#num->num)
            ((((,) :num->num->num#num) (n :num)) (m :num)))))))))) [11]
    proof
      assume !(s:A->bool).
                 (s:A->bool) HAS_SIZE (n:num)
                 ==> {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                                    (t:A->bool) HAS_SIZE (m:num)} HAS_SIZE
                     (binom:num#num->num) ((n:num),(m:num)) [12];
      assume !(s:A->bool).
                 (s:A->bool) HAS_SIZE (n:num)
                 ==> {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                                    (t:A->bool) HAS_SIZE
                                    (SUC:num->num) (m:num)} HAS_SIZE
                     (binom:num#num->num)
                     ((n:num),(SUC:num->num) (m:num)) [13];
      !(s:A->bool).
          (s:A->bool) HAS_SIZE (SUC:num->num) (n:num)
          ==> {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                             (t:A->bool) HAS_SIZE
                             (SUC:num->num) (m:num)} HAS_SIZE
              (binom:num#num->num) ((n:num),(SUC:num->num) (m:num)) +
              (binom:num#num->num) ((n:num),(m:num)) [14]
      proof
        let s be A->bool;
        !(a:A) (t:A->bool).
            (t:A->bool) HAS_SIZE (n:num) /\
            ~((a:A) IN (t:A->bool)) /\
            (s:A->bool) = (a:A) INSERT (t:A->bool)
            ==> {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                               (t:A->bool) HAS_SIZE
                               (SUC:num->num) (m:num)} HAS_SIZE
                (binom:num#num->num) ((n:num),(SUC:num->num) (m:num)) +
                (binom:num#num->num) ((n:num),(m:num)) [15]
        proof
          let a be A;
          let t be A->bool;
          (s:A->bool) = (a:A) INSERT (t:A->bool)
          ==> ~((a:A) IN (t:A->bool))
          ==> (t:A->bool) HAS_SIZE (n:num)
          ==> {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                             (t:A->bool) HAS_SIZE
                             (SUC:num->num) (m:num)} HAS_SIZE
              (binom:num#num->num) ((n:num),(SUC:num->num) (m:num)) +
              (binom:num#num->num) ((n:num),(m:num)) [16]
          proof
            assume (s:A->bool) = (a:A) INSERT (t:A->bool) [17];
            assume ~((a:A) IN (t:A->bool)) [18];
            assume (t:A->bool) HAS_SIZE (n:num) [19];
            ((((==>) :bool->bool->bool)
              (((~) :bool->bool)
               ((((IN) :A->(A->bool)->bool) (a :A)) (t :A->bool))))
             (((!) :((A->bool)->bool)->bool)
              (\(x :A->bool).
               (((!) :((A->bool)->bool)->bool)
                (\(y :A->bool).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                       (x :A->bool))
                      ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                       (\(v :A->bool).
                        (((?) :((A->bool)->bool)->bool)
                         (\(t' :A->bool).
                          ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                             (v :A->bool))
                            ((((/\) :bool->bool->bool)
                              ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                (t' :A->bool)) (t :A->bool)))
                             ((((HAS_SIZE) :(A->bool)->num->bool)
                               (t' :A->bool)) (m :num))))
                           (t' :A->bool))))))))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                        (y :A->bool))
                       ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                        (\(v :A->bool).
                         (((?) :((A->bool)->bool)->bool)
                          (\(t' :A->bool).
                           ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                              (v :A->bool))
                             ((((/\) :bool->bool->bool)
                               ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                 (t' :A->bool)) (t :A->bool)))
                              ((((HAS_SIZE) :(A->bool)->num->bool)
                                (t' :A->bool)) (m :num))))
                            (t' :A->bool))))))))
                     ((((=) :(A->bool)->(A->bool)->bool)
                       ((((INSERT) :A->(A->bool)->A->bool) (a :A))
                        (x :A->bool)))
                      ((((INSERT) :A->(A->bool)->A->bool) (a :A))
                       (y :A->bool))))))
                  ((((=) :(A->bool)->(A->bool)->bool) (x :A->bool))
                   (y :A->bool)))))))) [20]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (SET_TAC []),13,12,19;
            (((!) :((A->bool)->bool)->bool)
             (\(x :A->bool).
              (((!) :((A->bool)->bool)->bool)
               (\(y :A->bool).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                      (x :A->bool))
                     ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                      (\(v :A->bool).
                       (((?) :((A->bool)->bool)->bool)
                        (\(t' :A->bool).
                         ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                            (v :A->bool))
                           ((((/\) :bool->bool->bool)
                             ((((SUBSET) :(A->bool)->(A->bool)->bool)
                               (t' :A->bool)) (t :A->bool)))
                            ((((HAS_SIZE) :(A->bool)->num->bool)
                              (t' :A->bool)) (m :num)))) (t' :A->bool))))))))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                       (y :A->bool))
                      ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                       (\(v :A->bool).
                        (((?) :((A->bool)->bool)->bool)
                         (\(t' :A->bool).
                          ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                             (v :A->bool))
                            ((((/\) :bool->bool->bool)
                              ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                (t' :A->bool)) (t :A->bool)))
                             ((((HAS_SIZE) :(A->bool)->num->bool)
                               (t' :A->bool)) (m :num))))
                           (t' :A->bool))))))))
                    ((((=) :(A->bool)->(A->bool)->bool)
                      ((((INSERT) :A->(A->bool)->A->bool) (a :A))
                       (x :A->bool)))
                     ((((INSERT) :A->(A->bool)->A->bool) (a :A))
                      (y :A->bool))))))
                 ((((=) :(A->bool)->(A->bool)->bool) (x :A->bool))
                  (y :A->bool))))))) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(a:A IN t)")),13,12,19,18,20;
            ((((/\) :bool->bool->bool)
              (((!) :((A->bool)->bool)->bool)
               (\(x :A->bool).
                (((!) :((A->bool)->bool)->bool)
                 (\(y :A->bool).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                        (x :A->bool))
                       ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                        (\(v :A->bool).
                         (((?) :((A->bool)->bool)->bool)
                          (\(t' :A->bool).
                           ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                              (v :A->bool))
                             ((((/\) :bool->bool->bool)
                               ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                 (t' :A->bool)) (t :A->bool)))
                              ((((HAS_SIZE) :(A->bool)->num->bool)
                                (t' :A->bool)) (m :num))))
                            (t' :A->bool))))))))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                         (y :A->bool))
                        ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                         (\(v :A->bool).
                          (((?) :((A->bool)->bool)->bool)
                           (\(t' :A->bool).
                            ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                               (v :A->bool))
                              ((((/\) :bool->bool->bool)
                                ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                  (t' :A->bool)) (t :A->bool)))
                               ((((HAS_SIZE) :(A->bool)->num->bool)
                                 (t' :A->bool)) (m :num))))
                             (t' :A->bool))))))))
                      ((((=) :(A->bool)->(A->bool)->bool)
                        ((\(t' :A->bool).
                          ((((INSERT) :A->(A->bool)->A->bool) (a :A))
                           (t' :A->bool))) (x :A->bool)))
                       ((\(t' :A->bool).
                         ((((INSERT) :A->(A->bool)->A->bool) (a :A))
                          (t' :A->bool))) (y :A->bool))))))
                   ((((=) :(A->bool)->(A->bool)->bool) (x :A->bool))
                    (y :A->bool))))))))
             ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
               ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                (\(v :A->bool).
                 (((?) :((A->bool)->bool)->bool)
                  (\(t' :A->bool).
                   ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                      (v :A->bool))
                     ((((/\) :bool->bool->bool)
                       ((((SUBSET) :(A->bool)->(A->bool)->bool)
                         (t' :A->bool)) (t :A->bool)))
                      ((((HAS_SIZE) :(A->bool)->num->bool)
                        (t' :A->bool)) (m :num)))) (t' :A->bool)))))))
              ((binom :num#num->num)
               ((((,) :num->num->num#num) (n :num)) (m :num))))) [22]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [])),13,12,19,18,21;
            (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
            (\(t':A->bool). (a:A) INSERT (t':A->bool))
            {(t':A->bool) | (t':A->bool) SUBSET (t:A->bool) /\
                            (t':A->bool) HAS_SIZE (m:num)} HAS_SIZE
            (binom:num#num->num) ((n:num),(m:num)) [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_IMAGE_INJ),13,12,19,18,22;
            ~((a:A) IN (t:A->bool))
            ==> (!(x:A->bool).
                     ~(((x:A->bool) SUBSET (t:A->bool) /\
                        ~((x:A->bool) = {}) /\
                        (!(a:A).
                             (a:A) IN (x:A->bool)
                             ==> (x:A->bool) DELETE (a:A) HAS_SIZE
                                 (m:num))) /\
                       (?(x':A->bool).
                            (x:A->bool) = (a:A) INSERT (x':A->bool) /\
                            (x':A->bool) SUBSET (t:A->bool) /\
                            (x':A->bool) HAS_SIZE (m:num)))) [24]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (SET_TAC []),13,12,19;
            !(x:A->bool).
                ~(((x:A->bool) SUBSET (t:A->bool) /\
                   ~((x:A->bool) = {}) /\
                   (!(a:A).
                        (a:A) IN (x:A->bool)
                        ==> (x:A->bool) DELETE (a:A) HAS_SIZE (m:num))) /\
                  (?(x':A->bool).
                       (x:A->bool) = (a:A) INSERT (x':A->bool) /\
                       (x':A->bool) SUBSET (t:A->bool) /\
                       (x':A->bool) HAS_SIZE (m:num))) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(a:A IN t)")),13,12,19,18,24;
            !(x:A->bool).
                ~((x:A->bool) IN
                  {(t':A->bool) | (t':A->bool) SUBSET (t:A->bool) /\
                                  (t':A->bool) HAS_SIZE
                                  (SUC:num->num) (m:num)} /\
                  (x:A->bool) IN
                  (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                  (\(t':A->bool). (a:A) INSERT (t':A->bool))
                  {(t':A->bool) | (t':A->bool) SUBSET (t:A->bool) /\
                                  (t':A->bool) HAS_SIZE (m:num)}) [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE; IN_ELIM_THM; HAS_SIZE_SUC]),13,12,19,18,25;
            (DISJOINT:((A->bool)->bool)->((A->bool)->bool)->bool)
            {(t':A->bool) | (t':A->bool) SUBSET (t:A->bool) /\
                            (t':A->bool) HAS_SIZE
                            (SUC:num->num) (m:num)}
            ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
             (\(t':A->bool). (a:A) INSERT (t':A->bool))
            {(t':A->bool) | (t':A->bool) SUBSET (t:A->bool) /\
                            (t':A->bool) HAS_SIZE (m:num)}) [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY]),13,12,19,18,26;
            ((((/\) :bool->bool->bool)
              ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
                (((IMAGE :((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                  (\(t' :A->bool).
                   ((((INSERT) :A->(A->bool)->A->bool) (a :A))
                    (t' :A->bool))))
                 ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                  (\(v :A->bool).
                   (((?) :((A->bool)->bool)->bool)
                    (\(t' :A->bool).
                     ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                        (v :A->bool))
                       ((((/\) :bool->bool->bool)
                         ((((SUBSET) :(A->bool)->(A->bool)->bool)
                           (t' :A->bool)) (t :A->bool)))
                        ((((HAS_SIZE) :(A->bool)->num->bool)
                          (t' :A->bool)) (m :num)))) (t' :A->bool))))))))
               ((binom :num#num->num)
                ((((,) :num->num->num#num) (n :num)) (m :num)))))
             (((DISJOINT :((A->bool)->bool)->((A->bool)->bool)->bool)
               ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                (\(v :A->bool).
                 (((?) :((A->bool)->bool)->bool)
                  (\(t' :A->bool).
                   ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                      (v :A->bool))
                     ((((/\) :bool->bool->bool)
                       ((((SUBSET) :(A->bool)->(A->bool)->bool)
                         (t' :A->bool)) (t :A->bool)))
                      ((((HAS_SIZE) :(A->bool)->num->bool)
                        (t' :A->bool)) ((SUC :num->num) (m :num)))))
                    (t' :A->bool)))))))
              (((IMAGE :((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                (\(t' :A->bool).
                 ((((INSERT) :A->(A->bool)->A->bool) (a :A))
                  (t' :A->bool))))
               ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                (\(v :A->bool).
                 (((?) :((A->bool)->bool)->bool)
                  (\(t' :A->bool).
                   ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                      (v :A->bool))
                     ((((/\) :bool->bool->bool)
                       ((((SUBSET) :(A->bool)->(A->bool)->bool)
                         (t' :A->bool)) (t :A->bool)))
                      ((((HAS_SIZE) :(A->bool)->num->bool)
                        (t' :A->bool)) (m :num)))) (t' :A->bool))))))))) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),13,12,19,18,23,27;
            ((((/\) :bool->bool->bool)
              ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
                ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                 (\(v :A->bool).
                  (((?) :((A->bool)->bool)->bool)
                   (\(t' :A->bool).
                    ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                       (v :A->bool))
                      ((((/\) :bool->bool->bool)
                        ((((SUBSET) :(A->bool)->(A->bool)->bool)
                          (t' :A->bool)) (t :A->bool)))
                       ((((HAS_SIZE) :(A->bool)->num->bool)
                         (t' :A->bool)) ((SUC :num->num) (m :num)))))
                     (t' :A->bool)))))))
               ((binom :num#num->num)
                ((((,) :num->num->num#num) (n :num))
                 ((SUC :num->num) (m :num))))))
             ((((/\) :bool->bool->bool)
               ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
                 (((IMAGE :((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                   (\(t' :A->bool).
                    ((((INSERT) :A->(A->bool)->A->bool) (a :A))
                     (t' :A->bool))))
                  ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                   (\(v :A->bool).
                    (((?) :((A->bool)->bool)->bool)
                     (\(t' :A->bool).
                      ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                         (v :A->bool))
                        ((((/\) :bool->bool->bool)
                          ((((SUBSET) :(A->bool)->(A->bool)->bool)
                            (t' :A->bool)) (t :A->bool)))
                         ((((HAS_SIZE) :(A->bool)->num->bool)
                           (t' :A->bool)) (m :num)))) (t' :A->bool))))))))
                ((binom :num#num->num)
                 ((((,) :num->num->num#num) (n :num)) (m :num)))))
              (((DISJOINT :((A->bool)->bool)->((A->bool)->bool)->bool)
                ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                 (\(v :A->bool).
                  (((?) :((A->bool)->bool)->bool)
                   (\(t' :A->bool).
                    ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                       (v :A->bool))
                      ((((/\) :bool->bool->bool)
                        ((((SUBSET) :(A->bool)->(A->bool)->bool)
                          (t' :A->bool)) (t :A->bool)))
                       ((((HAS_SIZE) :(A->bool)->num->bool)
                         (t' :A->bool)) ((SUC :num->num) (m :num)))))
                     (t' :A->bool)))))))
               (((IMAGE :((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                 (\(t' :A->bool).
                  ((((INSERT) :A->(A->bool)->A->bool) (a :A))
                   (t' :A->bool))))
                ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                 (\(v :A->bool).
                  (((?) :((A->bool)->bool)->bool)
                   (\(t' :A->bool).
                    ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                       (v :A->bool))
                      ((((/\) :bool->bool->bool)
                        ((((SUBSET) :(A->bool)->(A->bool)->bool)
                          (t' :A->bool)) (t :A->bool)))
                       ((((HAS_SIZE) :(A->bool)->num->bool)
                         (t' :A->bool)) (m :num)))) (t' :A->bool)))))))))) [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC []),13,12,19,18,28;
            {(t':A->bool) | (t':A->bool) SUBSET (t:A->bool) /\
                            (t':A->bool) HAS_SIZE
                            (SUC:num->num) (m:num)} UNION
            (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
            (\(t':A->bool). (a:A) INSERT (t':A->bool))
            {(t':A->bool) | (t':A->bool) SUBSET (t:A->bool) /\
                            (t':A->bool) HAS_SIZE (m:num)} HAS_SIZE
            (binom:num#num->num) ((n:num),(SUC:num->num) (m:num)) +
            (binom:num#num->num) ((n:num),(m:num)) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_UNION),13,12,19,18,29;
            {(t':A->bool) | (t':A->bool) SUBSET
                            (a:A) INSERT (t:A->bool) /\
                            (t':A->bool) HAS_SIZE
                            (SUC:num->num) (m:num)} HAS_SIZE
            (binom:num#num->num) ((n:num),(SUC:num->num) (m:num)) +
            (binom:num#num->num) ((n:num),(m:num)) [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (exec_tactic "let binom_induct =\n  prove\n    ((parse_term\n        \"!P. (!n. P n 0) /\\\\\\n         (!k. P 0 (SUC k)) /\\\\\\n         (!n k. P n (SUC k) /\\\\ P n k ==> P (SUC n) (SUC k))\\n         ==> !m n. P m n\"),\n      (then_ (then_ (then_ GEN_TAC STRIP_TAC) (REPEAT INDUCT_TAC))\n         (ASM_MESON_TAC [])))\nand setstep_lemma =\n  prove\n    ((parse_term\n        \"~(a IN t)\\n     ==> {u | u SUBSET (a:A INSERT t) /\\\\ u HAS_SIZE (SUC m)} =\\n         {u | u SUBSET t /\\\\ u HAS_SIZE (SUC m)} UNION\\n         IMAGE (\\\\u. a INSERT u) {u | u SUBSET t /\\\\ u HAS_SIZE m}\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_\n                              (then_\n                                 (REWRITE_TAC\n                                    [REWRITE_RULE [EXTENSION; IN_ELIM_THM]\n                                       POWERSET_CLAUSES]) (REPEAT STRIP_TAC))\n                              (REWRITE_TAC\n                                 [IN_ELIM_THM;\n                                 SET_RULE\n                                   (parse_term\n                                      \"{y | y IN t UNION IMAGE f s /\\\\ P y} =\\n      {y | y IN t /\\\\ P y} UNION IMAGE f {x | x IN s /\\\\ P(f x)}\")]))\n                           AP_TERM_TAC) AP_TERM_TAC)\n                     (REWRITE_TAC [HAS_SIZE; FINITE_INSERT]))\n                  (ONCE_REWRITE_TAC\n                     [TAUT (parse_term \"p /\\\\ q /\\\\ r <=> ~(p /\\\\ q ==> ~r)\")]))\n               (SIMP_TAC [CARD_CLAUSES])) (MP_TAC SUC_INJ)) (ASM SET_TAC []))) in\nASM_SIMP_TAC [setstep_lemma]"),13,12,19,18,30;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),13,12,19,18,17,31;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),13,12,16;
        (?(a:A) (t:A->bool).
             (t:A->bool) HAS_SIZE (n:num) /\
             ~((a:A) IN (t:A->bool)) /\
             (s:A->bool) = (a:A) INSERT (t:A->bool))
        ==> {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                           (t:A->bool) HAS_SIZE (SUC:num->num) (m:num)} HAS_SIZE
            (binom:num#num->num) ((n:num),(SUC:num->num) (m:num)) +
            (binom:num#num->num) ((n:num),(m:num)) [32]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),13,12,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [HAS_SIZE_CLAUSES]),13,12,32;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_TAC),13,12,14;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),11;
  (((!) :(num->bool)->bool)
   (\(m :num).
    (((!) :(num->bool)->bool)
     (\(k :num).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((!) :((A->bool)->bool)->bool)
           (\(s :A->bool).
            ((((==>) :bool->bool->bool)
              ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
               (m :num)))
             ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
               ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                (\(v :A->bool).
                 (((?) :((A->bool)->bool)->bool)
                  (\(t :A->bool).
                   ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                      (v :A->bool))
                     ((((/\) :bool->bool->bool)
                       ((((SUBSET) :(A->bool)->(A->bool)->bool)
                         (t :A->bool)) (s :A->bool)))
                      ((((HAS_SIZE) :(A->bool)->num->bool)
                        (t :A->bool)) ((SUC :num->num) (k :num)))))
                    (t :A->bool)))))))
              ((binom :num#num->num)
               ((((,) :num->num->num#num) (m :num))
                ((SUC :num->num) (k :num)))))))))
         (((!) :((A->bool)->bool)->bool)
          (\(s :A->bool).
           ((((==>) :bool->bool->bool)
             ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
              (m :num)))
            ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
              ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
               (\(v :A->bool).
                (((?) :((A->bool)->bool)->bool)
                 (\(t :A->bool).
                  ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                     (v :A->bool))
                    ((((/\) :bool->bool->bool)
                      ((((SUBSET) :(A->bool)->(A->bool)->bool)
                        (t :A->bool)) (s :A->bool)))
                     ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
                      (k :num)))) (t :A->bool)))))))
             ((binom :num#num->num)
              ((((,) :num->num->num#num) (m :num)) (k :num)))))))))
       (((!) :((A->bool)->bool)->bool)
        (\(s :A->bool).
         ((((==>) :bool->bool->bool)
           ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
            ((SUC :num->num) (m :num))))
          ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :((A->bool)->bool)->bool)
               (\(t :A->bool).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                   (v :A->bool))
                  ((((/\) :bool->bool->bool)
                    ((((SUBSET) :(A->bool)->(A->bool)->bool)
                      (t :A->bool)) (s :A->bool)))
                   ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
                    ((SUC :num->num) (k :num))))) (t :A->bool)))))))
           ((((+) :num->num->num)
             ((binom :num#num->num)
              ((((,) :num->num->num#num) (m :num))
               ((SUC :num->num) (k :num)))))
            ((binom :num#num->num)
             ((((,) :num->num->num#num) (m :num)) (k :num))))))))))))) [33]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "n:num"; parse_term "m:num"]),10;
  ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(m :num).
      (((!) :((A->bool)->bool)->bool)
       (\(s :A->bool).
        ((((==>) :bool->bool->bool)
          ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool)) (m :num)))
         ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
           ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
            (\(v :A->bool).
             (((?) :((A->bool)->bool)->bool)
              (\(t :A->bool).
               ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                  (v :A->bool))
                 ((((/\) :bool->bool->bool)
                   ((((SUBSET) :(A->bool)->(A->bool)->bool)
                     (t :A->bool)) (s :A->bool)))
                  ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
                   ((NUMERAL :num->num) (_0 :num))))) (t :A->bool)))))))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
   ((((/\) :bool->bool->bool)
     (((!) :(num->bool)->bool)
      (\(k :num).
       (((!) :((A->bool)->bool)->bool)
        (\(s :A->bool).
         ((((==>) :bool->bool->bool)
           ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
            ((NUMERAL :num->num) (_0 :num))))
          ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :((A->bool)->bool)->bool)
               (\(t :A->bool).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                   (v :A->bool))
                  ((((/\) :bool->bool->bool)
                    ((((SUBSET) :(A->bool)->(A->bool)->bool)
                      (t :A->bool)) (s :A->bool)))
                   ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
                    ((SUC :num->num) (k :num))))) (t :A->bool)))))))
           ((NUMERAL :num->num) (_0 :num)))))))))
    (((!) :(num->bool)->bool)
     (\(m :num).
      (((!) :(num->bool)->bool)
       (\(k :num).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((!) :((A->bool)->bool)->bool)
             (\(s :A->bool).
              ((((==>) :bool->bool->bool)
                ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
                 (m :num)))
               ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
                 ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                  (\(v :A->bool).
                   (((?) :((A->bool)->bool)->bool)
                    (\(t :A->bool).
                     ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                        (v :A->bool))
                       ((((/\) :bool->bool->bool)
                         ((((SUBSET) :(A->bool)->(A->bool)->bool)
                           (t :A->bool)) (s :A->bool)))
                        ((((HAS_SIZE) :(A->bool)->num->bool)
                          (t :A->bool)) ((SUC :num->num) (k :num)))))
                      (t :A->bool)))))))
                ((binom :num#num->num)
                 ((((,) :num->num->num#num) (m :num))
                  ((SUC :num->num) (k :num)))))))))
           (((!) :((A->bool)->bool)->bool)
            (\(s :A->bool).
             ((((==>) :bool->bool->bool)
               ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
                (m :num)))
              ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
                ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                 (\(v :A->bool).
                  (((?) :((A->bool)->bool)->bool)
                   (\(t :A->bool).
                    ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                       (v :A->bool))
                      ((((/\) :bool->bool->bool)
                        ((((SUBSET) :(A->bool)->(A->bool)->bool)
                          (t :A->bool)) (s :A->bool)))
                       ((((HAS_SIZE) :(A->bool)->num->bool)
                         (t :A->bool)) (k :num)))) (t :A->bool)))))))
               ((binom :num#num->num)
                ((((,) :num->num->num#num) (m :num)) (k :num)))))))))
         (((!) :((A->bool)->bool)->bool)
          (\(s :A->bool).
           ((((==>) :bool->bool->bool)
             ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
              ((SUC :num->num) (m :num))))
            ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
              ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
               (\(v :A->bool).
                (((?) :((A->bool)->bool)->bool)
                 (\(t :A->bool).
                  ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                     (v :A->bool))
                    ((((/\) :bool->bool->bool)
                      ((((SUBSET) :(A->bool)->(A->bool)->bool)
                        (t :A->bool)) (s :A->bool)))
                     ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
                      ((SUC :num->num) (k :num))))) (t :A->bool)))))))
             ((((+) :num->num->num)
               ((binom :num#num->num)
                ((((,) :num->num->num#num) (m :num))
                 ((SUC :num->num) (k :num)))))
              ((binom :num#num->num)
               ((((,) :num->num->num#num) (m :num)) (k :num))))))))))))))) [34]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),2,9,33;
  ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(m :num).
      (((!) :((A->bool)->bool)->bool)
       (\(s :A->bool).
        ((((==>) :bool->bool->bool)
          ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool)) (m :num)))
         ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
           ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
            (\(v :A->bool).
             (((?) :((A->bool)->bool)->bool)
              (\(t :A->bool).
               ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                  (v :A->bool))
                 ((((/\) :bool->bool->bool)
                   ((((SUBSET) :(A->bool)->(A->bool)->bool)
                     (t :A->bool)) (s :A->bool)))
                  ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
                   ((NUMERAL :num->num) (_0 :num))))) (t :A->bool)))))))
          ((binom :num#num->num)
           ((((,) :num->num->num#num) (m :num))
            ((NUMERAL :num->num) (_0 :num)))))))))))
   ((((/\) :bool->bool->bool)
     (((!) :(num->bool)->bool)
      (\(k :num).
       (((!) :((A->bool)->bool)->bool)
        (\(s :A->bool).
         ((((==>) :bool->bool->bool)
           ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
            ((NUMERAL :num->num) (_0 :num))))
          ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :((A->bool)->bool)->bool)
               (\(t :A->bool).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                   (v :A->bool))
                  ((((/\) :bool->bool->bool)
                    ((((SUBSET) :(A->bool)->(A->bool)->bool)
                      (t :A->bool)) (s :A->bool)))
                   ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
                    ((SUC :num->num) (k :num))))) (t :A->bool)))))))
           ((binom :num#num->num)
            ((((,) :num->num->num#num) ((NUMERAL :num->num) (_0 :num)))
             ((SUC :num->num) (k :num)))))))))))
    (((!) :(num->bool)->bool)
     (\(m :num).
      (((!) :(num->bool)->bool)
       (\(k :num).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((!) :((A->bool)->bool)->bool)
             (\(s :A->bool).
              ((((==>) :bool->bool->bool)
                ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
                 (m :num)))
               ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
                 ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                  (\(v :A->bool).
                   (((?) :((A->bool)->bool)->bool)
                    (\(t :A->bool).
                     ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                        (v :A->bool))
                       ((((/\) :bool->bool->bool)
                         ((((SUBSET) :(A->bool)->(A->bool)->bool)
                           (t :A->bool)) (s :A->bool)))
                        ((((HAS_SIZE) :(A->bool)->num->bool)
                          (t :A->bool)) ((SUC :num->num) (k :num)))))
                      (t :A->bool)))))))
                ((binom :num#num->num)
                 ((((,) :num->num->num#num) (m :num))
                  ((SUC :num->num) (k :num)))))))))
           (((!) :((A->bool)->bool)->bool)
            (\(s :A->bool).
             ((((==>) :bool->bool->bool)
               ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
                (m :num)))
              ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
                ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                 (\(v :A->bool).
                  (((?) :((A->bool)->bool)->bool)
                   (\(t :A->bool).
                    ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                       (v :A->bool))
                      ((((/\) :bool->bool->bool)
                        ((((SUBSET) :(A->bool)->(A->bool)->bool)
                          (t :A->bool)) (s :A->bool)))
                       ((((HAS_SIZE) :(A->bool)->num->bool)
                         (t :A->bool)) (k :num)))) (t :A->bool)))))))
               ((binom :num#num->num)
                ((((,) :num->num->num#num) (m :num)) (k :num)))))))))
         (((!) :((A->bool)->bool)->bool)
          (\(s :A->bool).
           ((((==>) :bool->bool->bool)
             ((((HAS_SIZE) :(A->bool)->num->bool) (s :A->bool))
              ((SUC :num->num) (m :num))))
            ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
              ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
               (\(v :A->bool).
                (((?) :((A->bool)->bool)->bool)
                 (\(t :A->bool).
                  ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                     (v :A->bool))
                    ((((/\) :bool->bool->bool)
                      ((((SUBSET) :(A->bool)->(A->bool)->bool)
                        (t :A->bool)) (s :A->bool)))
                     ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
                      ((SUC :num->num) (k :num))))) (t :A->bool)))))))
             ((binom :num#num->num)
              ((((,) :num->num->num#num) ((SUC :num->num) (m :num)))
               ((SUC :num->num) (k :num))))))))))))))) [35]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [binom]),34;
qed
  by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let binom_induct =\n  prove\n    ((parse_term\n        \"!P. (!n. P n 0) /\\\\\\n         (!k. P 0 (SUC k)) /\\\\\\n         (!n k. P n (SUC k) /\\\\ P n k ==> P (SUC n) (SUC k))\\n         ==> !m n. P m n\"),\n      (then_ (then_ (then_ GEN_TAC STRIP_TAC) (REPEAT INDUCT_TAC))\n         (ASM_MESON_TAC [])))\nand setstep_lemma =\n  prove\n    ((parse_term\n        \"~(a IN t)\\n     ==> {u | u SUBSET (a:A INSERT t) /\\\\ u HAS_SIZE (SUC m)} =\\n         {u | u SUBSET t /\\\\ u HAS_SIZE (SUC m)} UNION\\n         IMAGE (\\\\u. a INSERT u) {u | u SUBSET t /\\\\ u HAS_SIZE m}\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_\n                              (then_\n                                 (REWRITE_TAC\n                                    [REWRITE_RULE [EXTENSION; IN_ELIM_THM]\n                                       POWERSET_CLAUSES]) (REPEAT STRIP_TAC))\n                              (REWRITE_TAC\n                                 [IN_ELIM_THM;\n                                 SET_RULE\n                                   (parse_term\n                                      \"{y | y IN t UNION IMAGE f s /\\\\ P y} =\\n      {y | y IN t /\\\\ P y} UNION IMAGE f {x | x IN s /\\\\ P(f x)}\")]))\n                           AP_TERM_TAC) AP_TERM_TAC)\n                     (REWRITE_TAC [HAS_SIZE; FINITE_INSERT]))\n                  (ONCE_REWRITE_TAC\n                     [TAUT (parse_term \"p /\\\\ q /\\\\ r <=> ~(p /\\\\ q ==> ~r)\")]))\n               (SIMP_TAC [CARD_CLAUSES])) (MP_TAC SUC_INJ)) (ASM SET_TAC []))) in\nMATCH_MP_TAC binom_induct"),35;
|miz}));;

let CARD_RESTRICTED_POWERSET = Miz3_inline.prove
 (`!s k. FINITE s ==> CARD {t | t SUBSET s /\ t HAS_SIZE k} = binom(CARD s,k)`,
  ("@binding:Library/binomial.ml:141:4:CARD_RESTRICTED_POWERSET:0", {miz|!(s:?143679->bool) (k:num). ((FINITE:(?143679->bool)->bool) (s:?143679->bool)
==> (CARD:((?143679->bool)->bool)->num)
    {(t:?143679->bool) | (t:?143679->bool) SUBSET (s:?143679->bool) /\
                         (t:?143679->bool) HAS_SIZE k} =
    binom ((CARD:(?143679->bool)->num) (s:?143679->bool),k))
proof
  let s be ?143679->bool;
  let k be num;
  (s:?143679->bool) HAS_SIZE
  (CARD:(?143679->bool)->num) (s:?143679->bool)
  ==> (CARD:((?143679->bool)->bool)->num)
      {(t:?143679->bool) | (t:?143679->bool) SUBSET (s:?143679->bool) /\
                           (t:?143679->bool) HAS_SIZE k} =
      binom ((CARD:(?143679->bool)->num) (s:?143679->bool),k) [sufficient] by (DISCH_THEN
    ((o) ((o) MP_TAC (SPEC (parse_term "k:num")))
       (MATCH_MP HAS_SIZE_RESTRICTED_POWERSET)) THEN SIMP_TAC [HAS_SIZE]);
qed by REWRITE_TAC [FINITE_HAS_SIZE], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Binomial expansion.                                                       *)
(* ------------------------------------------------------------------------- *)

let BINOMIAL_THEOREM = Miz3_inline.prove
 (`!n x y.
      (x + y) EXP n = nsum(0..n) (\k. binom(n,k) * x EXP k * y EXP (n - k))`,
  ("@binding:Library/binomial.ml:151:4:BINOMIAL_THEOREM:0", {miz|!(n:num) (x:num) (y:num). ((x + y) EXP n = nsum (0..n) (\k. binom (n,k) * x EXP k * y EXP (n - k)))
proof
  forall x y.
      (x + y) EXP 0 =
      nsum (0..0) (\k. binom (0,k) * x EXP k * y EXP (0 - k)) [base]
  proof
    let x y be num;
  qed by (ASM_REWRITE_TAC [EXP] THEN REWRITE_TAC [NSUM_SING_NUMSEG; binom; SUB_REFL; EXP; MULT_CLAUSES]);
  now [step]
    let n be num;
    assume forall x y.
        (x + y) EXP n =
        nsum (0..n) (\k. binom (n,k) * x EXP k * y EXP (n - k)) [hyp];
    thus forall x y.
        (x + y) EXP SUC n =
        nsum (0..SUC n) (\k. binom (SUC n,k) * x EXP k * y EXP (SUC n - k))
    proof
      let x y be num;
      (x + y) * nsum (0..n) (\k. binom (n,k) * x EXP k * y EXP (n - k)) =
      nsum (0..SUC n) (\k. binom (SUC n,k) * x EXP k * y EXP (SUC n - k)) [sufficient]
      proof
        (x + y) * nsum (0..n) (\k. binom (n,k) * x EXP k * y EXP (n - k)) =
        binom (n + 1,0) * x EXP 0 * y EXP ((n + 1) - 0) +
        nsum (0..n)
        (\i. binom (n + 1,i + 1) * x EXP (i + 1) * y EXP ((n + 1) - (i + 1))) [sufficient2]
        proof
          nsum (0..n) (\x'. (x + y) * binom (n,x') * x EXP x' * y EXP (n - x')) =
          1 * 1 * y EXP (SUC n - 0) +
          nsum (0..n)
          (\i.
               (binom (n,SUC i) + binom (n,i)) *
               (x * x EXP i) *
               y EXP (SUC n - SUC i)) [sufficient3]
          proof
            nsum (0..n) (\x'. x * binom (n,x') * x EXP x' * y EXP (n - x')) +
            nsum (0..n) (\x'. y * binom (n,x') * x EXP x' * y EXP (n - x')) =
            y EXP SUC n +
            nsum (0..n)
            (\i. binom (n,SUC i) * (x * x EXP i) * y EXP (SUC n - SUC i)) +
            nsum (0..n) (\i. binom (n,i) * (x * x EXP i) * y EXP (SUC n - SUC i)) [sufficient4]
            proof
              nsum (0..n) (\x'. x * binom (n,x') * x EXP x' * y EXP (n - x')) =
              nsum (0..n) (\i. binom (n,i) * (x * x EXP i) * y EXP (SUC n - SUC i)) /\
              nsum (0..n) (\x'. y * binom (n,x') * x EXP x' * y EXP (n - x')) =
              y EXP SUC n +
              nsum (0..n)
              (\i. binom (n,SUC i) * (x * x EXP i) * y EXP (SUC n - SUC i)) [sufficient5]
              proof
                thus nsum (0..n) (\x'. x * binom (n,x') * x EXP x' * y EXP (n - x')) =
                nsum (0..n) (\i. binom (n,i) * (x * x EXP i) * y EXP (SUC n - SUC i)) by REWRITE_TAC [MULT_AC; SUB_SUC], hyp;
                thus nsum (0..n) (\x'. y * binom (n,x') * x EXP x' * y EXP (n - x')) =
                y EXP SUC n +
                nsum (0..n)
                (\i. binom (n,SUC i) * (x * x EXP i) * y EXP (SUC n - SUC i))
                proof
                  nsum (0..n) (\x'. y * binom (n,x') * x EXP x' * y EXP (n - x')) =
                  y EXP SUC n +
                  nsum (0..n) (\i. binom (n,SUC i) * x EXP SUC i * y EXP (SUC n - SUC i)) [sufficient6]
                  proof
                    nsum (0..n) (\x'. y * binom (n,x') * x EXP x' * y EXP (n - x')) =
                    y EXP (n + 1) +
                    nsum (0 + 1..n + 1) (\i. binom (n,i) * x EXP i * y EXP ((n + 1) - i)) [sufficient7]
                    proof
                      nsum (0..n) (\x'. y * binom (n,x') * x EXP x' * y EXP (n - x')) =
                      y EXP SUC n +
                      nsum (SUC 0..n) (\i. binom (n,i) * x EXP i * y EXP (SUC n - i)) +
                      binom (n,SUC n) * x EXP SUC n * y EXP (SUC n - SUC n) [sufficient8]
                      proof
                        y * binom (n,0) * x EXP 0 * y EXP (n - 0) +
                        nsum (0 + 1..n) (\x'. y * binom (n,x') * x EXP x' * y EXP (n - x')) =
                        y EXP SUC n +
                        nsum (SUC 0..n) (\i. binom (n,i) * x EXP i * y EXP (SUC n - i)) +
                        binom (n,SUC n) * x EXP SUC n * y EXP (SUC n - SUC n) [sufficient9]
                        proof
                          y * y EXP n +
                          nsum (1..n) (\x'. y * binom (n,x') * x EXP x' * y EXP (n - x')) =
                          y * y EXP n +
                          nsum (SUC 0..n) (\i. binom (n,i) * x EXP i * y EXP (SUC n - i)) [sufficient10] by (SIMP_TAC
                            [ARITH; ARITH_RULE (parse_term "k <= n ==> SUC n - k = SUC(n - k)"); EXP] THEN REWRITE_TAC [MULT_AC]), hyp;
                        qed by SIMP_TAC [BINOM_LT; LT; MULT_CLAUSES; ADD_CLAUSES; SUB_0; EXP; binom], hyp, sufficient10;
                      qed by SIMP_TAC [NSUM_CLAUSES_LEFT; LE_0], hyp, sufficient9;
                    qed by REWRITE_TAC [NSUM_CLAUSES_NUMSEG; GSYM ADD1; LE_SUC; LE_0], sufficient8;
                  qed by SIMP_TAC
                    [ADD1;
                    SYM (REWRITE_CONV [NSUM_OFFSET] (parse_term "nsum(m+1..n+1) (\\i. f i)"))], hyp, sufficient7;
                qed by REWRITE_TAC [GSYM EXP], sufficient6;
              end;
            qed by MATCH_MP_TAC
              (ARITH_RULE (parse_term "a:num = e /\\ b = c + d ==> a + b = c + d + e")), hyp, sufficient5;
          qed by REWRITE_TAC [RIGHT_ADD_DISTRIB; NSUM_ADD_NUMSEG; MULT_CLAUSES; SUB_0], sufficient4;
        qed by ASM_REWRITE_TAC [EXP; binom; GSYM ADD1; GSYM NSUM_LMUL], hyp, sufficient3;
      qed by SIMP_TAC
        [NSUM_CLAUSES_LEFT;
        ADD1;
        ARITH_RULE (parse_term "0 <= n + 1");
        NSUM_OFFSET], hyp, sufficient2;
    qed by ASM_REWRITE_TAC [EXP], hyp, sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Same thing for the reals.                                                 *)
(* ------------------------------------------------------------------------- *)

let REAL_BINOMIAL_THEOREM = Miz3_inline.prove
 (`!n x y.
     (x + y) pow n = sum(0..n) (\k. &(binom(n,k)) * x pow k * y pow (n - k))`,
  ("@binding:Library/binomial.ml:172:4:REAL_BINOMIAL_THEOREM:0", {miz|!(n:num) (x:real) (y:real). ((x + y) pow n =
sum (0..n) (\k. &(binom (n,k)) * x pow k * y pow (n - k)))
proof
  forall x y.
      (x + y) pow 0 =
      sum (0..0) (\k. &(binom (0,k)) * x pow k * y pow (0 - k)) [base]
  proof
    let x y be real;
  qed by (ASM_REWRITE_TAC [real_pow] THEN REWRITE_TAC [SUM_SING_NUMSEG; binom; SUB_REFL; real_pow; REAL_MUL_LID]);
  now [step]
    let n be num;
    assume forall x y.
        (x + y) pow n =
        sum (0..n) (\k. &(binom (n,k)) * x pow k * y pow (n - k)) [hyp];
    thus forall x y.
        (x + y) pow SUC n =
        sum (0..SUC n)
        (\k. &(binom (SUC n,k)) * x pow k * y pow (SUC n - k))
    proof
      let x y be real;
      (x + y) * sum (0..n) (\k. &(binom (n,k)) * x pow k * y pow (n - k)) =
      sum (0..SUC n) (\k. &(binom (SUC n,k)) * x pow k * y pow (SUC n - k)) [sufficient]
      proof
        (x + y) * sum (0..n) (\k. &(binom (n,k)) * x pow k * y pow (n - k)) =
        &(binom (n + 1,0)) * x pow 0 * y pow ((n + 1) - 0) +
        sum (0..n)
        (\i.
             &(binom (n + 1,i + 1)) * x pow (i + 1) * y pow ((n + 1) - (i + 1))) [sufficient2]
        proof
          sum (0..n) (\x'. (x + y) * &(binom (n,x')) * x pow x' * y pow (n - x')) =
          &1 * &1 * y pow (SUC n - 0) +
          sum (0..n)
          (\i.
               &(binom (n,SUC i) + binom (n,i)) *
               (x * x pow i) *
               y pow (SUC n - SUC i)) [sufficient3]
          proof
            sum (0..n) (\x'. (x + y) * &(binom (n,x')) * x pow x' * y pow (n - x')) =
            &1 * &1 * y pow (SUC n - 0) +
            sum (0..n)
            (\i.
                 (&(binom (n,SUC i)) + &(binom (n,i))) *
                 (x * x pow i) *
                 y pow (SUC n - SUC i)) [sufficient4]
            proof
              sum (0..n) (\x'. x * &(binom (n,x')) * x pow x' * y pow (n - x')) +
              sum (0..n) (\x'. y * &(binom (n,x')) * x pow x' * y pow (n - x')) =
              y pow SUC n +
              sum (0..n)
              (\i. &(binom (n,SUC i)) * (x * x pow i) * y pow (SUC n - SUC i)) +
              sum (0..n) (\i. &(binom (n,i)) * (x * x pow i) * y pow (SUC n - SUC i)) [sufficient5]
              proof
                sum (0..n) (\x'. x * &(binom (n,x')) * x pow x' * y pow (n - x')) =
                sum (0..n) (\i. &(binom (n,i)) * (x * x pow i) * y pow (SUC n - SUC i)) /\
                sum (0..n) (\x'. y * &(binom (n,x')) * x pow x' * y pow (n - x')) =
                y pow SUC n +
                sum (0..n)
                (\i. &(binom (n,SUC i)) * (x * x pow i) * y pow (SUC n - SUC i)) [sufficient6]
                proof
                  thus sum (0..n) (\x'. x * &(binom (n,x')) * x pow x' * y pow (n - x')) =
                  sum (0..n) (\i. &(binom (n,i)) * (x * x pow i) * y pow (SUC n - SUC i)) by SIMP_TAC [REAL_MUL_AC; SUB_SUC], hyp;
                  thus sum (0..n) (\x'. y * &(binom (n,x')) * x pow x' * y pow (n - x')) =
                  y pow SUC n +
                  sum (0..n)
                  (\i. &(binom (n,SUC i)) * (x * x pow i) * y pow (SUC n - SUC i))
                  proof
                    sum (0..n) (\x'. y * &(binom (n,x')) * x pow x' * y pow (n - x')) =
                    y pow SUC n +
                    sum (0..n)
                    (\i. &(binom (n,SUC i)) * x pow SUC i * y pow (SUC n - SUC i)) [sufficient7]
                    proof
                      sum (0..n) (\x'. y * &(binom (n,x')) * x pow x' * y pow (n - x')) =
                      y pow (n + 1) +
                      sum (0 + 1..n + 1) (\i. &(binom (n,i)) * x pow i * y pow ((n + 1) - i)) [sufficient8]
                      proof
                        sum (0..n) (\x'. y * &(binom (n,x')) * x pow x' * y pow (n - x')) =
                        y pow SUC n +
                        sum (SUC 0..n) (\i. &(binom (n,i)) * x pow i * y pow (SUC n - i)) +
                        &(binom (n,SUC n)) * x pow SUC n * y pow (SUC n - SUC n) [sufficient9]
                        proof
                          y * y pow n +
                          sum (0 + 1..n) (\x'. y * &(binom (n,x')) * x pow x' * y pow (n - x')) =
                          y * y pow n +
                          sum (SUC 0..n) (\i. &(binom (n,i)) * x pow i * y pow (SUC n - i)) [sufficient10] by (SIMP_TAC
                            [ARITH;
                            ARITH_RULE (parse_term "k <= n ==> SUC n - k = SUC(n - k)");
                            real_pow] THEN REWRITE_TAC [REAL_MUL_AC]), hyp;
                        qed by SIMP_TAC
                          [SUM_CLAUSES_LEFT;
                          LE_0;
                          BINOM_LT;
                          LT;
                          REAL_MUL_LID;
                          SUB_0;
                          real_pow;
                          binom;
                          REAL_MUL_LZERO;
                          REAL_ADD_RID], hyp, sufficient10;
                      qed by REWRITE_TAC [SUM_CLAUSES_NUMSEG; GSYM ADD1; LE_SUC; LE_0], sufficient9;
                    qed by SIMP_TAC
                      [ADD1;
                      SYM (REWRITE_CONV [SUM_OFFSET] (parse_term "sum(m+1..n+1) (\\i. f i)"))], hyp, sufficient8;
                  qed by SIMP_TAC [GSYM real_pow], hyp, sufficient7;
                end;
              qed by MATCH_MP_TAC
                (REAL_ARITH (parse_term "a:real = e /\\ b = c + d ==> a + b = c + d + e")), hyp, sufficient6;
            qed by REWRITE_TAC [REAL_ADD_RDISTRIB; SUM_ADD_NUMSEG; REAL_MUL_LID; SUB_0], sufficient5;
          qed by REWRITE_TAC [GSYM REAL_OF_NUM_ADD], sufficient4;
        qed by ASM_REWRITE_TAC [real_pow; binom; GSYM ADD1; GSYM SUM_LMUL], hyp, sufficient3;
      qed by SIMP_TAC
        [SUM_CLAUSES_LEFT; ADD1; ARITH_RULE (parse_term "0 <= n + 1"); SUM_OFFSET], hyp, sufficient2;
    qed by ASM_REWRITE_TAC [real_pow], hyp, sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* More direct stepping theorems over the reals.                             *)
(* ------------------------------------------------------------------------- *)

let BINOM_TOP_STEP_REAL = Miz3_inline.prove
 (`!n k. &(binom(n + 1,k)):real =
           if k = n + 1 then &1
           else (&n + &1) / (&n + &1 - &k) * &(binom(n,k))`,
  ("@binding:Library/binomial.ml:194:4:BINOM_TOP_STEP_REAL:0", {miz|!(n:num) (k:num). (&(binom (n + 1,k)) =
(if k = n + 1 then &1 else (&n + &1) / (&n + &1 - &k) * &(binom (n,k))))
proof
  let n k be num;
  now [first]
    assume k = n + 1 [hyp];
    thus &(binom (n + 1,k)) = &1 by ASM_REWRITE_TAC [BINOM_REFL], hyp;
  end;
  now [second]
    assume ~(k = n + 1) [hyp2];
    thus &(binom (n + 1,k)) = (&n + &1) / (&n + &1 - &k) * &(binom (n,k))
    proof
      now [first2]
        assume n < k [hyp3];
        assume n + 1 < k [hyp4];
        thus &(binom (n + 1,k)) = (&n + &1) / (&n + &1 - &k) * &(binom (n,k)) by ASM_SIMP_TAC [BINOM_LT; REAL_MUL_RZERO], hyp3, hyp4;
      end;
      now [second2]
        assume k <= n [hyp5];
        assume k <= n + 1 [hyp6];
        thus &(binom (n + 1,k)) = (&n + &1) / (&n + &1 - &k) * &(binom (n,k))
        proof
          ((n + 1) - k) * binom (n + 1,k) = (n + 1) * binom (n,k)
          ==> &(binom (n + 1,k)) = (&n + &1) / (&n + &1 - &k) * &(binom (n,k)) [sufficient]
          proof
            ((&n + &1) - &k) * &(binom (n + 1,k)) = (&n + &1) * &(binom (n,k))
            ==> &(binom (n + 1,k)) = (&n + &1) / (&n + &1 - &k) * &(binom (n,k)) [sufficient2]
            proof
              k <= n
              ==> ((&n + &1) - &k) * &(binom (n + 1,k)) = (&n + &1) * &(binom (n,k))
              ==> &(binom (n + 1,k)) = (&n + &1) / (&n + &1 - &k) * &(binom (n,k)) [sufficient3] by (REWRITE_TAC [GSYM REAL_OF_NUM_LE] THEN CONV_TAC REAL_FIELD), hyp6;
            qed by UNDISCH_TAC (parse_term "k <= n:num"), hyp5, hyp6, sufficient3;
          qed by ASM_SIMP_TAC
            [GSYM REAL_OF_NUM_EQ;
            GSYM REAL_OF_NUM_MUL;
            GSYM REAL_OF_NUM_ADD;
            GSYM REAL_OF_NUM_SUB], hyp5, hyp6, sufficient2;
        qed by MP_TAC (SPECL [parse_term "n:num"; parse_term "k:num"] BINOM_TOP_STEP), hyp5, hyp6, sufficient;
      end;
    qed by FIRST_X_ASSUM
      ((o) STRIP_ASSUME_TAC
         (MATCH_MP
            (ARITH_RULE
               (parse_term
                  "~(k = n + 1) ==> n < k /\\ n + 1 < k \\/ k <= n /\\ k <= n + 1")))), hyp2, first2, second2;
  end;
qed by COND_CASES_TAC, first, second;
|miz}));;

let BINOM_BOTTOM_STEP_REAL = Miz3_inline.prove
 (`!n k. &(binom(n,k+1)):real = (&n - &k) / (&k + &1) * &(binom(n,k))`,
  ("@binding:Library/binomial.ml:208:4:BINOM_BOTTOM_STEP_REAL:0", {miz|!(n:num) (k:num). (&(binom (n,k + 1)) = (&n - &k) / (&k + &1) * &(binom (n,k)))
proof
  let n k be num;
  now [first]
    assume n < k [hyp];
    thus &(binom (n,k + 1)) = (&n - &k) / (&k + &1) * &(binom (n,k)) by ASM_SIMP_TAC
      [BINOM_LT; ARITH_RULE (parse_term "n < k ==> n < k + 1"); REAL_MUL_RZERO], hyp;
  end;
  now [second]
    assume k <= n [hyp2];
    thus &(binom (n,k + 1)) = (&n - &k) / (&k + &1) * &(binom (n,k))
    proof
      (k + 1) * binom (n,k + 1) = (n - k) * binom (n,k)
      ==> &(binom (n,k + 1)) = (&n - &k) / (&k + &1) * &(binom (n,k)) [sufficient] by (ASM_SIMP_TAC
        [GSYM REAL_OF_NUM_EQ;
        GSYM REAL_OF_NUM_MUL;
        GSYM REAL_OF_NUM_ADD;
        GSYM REAL_OF_NUM_SUB] THEN CONV_TAC REAL_FIELD), hyp2;
    qed by MP_TAC (SPECL [parse_term "n:num"; parse_term "k:num"] BINOM_BOTTOM_STEP), hyp2, sufficient;
  end;
qed by DISJ_CASES_TAC (ARITH_RULE (parse_term "n:num < k \\/ k <= n")), first, second;
|miz}));;

let REAL_OF_NUM_BINOM = Miz3_inline.prove
 (`!n k. &(binom(n,k)):real =
             if k <= n then &(FACT n) / (&(FACT(n - k)) * &(FACT k))
             else &0`,
  ("@binding:Library/binomial.ml:217:4:REAL_OF_NUM_BINOM:0", {miz|!(n:num) (k:num). (&(binom (n,k)) =
(if k <= n then &(FACT n) / (&(FACT (n - k)) * &(FACT k)) else &0))
proof
  let n k be num;
  now [first]
    assume k <= n [hyp];
    thus &(binom (n,k)) = &(FACT n) / (&(FACT (n - k)) * &(FACT k))
    proof
      &(binom (n,k)) * &(FACT (n - k)) * &(FACT k) = &(FACT n) [sufficient]
      proof
        now [sufficient2]
          let d be num;
          thus &(binom (k + d,k)) * &(FACT ((k + d) - k)) * &(FACT k) =
          &(FACT (k + d))
          proof
            &(binom (k + d,k)) * &(FACT d) * &(FACT k) = &(FACT (k + d)) [sufficient3]
            proof
              &(binom (d + k,k)) * &(FACT d) * &(FACT k) = &(FACT (d + k)) [sufficient4] by (REWRITE_TAC [GSYM BINOM_FACT] THEN REWRITE_TAC [REAL_OF_NUM_MUL; MULT_AC]), hyp;
            qed by ONCE_REWRITE_TAC [ADD_SYM], hyp, sufficient4;
          qed by REWRITE_TAC [ADD_SUB2], sufficient3;
        end;
      qed by FIRST_ASSUM ((o) (CHOOSE_THEN SUBST1_TAC) (REWRITE_RULE [LE_EXISTS])), hyp, sufficient2;
    qed by SIMP_TAC [REAL_EQ_RDIV_EQ; REAL_LT_MUL; REAL_OF_NUM_LT; FACT_LT], hyp, sufficient;
  end;
  now [second]
    assume ~(k <= n) [hyp2];
    thus &(binom (n,k)) = &0 by ASM_SIMP_TAC [BINOM_LT; GSYM NOT_LE], hyp2;
  end;
qed by COND_CASES_TAC, first, second;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Some additional theorems for stepping both arguments together.            *)
(* ------------------------------------------------------------------------- *)

let BINOM_BOTH_STEP_REAL = Miz3_inline.prove
 (`!p k. &(binom(p + 1,k + 1)):real = (&p + &1) / (&k + &1) * &(binom(p,k))`,
  ("@binding:Library/binomial.ml:232:4:BINOM_BOTH_STEP_REAL:0", {miz|!(p:num) (k:num).
    (real_of_num:num->real)((binom:num#num->num)
                           ((p:num) + 1,(k:num) + 1)) =
    (real_mul:real->real->real)
    ((real_div:real->real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
     ((real_of_num:num->real)1))
    ((real_add:real->real->real) ((real_of_num:num->real)(k:num))
    ((real_of_num:num->real)1)))
    ((real_of_num:num->real)((binom:num#num->num) ((p:num),(k:num)))) [1]
proof
  !(p:num) (k:num).
      (if (k:num) + 1 = (p:num) + 1
       then (real_of_num:num->real)1
       else (real_mul:real->real->real)
            ((real_div:real->real->real)
             ((real_add:real->real->real)
              ((real_of_num:num->real)(p:num))
             ((real_of_num:num->real)1))
            ((real_add:real->real->real)
             ((real_of_num:num->real)(p:num))
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)((k:num) + 1)))))
            ((real_mul:real->real->real)
             ((real_div:real->real->real)
              ((real_sub:real->real->real)
               ((real_of_num:num->real)(p:num))
              ((real_of_num:num->real)(k:num)))
             ((real_add:real->real->real)
              ((real_of_num:num->real)(k:num))
             ((real_of_num:num->real)1)))
            ((real_of_num:num->real)((binom:num#num->num)
                                    ((p:num),(k:num)))))) =
      (real_mul:real->real->real)
      ((real_div:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
       ((real_of_num:num->real)1))
      ((real_add:real->real->real) ((real_of_num:num->real)(k:num))
      ((real_of_num:num->real)1)))
      ((real_of_num:num->real)((binom:num#num->num) ((p:num),(k:num)))) [2]
  proof
    let p k be num;
    (k:num) = (p:num)
    ==> (real_of_num:num->real)1 =
        (real_mul:real->real->real)
        ((real_div:real->real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
         ((real_of_num:num->real)1))
        ((real_add:real->real->real) ((real_of_num:num->real)(k:num))
        ((real_of_num:num->real)1)))
        ((real_of_num:num->real)((binom:num#num->num)
                                ((p:num),(k:num)))) [3]
    proof
      assume (k:num) = (p:num) [4];
      (real_of_num:num->real)(k:num) = (real_of_num:num->real)(p:num)
      ==> (real_of_num:num->real)1 =
          (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(p:num))
           ((real_of_num:num->real)1))
          ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
          ((real_of_num:num->real)1)))
          ((real_of_num:num->real)1) [5] by CONV_TAC REAL_FIELD;
      (k:num) = (p:num)
      ==> (real_of_num:num->real)1 =
          (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(p:num))
           ((real_of_num:num->real)1))
          ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
          ((real_of_num:num->real)1)))
          ((real_of_num:num->real)1) [6]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_EQ]),5;
      (real_of_num:num->real)1 =
      (real_mul:real->real->real)
      ((real_div:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
       ((real_of_num:num->real)1))
      ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
      ((real_of_num:num->real)1)))
      ((real_of_num:num->real)1) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),4,6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [BINOM_REFL]),4,7;
    ~((k:num) = (p:num))
    ==> (real_mul:real->real->real)
        ((real_div:real->real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
         ((real_of_num:num->real)1))
        ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
        ((real_sub:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)((k:num) + 1)))))
        ((real_mul:real->real->real)
         ((real_div:real->real->real)
          ((real_sub:real->real->real) ((real_of_num:num->real)(p:num))
          ((real_of_num:num->real)(k:num)))
         ((real_add:real->real->real) ((real_of_num:num->real)(k:num))
         ((real_of_num:num->real)1)))
        ((real_of_num:num->real)((binom:num#num->num)
                                ((p:num),(k:num))))) =
        (real_mul:real->real->real)
        ((real_div:real->real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
         ((real_of_num:num->real)1))
        ((real_add:real->real->real) ((real_of_num:num->real)(k:num))
        ((real_of_num:num->real)1)))
        ((real_of_num:num->real)((binom:num#num->num)
                                ((p:num),(k:num)))) [8]
    proof
      assume ~((k:num) = (p:num)) [9];
      ~((real_of_num:num->real)(k:num) =
        (real_of_num:num->real)(p:num))
      ==> (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(p:num))
           ((real_of_num:num->real)1))
          ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_add:real->real->real) ((real_of_num:num->real)(k:num))
          ((real_of_num:num->real)1)))))
          ((real_mul:real->real->real)
           ((real_div:real->real->real)
            ((real_sub:real->real->real)
             ((real_of_num:num->real)(p:num))
            ((real_of_num:num->real)(k:num)))
           ((real_add:real->real->real)
            ((real_of_num:num->real)(k:num))
           ((real_of_num:num->real)1)))
          ((real_of_num:num->real)((binom:num#num->num)
                                  ((p:num),(k:num))))) =
          (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(p:num))
           ((real_of_num:num->real)1))
          ((real_add:real->real->real) ((real_of_num:num->real)(k:num))
          ((real_of_num:num->real)1)))
          ((real_of_num:num->real)((binom:num#num->num)
                                  ((p:num),(k:num)))) [10]
        by CONV_TAC REAL_FIELD;
      ~((k:num) = (p:num))
      ==> (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(p:num))
           ((real_of_num:num->real)1))
          ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)((k:num) + 1)))))
          ((real_mul:real->real->real)
           ((real_div:real->real->real)
            ((real_sub:real->real->real)
             ((real_of_num:num->real)(p:num))
            ((real_of_num:num->real)(k:num)))
           ((real_add:real->real->real)
            ((real_of_num:num->real)(k:num))
           ((real_of_num:num->real)1)))
          ((real_of_num:num->real)((binom:num#num->num)
                                  ((p:num),(k:num))))) =
          (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(p:num))
           ((real_of_num:num->real)1))
          ((real_add:real->real->real) ((real_of_num:num->real)(k:num))
          ((real_of_num:num->real)1)))
          ((real_of_num:num->real)((binom:num#num->num)
                                  ((p:num),(k:num)))) [11]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_EQ]),10;
      (real_mul:real->real->real)
      ((real_div:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
       ((real_of_num:num->real)1))
      ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
      ((real_sub:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)((k:num) + 1)))))
      ((real_mul:real->real->real)
       ((real_div:real->real->real)
        ((real_sub:real->real->real) ((real_of_num:num->real)(p:num))
        ((real_of_num:num->real)(k:num)))
       ((real_add:real->real->real) ((real_of_num:num->real)(k:num))
       ((real_of_num:num->real)1)))
      ((real_of_num:num->real)((binom:num#num->num) ((p:num),(k:num))))) =
      (real_mul:real->real->real)
      ((real_div:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
       ((real_of_num:num->real)1))
      ((real_add:real->real->real) ((real_of_num:num->real)(k:num))
      ((real_of_num:num->real)1)))
      ((real_of_num:num->real)((binom:num#num->num) ((p:num),(k:num)))) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),9,11;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [BINOM_REFL]),9,12;
    (if (k:num) = (p:num)
     then (real_of_num:num->real)1
     else (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(p:num))
           ((real_of_num:num->real)1))
          ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)((k:num) + 1)))))
          ((real_mul:real->real->real)
           ((real_div:real->real->real)
            ((real_sub:real->real->real)
             ((real_of_num:num->real)(p:num))
            ((real_of_num:num->real)(k:num)))
           ((real_add:real->real->real)
            ((real_of_num:num->real)(k:num))
           ((real_of_num:num->real)1)))
          ((real_of_num:num->real)((binom:num#num->num)
                                  ((p:num),(k:num)))))) =
    (real_mul:real->real->real)
    ((real_div:real->real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)(p:num))
     ((real_of_num:num->real)1))
    ((real_add:real->real->real) ((real_of_num:num->real)(k:num))
    ((real_of_num:num->real)1)))
    ((real_of_num:num->real)((binom:num#num->num) ((p:num),(k:num)))) [13]
      by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,8;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EQ_ADD_RCANCEL]),13;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [BINOM_TOP_STEP_REAL; BINOM_BOTTOM_STEP_REAL]),2;
|miz}));;

let BINOM_BOTH_STEP = Miz3_inline.prove
 (`!p k. (k + 1) * binom(p + 1,k + 1) = (p + 1) * binom(p,k)`,
  ("@binding:Library/binomial.ml:240:4:BINOM_BOTH_STEP:0", {miz|!(p:num) (k:num). ((k + 1) * binom (p + 1,k + 1) = (p + 1) * binom (p,k))
proof
  forall p k.
      &(k + 1) * &(binom (p + 1,k + 1)) = &(p + 1) * &(binom (p,k)) [sufficient] by (REWRITE_TAC [BINOM_BOTH_STEP_REAL; GSYM REAL_OF_NUM_ADD] THEN CONV_TAC REAL_FIELD);
qed by REWRITE_TAC [GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL], sufficient;
|miz}));;

let BINOM_BOTH_STEP_DOWN = Miz3_inline.prove
 (`!p k. (k = 0 ==> p = 0) ==> k * binom(p,k) = p * binom(p - 1,k - 1)`,
  ("@binding:Library/binomial.ml:246:4:BINOM_BOTH_STEP_DOWN:0", {miz|!(p:num) (k:num).
    ((k:num) = 0 ==> (p:num) = 0)
    ==> (k:num) * (binom:num#num->num) ((p:num),(k:num)) =
        (p:num) * (binom:num#num->num) ((p:num) - 1,(k:num) - 1) [1]
proof
  (0 = 0 ==> 0 = 0)
  ==> 0 * (binom:num#num->num) (0,0) =
      0 * (binom:num#num->num) (0 - 1,0 - 1) [2]
    by SIMP_TAC [BINOM_LT; LT_0; LT_REFL; ARITH];
  !(k:num).
      (((k:num) = 0 ==> 0 = 0)
       ==> (k:num) * (binom:num#num->num) (0,(k:num)) =
           0 * (binom:num#num->num) (0 - 1,(k:num) - 1))
      ==> ((SUC:num->num) (k:num) = 0 ==> 0 = 0)
      ==> (SUC:num->num) (k:num) *
          (binom:num#num->num) (0,(SUC:num->num) (k:num)) =
          0 * (binom:num#num->num) (0 - 1,(SUC:num->num) (k:num) - 1) [3]
  proof
    let k be num;
    assume ((k:num) = 0 ==> 0 = 0)
           ==> (k:num) * (binom:num#num->num) (0,(k:num)) =
               0 * (binom:num#num->num) (0 - 1,(k:num) - 1) [4];
    ((k:num) + 1) * 0 = 0 * (binom:num#num->num) (0,(k:num)) [5]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [MULT_CLAUSES]),4;
    (SUC:num->num) (k:num) * 0 =
    0 * (binom:num#num->num) (0,(SUC:num->num) (k:num) - 1) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SUC_SUB1; ADD1; BINOM_BOTH_STEP]),4,5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [BINOM_LT; LT_0; LT_REFL; ARITH]),4,6;
  !(p:num).
      (!(k:num).
           ((k:num) = 0 ==> (p:num) = 0)
           ==> (k:num) * (binom:num#num->num) ((p:num),(k:num)) =
               (p:num) * (binom:num#num->num) ((p:num) - 1,(k:num) - 1))
      ==> (0 = 0 ==> (SUC:num->num) (p:num) = 0)
      ==> 0 * (binom:num#num->num) ((SUC:num->num) (p:num),0) =
          (SUC:num->num) (p:num) *
          (binom:num#num->num) ((SUC:num->num) (p:num) - 1,0 - 1) [7]
  proof
    let p be num;
    assume !(k:num).
               ((k:num) = 0 ==> (p:num) = 0)
               ==> (k:num) * (binom:num#num->num) ((p:num),(k:num)) =
                   (p:num) *
                   (binom:num#num->num) ((p:num) - 1,(k:num) - 1) [8];
  qed
    by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [BINOM_LT; LT_0; LT_REFL; ARITH]),8;
  !(p:num) (k:num).
      (((k:num) = 0 ==> (SUC:num->num) (p:num) = 0)
       ==> (k:num) *
           (binom:num#num->num) ((SUC:num->num) (p:num),(k:num)) =
           (SUC:num->num) (p:num) *
           (binom:num#num->num)
           ((SUC:num->num) (p:num) - 1,(k:num) - 1))
      ==> (!(k:num).
               ((k:num) = 0 ==> (p:num) = 0)
               ==> (k:num) * (binom:num#num->num) ((p:num),(k:num)) =
                   (p:num) *
                   (binom:num#num->num) ((p:num) - 1,(k:num) - 1))
      ==> ((SUC:num->num) (k:num) = 0 ==> (SUC:num->num) (p:num) = 0)
      ==> (SUC:num->num) (k:num) *
          (binom:num#num->num)
          ((SUC:num->num) (p:num),(SUC:num->num) (k:num)) =
          (SUC:num->num) (p:num) *
          (binom:num#num->num)
          ((SUC:num->num) (p:num) - 1,(SUC:num->num) (k:num) - 1) [9]
  proof
    let p k be num;
    assume ((k:num) = 0 ==> (SUC:num->num) (p:num) = 0)
           ==> (k:num) *
               (binom:num#num->num) ((SUC:num->num) (p:num),(k:num)) =
               (SUC:num->num) (p:num) *
               (binom:num#num->num)
               ((SUC:num->num) (p:num) - 1,(k:num) - 1) [10];
    assume !(k:num).
               ((k:num) = 0 ==> (p:num) = 0)
               ==> (k:num) * (binom:num#num->num) ((p:num),(k:num)) =
                   (p:num) *
                   (binom:num#num->num) ((p:num) - 1,(k:num) - 1) [11];
    ((SUC:num->num) (k:num) = 0 ==> (SUC:num->num) (p:num) = 0)
    ==> (SUC:num->num) (k:num) *
        (binom:num#num->num)
        ((SUC:num->num) (p:num),(SUC:num->num) (k:num)) =
        (SUC:num->num) (p:num) *
        (binom:num#num->num)
        ((SUC:num->num) (p:num) - 1,(SUC:num->num) (k:num) - 1) [12]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [SUC_SUB1; ADD1; BINOM_BOTH_STEP]),11,10;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [BINOM_LT; LT_0; LT_REFL; ARITH]),11,10,12;
qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT INDUCT_TAC),2,3,7,9;
|miz}));;

let BINOM = Miz3_inline.prove
 (`!n k. binom(n,k) =
            if k <= n then FACT(n) DIV (FACT(n - k) * FACT(k))
            else 0`,
  ("@binding:Library/binomial.ml:253:4:BINOM:0", {miz|!(n:num) (k:num). (binom (n,k) =
(if k <= n then FACT n DIV (FACT (n - k) * FACT k) else 0))
proof
  let n k be num;
  now [first]
    assume k <= n [hyp];
    thus binom (n,k) = FACT n DIV (FACT (n - k) * FACT k)
    proof
      FACT n DIV (FACT (n - k) * FACT k) = binom (n,k) [sufficient]
      proof
        exists r.
            FACT n = binom (n,k) * FACT (n - k) * FACT k + r /\
            r < FACT (n - k) * FACT k [sufficient2]
        proof
          take 0;
          FACT n = binom (n,k) * FACT (n - k) * FACT k [sufficient3]
          proof
            now [sufficient4]
              let d be num;
              thus FACT (k + d) = binom (k + d,k) * FACT ((k + d) - k) * FACT k
              proof
                FACT (d + k) = binom (d + k,k) * FACT ((d + k) - k) * FACT k [sufficient5] by (REWRITE_TAC [GSYM BINOM_FACT; ADD_SUB] THEN REWRITE_TAC [MULT_AC]);
              qed by ONCE_REWRITE_TAC [ADD_SYM], sufficient5;
            end;
          qed by FIRST_X_ASSUM ((o) (CHOOSE_THEN SUBST1_TAC) (GEN_REWRITE_RULE I [LE_EXISTS])), hyp, sufficient4;
        qed by SIMP_TAC [LT_MULT; FACT_LT; ADD_CLAUSES], hyp, sufficient3;
      qed by MATCH_MP_TAC DIV_UNIQ, sufficient2;
    qed by CONV_TAC SYM_CONV, hyp, sufficient;
  end;
  now [second]
    assume ~(k <= n) [hyp2];
    thus binom (n,k) = 0 by ASM_SIMP_TAC [BINOM_EQ_0; GSYM NOT_LE], hyp2;
  end;
qed by COND_CASES_TAC, first, second;
|miz}));;

let DIVIDES_GCD_BINOM = Miz3_inline.prove
 (`!n k. n divides gcd(n,k) * binom(n,k)`,
  ("@binding:Library/binomial.ml:265:4:DIVIDES_GCD_BINOM:0", {miz|!(n:num) (k:num).
    (num_divides:num->num->bool) (n:num)
    ((num_gcd:num#num->num) ((n:num),(k:num)) *
     (binom:num#num->num) ((n:num),(k:num))) [1]
proof
  let n k be num;
  (k:num) = 0
  ==> (num_divides:num->num->bool) (n:num)
      ((num_gcd:num#num->num) ((n:num),(k:num)) *
       (binom:num#num->num) ((n:num),(k:num))) [2]
  proof
    assume (k:num) = 0 [3];
    (num_divides:num->num->bool) (n:num)
    ((num_gcd:num#num->num) ((n:num),0) *
     (binom:num#num->num) ((n:num),0)) [4]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC NUMBER_RULE),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,4;
  ~((k:num) = 0)
  ==> (num_divides:num->num->bool) (n:num)
      ((num_gcd:num#num->num) ((n:num),(k:num)) *
       (binom:num#num->num) ((n:num),(k:num))) [5]
  proof
    assume ~((k:num) = 0) [6];
    ~((k:num) = 0)
    ==> (k:num) * (binom:num#num->num) ((n:num),(k:num)) =
        (n:num) * (binom:num#num->num) ((n:num) - 1,(k:num) - 1)
    ==> (num_divides:num->num->bool) (n:num)
        ((num_gcd:num#num->num) ((n:num),(k:num)) *
         (binom:num#num->num) ((n:num),(k:num))) [7]
      by CONV_TAC NUMBER_RULE;
    (k:num) * (binom:num#num->num) ((n:num),(k:num)) =
    (n:num) * (binom:num#num->num) ((n:num) - 1,(k:num) - 1)
    ==> (num_divides:num->num->bool) (n:num)
        ((num_gcd:num#num->num) ((n:num),(k:num)) *
         (binom:num#num->num) ((n:num),(k:num))) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),6,7;
    (((k:num) = 0 ==> (n:num) = 0)
     ==> (k:num) * (binom:num#num->num) ((n:num),(k:num)) =
         (n:num) * (binom:num#num->num) ((n:num) - 1,(k:num) - 1))
    ==> (num_divides:num->num->bool) (n:num)
        ((num_gcd:num#num->num) ((n:num),(k:num)) *
         (binom:num#num->num) ((n:num),(k:num))) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),6,8;
    (num_divides:num->num->bool) (n:num)
    ((num_gcd:num#num->num) ((n:num),(k:num)) *
     (binom:num#num->num) ((n:num),(k:num))) [10] by MIZ3_HOL_BRANCHES [""] 1 (W
  ((o)
     ((o)
        ((o)
           ((o) MP_TAC
              (PART_MATCH ((o) ((o) rand lhand) rand) BINOM_BOTH_STEP_DOWN))
           rand) rand) snd)),6,9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),6,10;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "k = 0")),2,5;
|miz}));;

let DIVIDES_COPRIME_BINOM = Miz3_inline.prove
 (`!n k. coprime(n,k) ==> n divides binom (n,k)`,
  ("@binding:Library/binomial.ml:273:4:DIVIDES_COPRIME_BINOM:0", {miz|!(n:num) (k:num). (coprime (n,k) ==> n divides binom (n,k)) by MESON_TAC
  [DIVIDES_GCD_BINOM;
  MULT_CLAUSES;
  NUMBER_RULE (parse_term "coprime(n,k) <=> gcd(n,k) = 1")];
|miz}));;

let DIVIDES_PRIME_BINOM = Miz3_inline.prove
 (`!n p. prime p /\ 0 < n /\ n < p ==> p divides binom(p,n)`,
  ("@binding:Library/binomial.ml:278:4:DIVIDES_PRIME_BINOM:0", {miz|!(n:num) (p:num). (prime p /\ 0 < n /\ n < p ==> p divides binom (p,n))
proof
  let n p be num;
  assume prime p /\ 0 < n /\ n < p [hyp];
  prime p [part] by MESON_TAC, hyp;
  0 < n [part2] by MESON_TAC, hyp;
  n < p [part3] by MESON_TAC, hyp;
  coprime (p,n) [sufficient]
  proof
    cases;
    suppose p divides n [case_hyp];
    qed by (FIRST_ASSUM ((o) MP_TAC (MATCH_MP DIVIDES_LE)) THEN ASM_ARITH_TAC), part, part2, part3, case_hyp;
    suppose ~(p divides n) [case_hyp2];
    qed by ASM_MESON_TAC [PRIME_COPRIME_EQ_NONDIVISIBLE], part, part2, part3, case_hyp2;
  end;
qed by MATCH_MP_TAC DIVIDES_COPRIME_BINOM, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Additional lemmas.                                                        *)
(* ------------------------------------------------------------------------- *)

let BINOM_SYM = Miz3_inline.prove
 (`!n k. binom(n,n-k) = if k <= n then binom(n,k) else 1`,
  ("@binding:Library/binomial.ml:289:4:BINOM_SYM:0", {miz|!(n:num) (k:num). (binom (n,n - k) = (if k <= n then binom (n,k) else 1))
proof
  let n k be num;
  now [first]
    assume k <= n [hyp];
    thus binom (n,n - k) = binom (n,k)
    proof
      (if n - k <= n
       then &(FACT n) / (&(FACT (n - (n - k))) * &(FACT (n - k)))
       else &0) =
      (if k <= n then &(FACT n) / (&(FACT (n - k)) * &(FACT k)) else &0) [sufficient]
      proof
        &(FACT n) / (&(FACT (n - (n - k))) * &(FACT (n - k))) =
        &(FACT n) / (&(FACT (n - k)) * &(FACT k)) [sufficient2] by (ASM_SIMP_TAC [ARITH_RULE (parse_term "k:num <= n ==> n - (n - k) = k")] THEN REWRITE_TAC [REAL_OF_NUM_MUL; MULT_SYM]), hyp;
      qed by ASM_REWRITE_TAC [ARITH_RULE (parse_term "n - k:num <= n")], hyp, sufficient2;
    qed by REWRITE_TAC [GSYM REAL_OF_NUM_EQ; REAL_OF_NUM_BINOM], sufficient;
  end;
  now [second]
    assume ~(k <= n) [hyp2];
    thus binom (n,n - k) = 1 by ASM_SIMP_TAC [binom; ARITH_RULE (parse_term "~(k <= n) ==> n - k = 0")], hyp2;
  end;
qed by COND_CASES_TAC, first, second;
|miz}));;

let BINOM_MUL_SHIFT = Miz3_inline.prove
 (`!m n k. k <= m
           ==> binom(n,m) * binom(m,k) = binom(n,k) * binom(n - k,m - k)`,
  ("@binding:Library/binomial.ml:298:4:BINOM_MUL_SHIFT:0", {miz|!(m:num) (n:num) (k:num).
    (k:num) <= (m:num)
    ==> (binom:num#num->num) ((n:num),(m:num)) *
        (binom:num#num->num) ((m:num),(k:num)) =
        (binom:num#num->num) ((n:num),(k:num)) *
        (binom:num#num->num) ((n:num) - (k:num),(m:num) - (k:num)) [1]
proof
  !(n:num) (m:num) (k:num).
      (k:num) <= (m:num)
      ==> (binom:num#num->num) ((n:num),(m:num)) *
          (binom:num#num->num) ((m:num),(k:num)) =
          (binom:num#num->num) ((n:num),(k:num)) *
          (binom:num#num->num) ((n:num) - (k:num),(m:num) - (k:num)) [2]
  proof
    let n m k be num;
    assume (k:num) <= (m:num) [3];
    (n:num) < (m:num)
    ==> (real_mul:real->real->real)
        (if (m:num) <= (n:num)
         then (real_div:real->real->real)
              ((real_of_num:num->real)((FACT:num->num) (n:num)))
              ((real_mul:real->real->real)
               ((real_of_num:num->real)((FACT:num->num)
                                       ((n:num) - (m:num))))
              ((real_of_num:num->real)((FACT:num->num) (m:num))))
         else (real_of_num:num->real)0)
        (if (k:num) <= (m:num)
         then (real_div:real->real->real)
              ((real_of_num:num->real)((FACT:num->num) (m:num)))
              ((real_mul:real->real->real)
               ((real_of_num:num->real)((FACT:num->num)
                                       ((m:num) - (k:num))))
              ((real_of_num:num->real)((FACT:num->num) (k:num))))
         else (real_of_num:num->real)0) =
        (real_mul:real->real->real)
        (if (k:num) <= (n:num)
         then (real_div:real->real->real)
              ((real_of_num:num->real)((FACT:num->num) (n:num)))
              ((real_mul:real->real->real)
               ((real_of_num:num->real)((FACT:num->num)
                                       ((n:num) - (k:num))))
              ((real_of_num:num->real)((FACT:num->num) (k:num))))
         else (real_of_num:num->real)0)
        (if (m:num) - (k:num) <= (n:num) - (k:num)
         then (real_div:real->real->real)
              ((real_of_num:num->real)((FACT:num->num)
                                      ((n:num) - (k:num))))
              ((real_mul:real->real->real)
               ((real_of_num:num->real)((FACT:num->num)
                                       ((n:num) -
                                        (k:num) -
                                        ((m:num) - (k:num)))))
              ((real_of_num:num->real)((FACT:num->num)
                                      ((m:num) - (k:num)))))
         else (real_of_num:num->real)0) [4]
    proof
      assume (n:num) < (m:num) [5];
      (m:num) - (k:num) <= (n:num) - (k:num)
      ==> (k:num) <= (n:num)
      ==> (m:num) <= (n:num)
      ==> (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_of_num:num->real)((FACT:num->num) (n:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) - (m:num))))
          ((real_of_num:num->real)((FACT:num->num) (m:num)))))
          ((real_div:real->real->real)
           ((real_of_num:num->real)((FACT:num->num) (m:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((m:num) - (k:num))))
          ((real_of_num:num->real)((FACT:num->num) (k:num))))) =
          (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_of_num:num->real)((FACT:num->num) (n:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) - (k:num))))
          ((real_of_num:num->real)((FACT:num->num) (k:num)))))
          ((real_div:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) - (k:num))))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) -
                                    (k:num) -
                                    ((m:num) - (k:num)))))
          ((real_of_num:num->real)((FACT:num->num) ((m:num) - (k:num)))))) [6]
      proof
        assume (m:num) - (k:num) <= (n:num) - (k:num) [7];
        assume (k:num) <= (n:num) [8];
        assume (m:num) <= (n:num) [9];
        (F:bool) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),3,5,9,8,7;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "F ==> p"))),3,5,9,8,7,10;
      ~((m:num) - (k:num) <= (n:num) - (k:num))
      ==> (k:num) <= (n:num)
      ==> (m:num) <= (n:num)
      ==> (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_of_num:num->real)((FACT:num->num) (n:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) - (m:num))))
          ((real_of_num:num->real)((FACT:num->num) (m:num)))))
          ((real_div:real->real->real)
           ((real_of_num:num->real)((FACT:num->num) (m:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((m:num) - (k:num))))
          ((real_of_num:num->real)((FACT:num->num) (k:num))))) =
          (real_of_num:num->real)0 [11]
      proof
        assume ~((m:num) - (k:num) <= (n:num) - (k:num)) [12];
        assume (k:num) <= (n:num) [13];
        assume (m:num) <= (n:num) [14];
        (F:bool) [15]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),3,5,14,13,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "F ==> p"))),3,5,14,13,12,15;
      ~((k:num) <= (n:num))
      ==> (m:num) <= (n:num)
      ==> (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_of_num:num->real)((FACT:num->num) (n:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) - (m:num))))
          ((real_of_num:num->real)((FACT:num->num) (m:num)))))
          ((real_div:real->real->real)
           ((real_of_num:num->real)((FACT:num->num) (m:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((m:num) - (k:num))))
          ((real_of_num:num->real)((FACT:num->num) (k:num))))) =
          (real_of_num:num->real)0 [16]
      proof
        assume ~((k:num) <= (n:num)) [17];
        assume (m:num) <= (n:num) [18];
        (F:bool) [19]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_ARITH_TAC),3,5,18,17;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "F ==> p"))),3,5,18,17,19;
      (m:num) - (k:num) <= (n:num) - (k:num)
      ==> (k:num) <= (n:num)
      ==> ~((m:num) <= (n:num))
      ==> (real_of_num:num->real)0 =
          (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_of_num:num->real)((FACT:num->num) (n:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) - (k:num))))
          ((real_of_num:num->real)((FACT:num->num) (k:num)))))
          ((real_div:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) - (k:num))))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) -
                                    (k:num) -
                                    ((m:num) - (k:num)))))
          ((real_of_num:num->real)((FACT:num->num) ((m:num) - (k:num)))))) [20]
      proof
        assume (m:num) - (k:num) <= (n:num) - (k:num) [21];
        assume (k:num) <= (n:num) [22];
        assume ~((m:num) <= (n:num)) [23];
        (F:bool) [24]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),3,5,23,22,21;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "F ==> p"))),3,5,23,22,21,24;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 4 (REPEAT
  (then_ COND_CASES_TAC (ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO]))),3,5,6,11,16,20;
    ~((n:num) < (m:num))
    ==> (real_mul:real->real->real)
        (if (m:num) <= (n:num)
         then (real_div:real->real->real)
              ((real_of_num:num->real)((FACT:num->num) (n:num)))
              ((real_mul:real->real->real)
               ((real_of_num:num->real)((FACT:num->num)
                                       ((n:num) - (m:num))))
              ((real_of_num:num->real)((FACT:num->num) (m:num))))
         else (real_of_num:num->real)0)
        (if (k:num) <= (m:num)
         then (real_div:real->real->real)
              ((real_of_num:num->real)((FACT:num->num) (m:num)))
              ((real_mul:real->real->real)
               ((real_of_num:num->real)((FACT:num->num)
                                       ((m:num) - (k:num))))
              ((real_of_num:num->real)((FACT:num->num) (k:num))))
         else (real_of_num:num->real)0) =
        (real_mul:real->real->real)
        (if (k:num) <= (n:num)
         then (real_div:real->real->real)
              ((real_of_num:num->real)((FACT:num->num) (n:num)))
              ((real_mul:real->real->real)
               ((real_of_num:num->real)((FACT:num->num)
                                       ((n:num) - (k:num))))
              ((real_of_num:num->real)((FACT:num->num) (k:num))))
         else (real_of_num:num->real)0)
        (if (m:num) - (k:num) <= (n:num) - (k:num)
         then (real_div:real->real->real)
              ((real_of_num:num->real)((FACT:num->num)
                                      ((n:num) - (k:num))))
              ((real_mul:real->real->real)
               ((real_of_num:num->real)((FACT:num->num)
                                       ((n:num) -
                                        (k:num) -
                                        ((m:num) - (k:num)))))
              ((real_of_num:num->real)((FACT:num->num)
                                      ((m:num) - (k:num)))))
         else (real_of_num:num->real)0) [25]
    proof
      assume ~((n:num) < (m:num)) [26];
      (m:num) - (k:num) <= (n:num) - (k:num)
      ==> (k:num) <= (n:num)
      ==> (k:num) <= (m:num)
      ==> (m:num) <= (n:num)
      ==> (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_of_num:num->real)((FACT:num->num) (n:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) - (m:num))))
          ((real_of_num:num->real)((FACT:num->num) (m:num)))))
          ((real_div:real->real->real)
           ((real_of_num:num->real)((FACT:num->num) (m:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((m:num) - (k:num))))
          ((real_of_num:num->real)((FACT:num->num) (k:num))))) =
          (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_of_num:num->real)((FACT:num->num) (n:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) - (k:num))))
          ((real_of_num:num->real)((FACT:num->num) (k:num)))))
          ((real_div:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) - (k:num))))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) -
                                    (k:num) -
                                    ((m:num) - (k:num)))))
          ((real_of_num:num->real)((FACT:num->num) ((m:num) - (k:num)))))) [27]
      proof
        assume (m:num) - (k:num) <= (n:num) - (k:num) [28];
        assume (k:num) <= (n:num) [29];
        assume (k:num) <= (m:num) [30];
        assume (m:num) <= (n:num) [31];
        ~((real_of_num:num->real)((FACT:num->num) ((m:num) - (k:num))) =
          (real_of_num:num->real)0)
        ==> ~((real_of_num:num->real)((FACT:num->num)
                                     ((n:num) - (k:num))) =
              (real_of_num:num->real)0)
        ==> ~((real_of_num:num->real)((FACT:num->num)
                                     ((n:num) - (m:num))) =
              (real_of_num:num->real)0)
        ==> ~((real_of_num:num->real)((FACT:num->num) (m:num)) =
              (real_of_num:num->real)0)
        ==> ~((real_of_num:num->real)((FACT:num->num) (n:num)) =
              (real_of_num:num->real)0)
        ==> (real_mul:real->real->real)
            ((real_div:real->real->real)
             ((real_of_num:num->real)((FACT:num->num) (n:num)))
            ((real_mul:real->real->real)
             ((real_of_num:num->real)((FACT:num->num)
                                     ((n:num) - (m:num))))
            ((real_of_num:num->real)((FACT:num->num) (m:num)))))
            ((real_div:real->real->real)
             ((real_of_num:num->real)((FACT:num->num) (m:num)))
            ((real_mul:real->real->real)
             ((real_of_num:num->real)((FACT:num->num)
                                     ((m:num) - (k:num))))
            ((real_of_num:num->real)((FACT:num->num) (k:num))))) =
            (real_mul:real->real->real)
            ((real_div:real->real->real)
             ((real_of_num:num->real)((FACT:num->num) (n:num)))
            ((real_mul:real->real->real)
             ((real_of_num:num->real)((FACT:num->num)
                                     ((n:num) - (k:num))))
            ((real_of_num:num->real)((FACT:num->num) (k:num)))))
            ((real_div:real->real->real)
             ((real_of_num:num->real)((FACT:num->num)
                                     ((n:num) - (k:num))))
            ((real_mul:real->real->real)
             ((real_of_num:num->real)((FACT:num->num)
                                     ((n:num) - (m:num))))
            ((real_of_num:num->real)((FACT:num->num)
                                    ((m:num) - (k:num)))))) [32]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (CONV_TAC REAL_FIELD),30,31,31,30,29,28;
        ~((FACT:num->num) ((m:num) - (k:num)) = 0)
        ==> ~((FACT:num->num) ((n:num) - (k:num)) = 0)
        ==> ~((FACT:num->num) ((n:num) - (m:num)) = 0)
        ==> ~((FACT:num->num) (m:num) = 0)
        ==> ~((FACT:num->num) (n:num) = 0)
        ==> (real_mul:real->real->real)
            ((real_div:real->real->real)
             ((real_of_num:num->real)((FACT:num->num) (n:num)))
            ((real_mul:real->real->real)
             ((real_of_num:num->real)((FACT:num->num)
                                     ((n:num) - (m:num))))
            ((real_of_num:num->real)((FACT:num->num) (m:num)))))
            ((real_div:real->real->real)
             ((real_of_num:num->real)((FACT:num->num) (m:num)))
            ((real_mul:real->real->real)
             ((real_of_num:num->real)((FACT:num->num)
                                     ((m:num) - (k:num))))
            ((real_of_num:num->real)((FACT:num->num) (k:num))))) =
            (real_mul:real->real->real)
            ((real_div:real->real->real)
             ((real_of_num:num->real)((FACT:num->num) (n:num)))
            ((real_mul:real->real->real)
             ((real_of_num:num->real)((FACT:num->num)
                                     ((n:num) - (k:num))))
            ((real_of_num:num->real)((FACT:num->num) (k:num)))))
            ((real_div:real->real->real)
             ((real_of_num:num->real)((FACT:num->num)
                                     ((n:num) - (k:num))))
            ((real_mul:real->real->real)
             ((real_of_num:num->real)((FACT:num->num)
                                     ((n:num) - (m:num))))
            ((real_of_num:num->real)((FACT:num->num)
                                    ((m:num) - (k:num)))))) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_EQ]),30,31,31,30,29,28,32;
        (real_mul:real->real->real)
        ((real_div:real->real->real)
         ((real_of_num:num->real)((FACT:num->num) (n:num)))
        ((real_mul:real->real->real)
         ((real_of_num:num->real)((FACT:num->num) ((n:num) - (m:num))))
        ((real_of_num:num->real)((FACT:num->num) (m:num)))))
        ((real_div:real->real->real)
         ((real_of_num:num->real)((FACT:num->num) (m:num)))
        ((real_mul:real->real->real)
         ((real_of_num:num->real)((FACT:num->num) ((m:num) - (k:num))))
        ((real_of_num:num->real)((FACT:num->num) (k:num))))) =
        (real_mul:real->real->real)
        ((real_div:real->real->real)
         ((real_of_num:num->real)((FACT:num->num) (n:num)))
        ((real_mul:real->real->real)
         ((real_of_num:num->real)((FACT:num->num) ((n:num) - (k:num))))
        ((real_of_num:num->real)((FACT:num->num) (k:num)))))
        ((real_div:real->real->real)
         ((real_of_num:num->real)((FACT:num->num) ((n:num) - (k:num))))
        ((real_mul:real->real->real)
         ((real_of_num:num->real)((FACT:num->num) ((n:num) - (m:num))))
        ((real_of_num:num->real)((FACT:num->num) ((m:num) - (k:num)))))) [34] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY ((o) MP_TAC (C SPEC FACT_NZ))
  [parse_term "n:num";
  parse_term "m:num";
  parse_term "n - m:num";
  parse_term "n - k:num";
  parse_term "m - k:num"]),30,31,31,30,29,28,33;
        (real_mul:real->real->real)
        ((real_div:real->real->real)
         ((real_of_num:num->real)((FACT:num->num) (n:num)))
        ((real_mul:real->real->real)
         ((real_of_num:num->real)((FACT:num->num) ((n:num) - (m:num))))
        ((real_of_num:num->real)((FACT:num->num) (m:num)))))
        ((real_div:real->real->real)
         ((real_of_num:num->real)((FACT:num->num) (m:num)))
        ((real_mul:real->real->real)
         ((real_of_num:num->real)((FACT:num->num) ((m:num) - (k:num))))
        ((real_of_num:num->real)((FACT:num->num) (k:num))))) =
        (real_mul:real->real->real)
        ((real_div:real->real->real)
         ((real_of_num:num->real)((FACT:num->num) (n:num)))
        ((real_mul:real->real->real)
         ((real_of_num:num->real)((FACT:num->num) ((n:num) - (k:num))))
        ((real_of_num:num->real)((FACT:num->num) (k:num)))))
        ((real_div:real->real->real)
         ((real_of_num:num->real)((FACT:num->num) ((n:num) - (k:num))))
        ((real_mul:real->real->real)
         ((real_of_num:num->real)((FACT:num->num)
                                 ((n:num) -
                                  (k:num) -
                                  ((m:num) - (k:num)))))
        ((real_of_num:num->real)((FACT:num->num) ((m:num) - (k:num)))))) [35]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [ARITH_RULE
     (parse_term "k:num <= m /\\ m <= n ==> n - k - (m - k) = n - m")]),30,31,31,30,29,28,34;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [NOT_LT])),30,26,31,30,29,28,35;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT
  (thenl_ COND_CASES_TAC
     [ALL_TAC;
     then_ (MATCH_MP_TAC (TAUT (parse_term "F ==> p"))) ASM_ARITH_TAC])),3,26,27;
    (real_mul:real->real->real)
    (if (m:num) <= (n:num)
     then (real_div:real->real->real)
          ((real_of_num:num->real)((FACT:num->num) (n:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) - (m:num))))
          ((real_of_num:num->real)((FACT:num->num) (m:num))))
     else (real_of_num:num->real)0)
    (if (k:num) <= (m:num)
     then (real_div:real->real->real)
          ((real_of_num:num->real)((FACT:num->num) (m:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((m:num) - (k:num))))
          ((real_of_num:num->real)((FACT:num->num) (k:num))))
     else (real_of_num:num->real)0) =
    (real_mul:real->real->real)
    (if (k:num) <= (n:num)
     then (real_div:real->real->real)
          ((real_of_num:num->real)((FACT:num->num) (n:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) - (k:num))))
          ((real_of_num:num->real)((FACT:num->num) (k:num))))
     else (real_of_num:num->real)0)
    (if (m:num) - (k:num) <= (n:num) - (k:num)
     then (real_div:real->real->real)
          ((real_of_num:num->real)((FACT:num->num) ((n:num) - (k:num))))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((FACT:num->num)
                                   ((n:num) -
                                    (k:num) -
                                    ((m:num) - (k:num)))))
          ((real_of_num:num->real)((FACT:num->num) ((m:num) - (k:num)))))
     else (real_of_num:num->real)0) [36]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n:num < m")),3,4,25;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL; REAL_OF_NUM_BINOM]),3,36;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let APPELL_SEQUENCE = Miz3_inline.prove
 (`!c n x y. sum (0..n)
               (\k.  &(binom(n,k)) *
                     sum(0..k)
                        (\l. &(binom(k,l)) * c l * x pow (k - l)) *
                     y pow (n - k)) =
           sum (0..n) (\k. &(binom(n,k)) * c k * (x + y) pow (n - k))`,
  ("@binding:Library/binomial.ml:316:4:APPELL_SEQUENCE:0", {miz|!(c:num->real) (n:num) (x:real) (y:real). (sum (0..n)
(\k.
     &(binom (n,k)) *
     sum (0..k) (\l. &(binom (k,l)) * c l * x pow (k - l)) *
     y pow (n - k)) =
sum (0..n) (\k. &(binom (n,k)) * c k * (x + y) pow (n - k)))
proof
  let c be num->real;
  let n be num;
  let x y be real;
  sum (0..n)
  (\k.
       &(binom (n,k)) *
       sum (0..k) (\l. &(binom (k,l)) * c l * x pow (k - l)) *
       y pow (n - k)) =
  sum (0..n)
  (\k.
       &(binom (n,k)) *
       c k *
       sum (0..n - k)
       (\k'. &(binom (n - k,k')) * x pow k' * y pow (n - k - k'))) [sufficient]
  proof
    sum (0..n)
    (\k.
         sum (0..k)
         (\x'.
              &(binom (n,k)) *
              (&(binom (k,x')) * c x' * x pow (k - x')) *
              y pow (n - k))) =
    sum (0..n)
    (\k.
         sum (0..n - k)
         (\x'.
              &(binom (n,k)) *
              c k *
              &(binom (n - k,x')) *
              x pow x' *
              y pow (n - k - x'))) [sufficient2]
    proof
      sum {k,j | k IN 0..n /\ j IN 0..k}
      (\(k,j).
           &(binom (n,k)) *
           (&(binom (k,j)) * c j * x pow (k - j)) *
           y pow (n - k)) =
      sum {k,j | k IN 0..n /\ j IN 0..n - k}
      (\(k,j).
           &(binom (n,k)) *
           c k *
           &(binom (n - k,j)) *
           x pow j *
           y pow (n - k - j)) [sufficient3]
      proof
        (((?) :((num#num->num#num)->bool)->bool)
         (\(h :num#num->num#num).
          (((?) :((num#num->num#num)->bool)->bool)
           (\(k :num#num->num#num).
            ((((/\) :bool->bool->bool)
              (((!) :(num#num->bool)->bool)
               (\(y :num#num).
                ((((==>) :bool->bool->bool)
                  ((((IN) :num#num->(num#num->bool)->bool) (y :num#num))
                   ((GSPEC :(num#num->bool)->num#num->bool)
                    (\(v :num#num).
                     (((?) :(num->bool)->bool)
                      (\(k :num).
                       (((?) :(num->bool)->bool)
                        (\(j :num).
                         ((((SETSPEC :num#num->bool->num#num->bool)
                            (v :num#num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (k :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num) (_0 :num))) (n :num))))
                            ((((IN) :num->(num->bool)->bool) (j :num))
                             ((((..) :num->num->num->bool)
                               ((NUMERAL :num->num) (_0 :num)))
                              ((((-) :num->num->num) (n :num)) (k :num))))))
                          ((((,) :num->num->num#num) (k :num)) (j :num)))))))))))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num#num->(num#num->bool)->bool)
                     ((k :num#num->num#num) (y :num#num)))
                    ((GSPEC :(num#num->bool)->num#num->bool)
                     (\(v :num#num).
                      (((?) :(num->bool)->bool)
                       (\(k :num).
                        (((?) :(num->bool)->bool)
                         (\(j :num).
                          ((((SETSPEC :num#num->bool->num#num->bool)
                             (v :num#num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool) (k :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num) (_0 :num))) (n :num))))
                             ((((IN) :num->(num->bool)->bool) (j :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num) (_0 :num))) (k :num)))))
                           ((((,) :num->num->num#num) (k :num)) (j :num)))))))))))
                  ((((=) :num#num->num#num->bool)
                    ((h :num#num->num#num)
                     ((k :num#num->num#num) (y :num#num)))) (y :num#num)))))))
             (((!) :(num#num->bool)->bool)
              (\(x' :num#num).
               ((((==>) :bool->bool->bool)
                 ((((IN) :num#num->(num#num->bool)->bool) (x' :num#num))
                  ((GSPEC :(num#num->bool)->num#num->bool)
                   (\(v :num#num).
                    (((?) :(num->bool)->bool)
                     (\(k :num).
                      (((?) :(num->bool)->bool)
                       (\(j :num).
                        ((((SETSPEC :num#num->bool->num#num->bool)
                           (v :num#num))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (k :num))
                             ((((..) :num->num->num->bool)
                               ((NUMERAL :num->num) (_0 :num))) (n :num))))
                           ((((IN) :num->(num->bool)->bool) (j :num))
                            ((((..) :num->num->num->bool)
                              ((NUMERAL :num->num) (_0 :num))) (k :num)))))
                         ((((,) :num->num->num#num) (k :num)) (j :num)))))))))))
                ((((/\) :bool->bool->bool)
                  ((((IN) :num#num->(num#num->bool)->bool)
                    ((h :num#num->num#num) (x' :num#num)))
                   ((GSPEC :(num#num->bool)->num#num->bool)
                    (\(v :num#num).
                     (((?) :(num->bool)->bool)
                      (\(k :num).
                       (((?) :(num->bool)->bool)
                        (\(j :num).
                         ((((SETSPEC :num#num->bool->num#num->bool)
                            (v :num#num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (k :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num) (_0 :num))) (n :num))))
                            ((((IN) :num->(num->bool)->bool) (j :num))
                             ((((..) :num->num->num->bool)
                               ((NUMERAL :num->num) (_0 :num)))
                              ((((-) :num->num->num) (n :num)) (k :num))))))
                          ((((,) :num->num->num#num) (k :num)) (j :num)))))))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num#num->num#num->bool)
                     ((k :num#num->num#num)
                      ((h :num#num->num#num) (x' :num#num)))) (x' :num#num)))
                  ((((=) :real->real->bool)
                    (((GABS :((num#num->real)->bool)->num#num->real)
                      (\(f :num#num->real).
                       (((!) :(num->bool)->bool)
                        (\(k :num).
                         (((!) :(num->bool)->bool)
                          (\(j :num).
                           (((GEQ :real->real->bool)
                             ((f :num#num->real)
                              ((((,) :num->num->num#num) (k :num)) (j :num))))
                            (((real_mul :real->real->real)
                              ((real_of_num :num->real)
                               ((binom :num#num->num)
                                ((((,) :num->num->num#num) (n :num)) (k :num)))))
                             (((real_mul :real->real->real)
                               ((c :num->real) (k :num)))
                              (((real_mul :real->real->real)
                                ((real_of_num :num->real)
                                 ((binom :num#num->num)
                                  ((((,) :num->num->num#num)
                                    ((((-) :num->num->num) (n :num)) (k :num)))
                                   (j :num)))))
                               (((real_mul :real->real->real)
                                 (((real_pow :real->num->real) (x :real))
                                  (j :num)))
                                (((real_pow :real->num->real) (y :real))
                                 ((((-) :num->num->num)
                                   ((((-) :num->num->num) (n :num)) (k :num)))
                                  (j :num))))))))))))))
                     ((h :num#num->num#num) (x' :num#num))))
                   (((GABS :((num#num->real)->bool)->num#num->real)
                     (\(f :num#num->real).
                      (((!) :(num->bool)->bool)
                       (\(k :num).
                        (((!) :(num->bool)->bool)
                         (\(j :num).
                          (((GEQ :real->real->bool)
                            ((f :num#num->real)
                             ((((,) :num->num->num#num) (k :num)) (j :num))))
                           (((real_mul :real->real->real)
                             ((real_of_num :num->real)
                              ((binom :num#num->num)
                               ((((,) :num->num->num#num) (n :num)) (k :num)))))
                            (((real_mul :real->real->real)
                              (((real_mul :real->real->real)
                                ((real_of_num :num->real)
                                 ((binom :num#num->num)
                                  ((((,) :num->num->num#num) (k :num))
                                   (j :num)))))
                               (((real_mul :real->real->real)
                                 ((c :num->real) (j :num)))
                                (((real_pow :real->num->real) (x :real))
                                 ((((-) :num->num->num) (k :num)) (j :num))))))
                             (((real_pow :real->num->real) (y :real))
                              ((((-) :num->num->num) (n :num)) (k :num))))))))))))
                    (x' :num#num))))))))))))) [sufficient4]
        proof
          (((?) :((num#num->num#num)->bool)->bool)
           (\(k :num#num->num#num).
            ((((/\) :bool->bool->bool)
              (((!) :(num#num->bool)->bool)
               (\(y :num#num).
                ((((==>) :bool->bool->bool)
                  ((((IN) :num#num->(num#num->bool)->bool) (y :num#num))
                   ((GSPEC :(num#num->bool)->num#num->bool)
                    (\(v :num#num).
                     (((?) :(num->bool)->bool)
                      (\(k :num).
                       (((?) :(num->bool)->bool)
                        (\(j :num).
                         ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (k :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num) (_0 :num))) (n :num))))
                            ((((IN) :num->(num->bool)->bool) (j :num))
                             ((((..) :num->num->num->bool)
                               ((NUMERAL :num->num) (_0 :num)))
                              ((((-) :num->num->num) (n :num)) (k :num))))))
                          ((((,) :num->num->num#num) (k :num)) (j :num)))))))))))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num#num->(num#num->bool)->bool)
                     ((k :num#num->num#num) (y :num#num)))
                    ((GSPEC :(num#num->bool)->num#num->bool)
                     (\(v :num#num).
                      (((?) :(num->bool)->bool)
                       (\(k :num).
                        (((?) :(num->bool)->bool)
                         (\(j :num).
                          ((((SETSPEC :num#num->bool->num#num->bool)
                             (v :num#num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool) (k :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num) (_0 :num))) (n :num))))
                             ((((IN) :num->(num->bool)->bool) (j :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num) (_0 :num))) (k :num)))))
                           ((((,) :num->num->num#num) (k :num)) (j :num)))))))))))
                  ((((=) :num#num->num#num->bool)
                    (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                      (\(f :num#num->num#num).
                       (((!) :(num->bool)->bool)
                        (\(x :num).
                         (((!) :(num->bool)->bool)
                          (\(y :num).
                           (((GEQ :num#num->num#num->bool)
                             ((f :num#num->num#num)
                              ((((,) :num->num->num#num) (x :num)) (y :num))))
                            ((((,) :num->num->num#num) (y :num))
                             ((((-) :num->num->num) (x :num)) (y :num))))))))))
                     ((k :num#num->num#num) (y :num#num)))) (y :num#num)))))))
             (((!) :(num#num->bool)->bool)
              (\(x' :num#num).
               ((((==>) :bool->bool->bool)
                 ((((IN) :num#num->(num#num->bool)->bool) (x' :num#num))
                  ((GSPEC :(num#num->bool)->num#num->bool)
                   (\(v :num#num).
                    (((?) :(num->bool)->bool)
                     (\(k :num).
                      (((?) :(num->bool)->bool)
                       (\(j :num).
                        ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (k :num))
                             ((((..) :num->num->num->bool)
                               ((NUMERAL :num->num) (_0 :num))) (n :num))))
                           ((((IN) :num->(num->bool)->bool) (j :num))
                            ((((..) :num->num->num->bool)
                              ((NUMERAL :num->num) (_0 :num))) (k :num)))))
                         ((((,) :num->num->num#num) (k :num)) (j :num)))))))))))
                ((((/\) :bool->bool->bool)
                  ((((IN) :num#num->(num#num->bool)->bool)
                    (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                      (\(f :num#num->num#num).
                       (((!) :(num->bool)->bool)
                        (\(x :num).
                         (((!) :(num->bool)->bool)
                          (\(y :num).
                           (((GEQ :num#num->num#num->bool)
                             ((f :num#num->num#num)
                              ((((,) :num->num->num#num) (x :num)) (y :num))))
                            ((((,) :num->num->num#num) (y :num))
                             ((((-) :num->num->num) (x :num)) (y :num))))))))))
                     (x' :num#num)))
                   ((GSPEC :(num#num->bool)->num#num->bool)
                    (\(v :num#num).
                     (((?) :(num->bool)->bool)
                      (\(k :num).
                       (((?) :(num->bool)->bool)
                        (\(j :num).
                         ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (k :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num) (_0 :num))) (n :num))))
                            ((((IN) :num->(num->bool)->bool) (j :num))
                             ((((..) :num->num->num->bool)
                               ((NUMERAL :num->num) (_0 :num)))
                              ((((-) :num->num->num) (n :num)) (k :num))))))
                          ((((,) :num->num->num#num) (k :num)) (j :num)))))))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num#num->num#num->bool)
                     ((k :num#num->num#num)
                      (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                        (\(f :num#num->num#num).
                         (((!) :(num->bool)->bool)
                          (\(x :num).
                           (((!) :(num->bool)->bool)
                            (\(y :num).
                             (((GEQ :num#num->num#num->bool)
                               ((f :num#num->num#num)
                                ((((,) :num->num->num#num) (x :num)) (y :num))))
                              ((((,) :num->num->num#num) (y :num))
                               ((((-) :num->num->num) (x :num)) (y :num))))))))))
                       (x' :num#num)))) (x' :num#num)))
                  ((((=) :real->real->bool)
                    (((GABS :((num#num->real)->bool)->num#num->real)
                      (\(f :num#num->real).
                       (((!) :(num->bool)->bool)
                        (\(k :num).
                         (((!) :(num->bool)->bool)
                          (\(j :num).
                           (((GEQ :real->real->bool)
                             ((f :num#num->real)
                              ((((,) :num->num->num#num) (k :num)) (j :num))))
                            (((real_mul :real->real->real)
                              ((real_of_num :num->real)
                               ((binom :num#num->num)
                                ((((,) :num->num->num#num) (n :num)) (k :num)))))
                             (((real_mul :real->real->real)
                               ((c :num->real) (k :num)))
                              (((real_mul :real->real->real)
                                ((real_of_num :num->real)
                                 ((binom :num#num->num)
                                  ((((,) :num->num->num#num)
                                    ((((-) :num->num->num) (n :num)) (k :num)))
                                   (j :num)))))
                               (((real_mul :real->real->real)
                                 (((real_pow :real->num->real) (x :real))
                                  (j :num)))
                                (((real_pow :real->num->real) (y :real))
                                 ((((-) :num->num->num)
                                   ((((-) :num->num->num) (n :num)) (k :num)))
                                  (j :num))))))))))))))
                     (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                       (\(f :num#num->num#num).
                        (((!) :(num->bool)->bool)
                         (\(x :num).
                          (((!) :(num->bool)->bool)
                           (\(y :num).
                            (((GEQ :num#num->num#num->bool)
                              ((f :num#num->num#num)
                               ((((,) :num->num->num#num) (x :num)) (y :num))))
                             ((((,) :num->num->num#num) (y :num))
                              ((((-) :num->num->num) (x :num)) (y :num))))))))))
                      (x' :num#num))))
                   (((GABS :((num#num->real)->bool)->num#num->real)
                     (\(f :num#num->real).
                      (((!) :(num->bool)->bool)
                       (\(k :num).
                        (((!) :(num->bool)->bool)
                         (\(j :num).
                          (((GEQ :real->real->bool)
                            ((f :num#num->real)
                             ((((,) :num->num->num#num) (k :num)) (j :num))))
                           (((real_mul :real->real->real)
                             ((real_of_num :num->real)
                              ((binom :num#num->num)
                               ((((,) :num->num->num#num) (n :num)) (k :num)))))
                            (((real_mul :real->real->real)
                              (((real_mul :real->real->real)
                                ((real_of_num :num->real)
                                 ((binom :num#num->num)
                                  ((((,) :num->num->num#num) (k :num)) (j :num)))))
                               (((real_mul :real->real->real)
                                 ((c :num->real) (j :num)))
                                (((real_pow :real->num->real) (x :real))
                                 ((((-) :num->num->num) (k :num)) (j :num))))))
                             (((real_pow :real->num->real) (y :real))
                              ((((-) :num->num->num) (n :num)) (k :num))))))))))))
                    (x' :num#num))))))))))) [sufficient5]
          proof
            ((((/\) :bool->bool->bool)
              (((!) :(num#num->bool)->bool)
               (\(y :num#num).
                ((((==>) :bool->bool->bool)
                  ((((IN) :num#num->(num#num->bool)->bool) (y :num#num))
                   ((GSPEC :(num#num->bool)->num#num->bool)
                    (\(v :num#num).
                     (((?) :(num->bool)->bool)
                      (\(k :num).
                       (((?) :(num->bool)->bool)
                        (\(j :num).
                         ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (k :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num) (_0 :num))) (n :num))))
                            ((((IN) :num->(num->bool)->bool) (j :num))
                             ((((..) :num->num->num->bool)
                               ((NUMERAL :num->num) (_0 :num)))
                              ((((-) :num->num->num) (n :num)) (k :num))))))
                          ((((,) :num->num->num#num) (k :num)) (j :num)))))))))))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num#num->(num#num->bool)->bool)
                     (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                       (\(f :num#num->num#num).
                        (((!) :(num->bool)->bool)
                         (\(x :num).
                          (((!) :(num->bool)->bool)
                           (\(y :num).
                            (((GEQ :num#num->num#num->bool)
                              ((f :num#num->num#num)
                               ((((,) :num->num->num#num) (x :num)) (y :num))))
                             ((((,) :num->num->num#num)
                               ((((+) :num->num->num) (x :num)) (y :num)))
                              (x :num))))))))) (y :num#num)))
                    ((GSPEC :(num#num->bool)->num#num->bool)
                     (\(v :num#num).
                      (((?) :(num->bool)->bool)
                       (\(k :num).
                        (((?) :(num->bool)->bool)
                         (\(j :num).
                          ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool) (k :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num) (_0 :num))) (n :num))))
                             ((((IN) :num->(num->bool)->bool) (j :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num) (_0 :num))) (k :num)))))
                           ((((,) :num->num->num#num) (k :num)) (j :num)))))))))))
                  ((((=) :num#num->num#num->bool)
                    (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                      (\(f :num#num->num#num).
                       (((!) :(num->bool)->bool)
                        (\(x :num).
                         (((!) :(num->bool)->bool)
                          (\(y :num).
                           (((GEQ :num#num->num#num->bool)
                             ((f :num#num->num#num)
                              ((((,) :num->num->num#num) (x :num)) (y :num))))
                            ((((,) :num->num->num#num) (y :num))
                             ((((-) :num->num->num) (x :num)) (y :num))))))))))
                     (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                       (\(f :num#num->num#num).
                        (((!) :(num->bool)->bool)
                         (\(x :num).
                          (((!) :(num->bool)->bool)
                           (\(y :num).
                            (((GEQ :num#num->num#num->bool)
                              ((f :num#num->num#num)
                               ((((,) :num->num->num#num) (x :num)) (y :num))))
                             ((((,) :num->num->num#num)
                               ((((+) :num->num->num) (x :num)) (y :num)))
                              (x :num))))))))) (y :num#num)))) (y :num#num)))))))
             (((!) :(num#num->bool)->bool)
              (\(x' :num#num).
               ((((==>) :bool->bool->bool)
                 ((((IN) :num#num->(num#num->bool)->bool) (x' :num#num))
                  ((GSPEC :(num#num->bool)->num#num->bool)
                   (\(v :num#num).
                    (((?) :(num->bool)->bool)
                     (\(k :num).
                      (((?) :(num->bool)->bool)
                       (\(j :num).
                        ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (k :num))
                             ((((..) :num->num->num->bool)
                               ((NUMERAL :num->num) (_0 :num))) (n :num))))
                           ((((IN) :num->(num->bool)->bool) (j :num))
                            ((((..) :num->num->num->bool)
                              ((NUMERAL :num->num) (_0 :num))) (k :num)))))
                         ((((,) :num->num->num#num) (k :num)) (j :num)))))))))))
                ((((/\) :bool->bool->bool)
                  ((((IN) :num#num->(num#num->bool)->bool)
                    (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                      (\(f :num#num->num#num).
                       (((!) :(num->bool)->bool)
                        (\(x :num).
                         (((!) :(num->bool)->bool)
                          (\(y :num).
                           (((GEQ :num#num->num#num->bool)
                             ((f :num#num->num#num)
                              ((((,) :num->num->num#num) (x :num)) (y :num))))
                            ((((,) :num->num->num#num) (y :num))
                             ((((-) :num->num->num) (x :num)) (y :num))))))))))
                     (x' :num#num)))
                   ((GSPEC :(num#num->bool)->num#num->bool)
                    (\(v :num#num).
                     (((?) :(num->bool)->bool)
                      (\(k :num).
                       (((?) :(num->bool)->bool)
                        (\(j :num).
                         ((((SETSPEC :num#num->bool->num#num->bool) (v :num#num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (k :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num) (_0 :num))) (n :num))))
                            ((((IN) :num->(num->bool)->bool) (j :num))
                             ((((..) :num->num->num->bool)
                               ((NUMERAL :num->num) (_0 :num)))
                              ((((-) :num->num->num) (n :num)) (k :num))))))
                          ((((,) :num->num->num#num) (k :num)) (j :num)))))))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num#num->num#num->bool)
                     (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                       (\(f :num#num->num#num).
                        (((!) :(num->bool)->bool)
                         (\(x :num).
                          (((!) :(num->bool)->bool)
                           (\(y :num).
                            (((GEQ :num#num->num#num->bool)
                              ((f :num#num->num#num)
                               ((((,) :num->num->num#num) (x :num)) (y :num))))
                             ((((,) :num->num->num#num)
                               ((((+) :num->num->num) (x :num)) (y :num)))
                              (x :num)))))))))
                      (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                        (\(f :num#num->num#num).
                         (((!) :(num->bool)->bool)
                          (\(x :num).
                           (((!) :(num->bool)->bool)
                            (\(y :num).
                             (((GEQ :num#num->num#num->bool)
                               ((f :num#num->num#num)
                                ((((,) :num->num->num#num) (x :num)) (y :num))))
                              ((((,) :num->num->num#num) (y :num))
                               ((((-) :num->num->num) (x :num)) (y :num))))))))))
                       (x' :num#num)))) (x' :num#num)))
                  ((((=) :real->real->bool)
                    (((GABS :((num#num->real)->bool)->num#num->real)
                      (\(f :num#num->real).
                       (((!) :(num->bool)->bool)
                        (\(k :num).
                         (((!) :(num->bool)->bool)
                          (\(j :num).
                           (((GEQ :real->real->bool)
                             ((f :num#num->real)
                              ((((,) :num->num->num#num) (k :num)) (j :num))))
                            (((real_mul :real->real->real)
                              ((real_of_num :num->real)
                               ((binom :num#num->num)
                                ((((,) :num->num->num#num) (n :num)) (k :num)))))
                             (((real_mul :real->real->real)
                               ((c :num->real) (k :num)))
                              (((real_mul :real->real->real)
                                ((real_of_num :num->real)
                                 ((binom :num#num->num)
                                  ((((,) :num->num->num#num)
                                    ((((-) :num->num->num) (n :num)) (k :num)))
                                   (j :num)))))
                               (((real_mul :real->real->real)
                                 (((real_pow :real->num->real) (x :real)) (j :num)))
                                (((real_pow :real->num->real) (y :real))
                                 ((((-) :num->num->num)
                                   ((((-) :num->num->num) (n :num)) (k :num)))
                                  (j :num))))))))))))))
                     (((GABS :((num#num->num#num)->bool)->num#num->num#num)
                       (\(f :num#num->num#num).
                        (((!) :(num->bool)->bool)
                         (\(x :num).
                          (((!) :(num->bool)->bool)
                           (\(y :num).
                            (((GEQ :num#num->num#num->bool)
                              ((f :num#num->num#num)
                               ((((,) :num->num->num#num) (x :num)) (y :num))))
                             ((((,) :num->num->num#num) (y :num))
                              ((((-) :num->num->num) (x :num)) (y :num))))))))))
                      (x' :num#num))))
                   (((GABS :((num#num->real)->bool)->num#num->real)
                     (\(f :num#num->real).
                      (((!) :(num->bool)->bool)
                       (\(k :num).
                        (((!) :(num->bool)->bool)
                         (\(j :num).
                          (((GEQ :real->real->bool)
                            ((f :num#num->real)
                             ((((,) :num->num->num#num) (k :num)) (j :num))))
                           (((real_mul :real->real->real)
                             ((real_of_num :num->real)
                              ((binom :num#num->num)
                               ((((,) :num->num->num#num) (n :num)) (k :num)))))
                            (((real_mul :real->real->real)
                              (((real_mul :real->real->real)
                                ((real_of_num :num->real)
                                 ((binom :num#num->num)
                                  ((((,) :num->num->num#num) (k :num)) (j :num)))))
                               (((real_mul :real->real->real)
                                 ((c :num->real) (j :num)))
                                (((real_pow :real->num->real) (x :real))
                                 ((((-) :num->num->num) (k :num)) (j :num))))))
                             (((real_pow :real->num->real) (y :real))
                              ((((-) :num->num->num) (n :num)) (k :num))))))))))))
                    (x' :num#num))))))))) [sufficient6]
            proof
              (forall k j.
                   k IN 0..n /\ j IN 0..n - k
                   ==> (k + j IN 0..n /\ k IN 0..k + j) /\ k,(k + j) - k = k,j) /\
              (forall k j.
                   k IN 0..n /\ j IN 0..k
                   ==> (j IN 0..n /\ k - j IN 0..n - j) /\
                       j + k - j,j = k,j /\
                       &(binom (n,j)) *
                       c j *
                       &(binom (n - j,k - j)) *
                       x pow (k - j) *
                       y pow (n - j - (k - j)) =
                       &(binom (n,k)) *
                       (&(binom (k,j)) * c j * x pow (k - j)) *
                       y pow (n - k)) [sufficient7]
              proof
                (forall k j.
                     (0 <= k /\ k <= n) /\ 0 <= j /\ j <= n - k
                     ==> ((0 <= k + j /\ k + j <= n) /\ 0 <= k /\ k <= k + j) /\
                         (k + j) - k = j) /\
                (forall k j.
                     (0 <= k /\ k <= n) /\ 0 <= j /\ j <= k
                     ==> ((0 <= j /\ j <= n) /\ 0 <= k - j /\ k - j <= n - j) /\
                         j + k - j = k /\
                         &(binom (n,j)) *
                         c j *
                         &(binom (n - j,k - j)) *
                         x pow (k - j) *
                         y pow (n - j - (k - j)) =
                         &(binom (n,k)) *
                         (&(binom (k,j)) * c j * x pow (k - j)) *
                         y pow (n - k)) [sufficient8]
                proof
                  thus forall k j.
                      (0 <= k /\ k <= n) /\ 0 <= j /\ j <= n - k
                      ==> ((0 <= k + j /\ k + j <= n) /\ 0 <= k /\ k <= k + j) /\
                          (k + j) - k = j by ARITH_TAC;
                  thus forall k j.
                      (0 <= k /\ k <= n) /\ 0 <= j /\ j <= k
                      ==> ((0 <= j /\ j <= n) /\ 0 <= k - j /\ k - j <= n - j) /\
                          j + k - j = k /\
                          &(binom (n,j)) *
                          c j *
                          &(binom (n - j,k - j)) *
                          x pow (k - j) *
                          y pow (n - j - (k - j)) =
                          &(binom (n,k)) *
                          (&(binom (k,j)) * c j * x pow (k - j)) *
                          y pow (n - k)
                  proof
                    let k j be num;
                    assume (0 <= k /\ k <= n) /\ 0 <= j /\ j <= k [hyp];
                    0 <= k [part] by MESON_TAC, hyp;
                    k <= n [part2] by MESON_TAC, hyp;
                    0 <= j [part3] by MESON_TAC, hyp;
                    j <= k [part4] by MESON_TAC, hyp;
                    &(binom (n,j)) *
                    c j *
                    &(binom (n - j,k - j)) *
                    x pow (k - j) *
                    y pow (n - j - (k - j)) =
                    &(binom (n,k)) * (&(binom (k,j)) * c j * x pow (k - j)) * y pow (n - k) [sufficient9]
                    proof
                      &(binom (n,j)) *
                      c j *
                      &(binom (n - j,k - j)) *
                      x pow (k - j) *
                      y pow (n - k) =
                      &(binom (n,k)) * (&(binom (k,j)) * c j * x pow (k - j)) * y pow (n - k) [sufficient10]
                      proof
                        &(binom (n,k)) * &(binom (k,j)) =
                        &(binom (n,j)) * &(binom (n - j,k - j)) [sufficient11] by ASM_SIMP_TAC [REAL_OF_NUM_MUL; REAL_OF_NUM_EQ; BINOM_MUL_SHIFT], part, part2, part3, part4;
                      qed by MATCH_MP_TAC
                        (REAL_RING
                           (parse_term
                              "c * d:real = a * b ==> a * z * b * x * y = c * (d * z * x) * y")), part, part2, part3, part4, sufficient11;
                    qed by ASM_SIMP_TAC
                      [ARITH_RULE
                         (parse_term "j:num <= k /\\ k <= n ==> (n - j) - (k - j) = n - k")], part, part2, part3, part4, sufficient10;
                  qed by REPEAT (thenl_ CONJ_TAC [ASM_ARITH_TAC; ALL_TAC]), part, part2, part3, part4, sufficient9;
                end;
              qed by REWRITE_TAC [PAIR_EQ; IN_NUMSEG], sufficient8;
            qed by REWRITE_TAC [FORALL_IN_GSPEC; IN_ELIM_PAIR_THM], sufficient7;
          qed by EXISTS_TAC (parse_term "(\\(x,y). x + y,x):num#num->num#num"), sufficient6;
        qed by EXISTS_TAC (parse_term "(\\(x,y). y,x - y):num#num->num#num"), sufficient5;
      qed by MATCH_MP_TAC SUM_EQ_GENERAL_INVERSES, sufficient4;
    qed by SIMP_TAC [SUM_SUM_PRODUCT; FINITE_NUMSEG], sufficient3;
  qed by REWRITE_TAC [GSYM SUM_LMUL; GSYM SUM_RMUL], sufficient2;
qed by REWRITE_TAC [REAL_BINOMIAL_THEOREM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Numerical computation of binom.                                           *)
(* ------------------------------------------------------------------------- *)

let NUM_BINOM_CONV =
  let pth_step = Miz3_inline.prove
   (`binom(n,k) = y
     ==> k <= n
         ==> (SUC n) * y = ((n + 1) - k) * x ==> binom(SUC n,k) = x`,
    ("@binding:Library/binomial.ml:344:17:__miz3_local_16659:0", {miz|parameter y n k x be num;
(binom:num#num->num) ((n:num),(k:num)) = (y:num)
==> (k:num) <= (n:num)
==> (SUC:num->num) (n:num) * (y:num) =
    (((n:num) + 1) - (k:num)) * (x:num)
==> (binom:num#num->num) ((SUC:num->num) (n:num),(k:num)) = (x:num) [1]
proof
  (k:num) <= (n:num)
  ==> (n:num) + 1 <= (k:num) \/
      (binom:num#num->num) ((n:num) + 1,(k:num)) = (x:num)
  ==> (binom:num#num->num) ((n:num) + 1,(k:num)) = (x:num) [2]
    by ARITH_TAC;
  (k:num) <= (n:num)
  ==> (SUC:num->num) (n:num) * (binom:num#num->num) ((n:num),(k:num)) =
      (((n:num) + 1) - (k:num)) * (x:num)
  ==> (binom:num#num->num) ((SUC:num->num) (n:num),(k:num)) = (x:num) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ADD1; GSYM BINOM_TOP_STEP; EQ_MULT_LCANCEL; SUB_EQ_0]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),3;
|miz}))
  and pth_0 = Miz3_inline.prove
   (`n < k ==> binom(n,k) = 0`,
    ("@binding:Library/binomial.ml:351:14:__miz3_local_16913:0", {miz|parameter n k be num;
(n:num) < (k:num) ==> (binom:num#num->num) ((n:num),(k:num)) = 0 [1] by REWRITE_TAC [BINOM_LT];
|miz}))
  and pth_1 = Miz3_inline.prove
   (`binom(n,n) = 1`,
    ("@binding:Library/binomial.ml:354:14:__miz3_local_16992:0", {miz|parameter n be num;
(binom:num#num->num) ((n:num),(n:num)) = 1 [1] by REWRITE_TAC [BINOM_REFL];
|miz}))
  and pth_swap = Miz3_inline.prove
   (`k <= n ==> binom(n,k) = binom(n,n - k)`,
    ("@binding:Library/binomial.ml:357:17:__miz3_local_17066:0", {miz|parameter n k be num;
(k:num) <= (n:num)
==> (binom:num#num->num) ((n:num),(k:num)) =
    (binom:num#num->num) ((n:num),(n:num) - (k:num)) [1] by MESON_TAC [BINOM_SYM];
|miz}))
  and k_tm = `k:num` and n_tm = `n:num`
  and x_tm = `x:num` and y_tm = `y:num`
  and binom_tm = `binom` in
  let rec BINOM_RULE(n,k) =
    if n </ k then
      let th = INST [mk_numeral n,n_tm; mk_numeral k,k_tm] pth_0 in
      MP_CONV NUM_LT_CONV th
    else if n =/ k then
      INST [mk_numeral n,n_tm] pth_1
    else if num 2 */ k </ n then
      let th1 = INST [mk_numeral n,n_tm; mk_numeral k,k_tm] pth_swap in
      let th2 = MP th1 (EQT_ELIM(NUM_LE_CONV (lhand(concl th1)))) in
      let th3 = CONV_RULE(funpow 3 RAND_CONV NUM_SUB_CONV) th2 in
      TRANS th3 (BINOM_RULE(n,n -/ k))
    else
      let th1 = BINOM_RULE(n -/ num 1,k) in
      let y = dest_numeral(rand(concl th1)) in
      let x = (n // (n -/ k)) */ y in
      let th2 = INST [mk_numeral(n -/ num 1),n_tm; mk_numeral k,k_tm;
                      mk_numeral x,x_tm; mk_numeral y,y_tm] pth_step in
      let th3 = MP_CONV NUM_REDUCE_CONV (MP_CONV NUM_LE_CONV (MP th2 th1)) in
      CONV_RULE (LAND_CONV(RAND_CONV(LAND_CONV NUM_SUC_CONV))) th3 in
  fun tm ->
    let bop,nkp = dest_comb tm in
    if bop <> binom_tm then failwith "NUM_BINOM_CONV" else
    let nt,kt = dest_pair nkp in
    BINOM_RULE(dest_numeral nt,dest_numeral kt);;

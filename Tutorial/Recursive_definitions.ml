let fib = define
 `fib n = if n = 0 \/ n = 1 then 1 else fib(n - 1) + fib(n - 2)`;;

let fib2 = define
 `(fib2 0 = 1) /\
  (fib2 1 = 1) /\
  (fib2 (n + 2) = fib2(n) + fib2(n + 1))`;;

let halve = define `halve (2 * n) = n`;;

let unknown = define `unknown n = unknown(n + 1)`;;

define
 `!n. collatz(n) = if n <= 1 then n
                   else if EVEN(n) then collatz(n DIV 2)
                   else collatz(3 * n + 1)`;;

let fusc_def = define
 `(fusc (2 * n) = if n = 0 then 0 else fusc(n)) /\
  (fusc (2 * n + 1) = if n = 0 then 1 else fusc(n) + fusc(n + 1))`;;

let fusc = Miz3_inline.prove
 (`fusc 0 = 0 /\
   fusc 1 = 1 /\
   fusc (2 * n) = fusc(n) /\
   fusc (2 * n + 1) = fusc(n) + fusc(n + 1)`,
  ("@binding:Tutorial/Recursive_definitions.ml:22:4:fusc:0", {miz|parameter n be num;
(fusc:num->num) 0 = 0 /\
(fusc:num->num) 1 = 1 /\
(fusc:num->num) (2 * (n:num)) = (fusc:num->num) (n:num) /\
(fusc:num->num) (2 * (n:num) + 1) =
(fusc:num->num) (n:num) + (fusc:num->num) ((n:num) + 1) [1]
proof
  (n:num) = 0
  ==> (fusc:num->num) 0 = 0 /\
      (fusc:num->num) 1 = 1 /\
      0 = (fusc:num->num) (n:num) /\
      (if (T:bool)
       then 1
       else (fusc:num->num) (n:num) + (fusc:num->num) ((n:num) + 1)) =
      (fusc:num->num) (n:num) + (fusc:num->num) ((n:num) + 1) [2]
  proof
    assume (n:num) = 0 [3];
    (fusc:num->num) (2 * 0) = (if 0 = 0 then 0 else (fusc:num->num) 0) /\
    (fusc:num->num) (2 * 0 + 1) =
    (if 0 = 0 then 1 else (fusc:num->num) 0 + (fusc:num->num) (0 + 1))
    ==> (fusc:num->num) 0 = 0 /\
    (fusc:num->num) 1 = 1 /\
    0 = (fusc:num->num) 0 /\
    1 = (fusc:num->num) 0 + (fusc:num->num) (0 + 1) [4]
      by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),3;
    (fusc:num->num) 0 = 0 /\
    (fusc:num->num) 1 = 1 /\
    0 = (fusc:num->num) 0 /\
    1 = (fusc:num->num) 0 + (fusc:num->num) (0 + 1) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (INST [((parse_term "0"), (parse_term "n:num"))] fusc_def)),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,5;
  ~((n:num) = 0)
  ==> (fusc:num->num) 0 = 0 /\
      (fusc:num->num) 1 = 1 /\
      (fusc:num->num) (n:num) = (fusc:num->num) (n:num) /\
      (if (F:bool)
       then 1
       else (fusc:num->num) (n:num) + (fusc:num->num) ((n:num) + 1)) =
      (fusc:num->num) (n:num) + (fusc:num->num) ((n:num) + 1) [6]
  proof
    assume ~((n:num) = 0) [7];
    (fusc:num->num) (2 * 0) = (if 0 = 0 then 0 else (fusc:num->num) 0) /\
    (fusc:num->num) (2 * 0 + 1) =
    (if 0 = 0 then 1 else (fusc:num->num) 0 + (fusc:num->num) (0 + 1))
    ==> (fusc:num->num) 0 = 0 /\ (fusc:num->num) 1 = 1 [8]
      by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),7;
    (fusc:num->num) 0 = 0 /\ (fusc:num->num) 1 = 1 [9]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (INST [((parse_term "0"), (parse_term "n:num"))] fusc_def)),7,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),7,9;
  (fusc:num->num) 0 = 0 /\
  (fusc:num->num) 1 = 1 /\
  (if (n:num) = 0 then 0 else (fusc:num->num) (n:num)) =
  (fusc:num->num) (n:num) /\
  (if (n:num) = 0
   then 1
   else (fusc:num->num) (n:num) + (fusc:num->num) ((n:num) + 1)) =
  (fusc:num->num) (n:num) + (fusc:num->num) ((n:num) + 1) [10]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [fusc_def]),10;
|miz}));;

let binom = define
 `(!n. binom(n,0) = 1) /\
  (!k. binom(0,SUC(k)) = 0) /\
  (!n k. binom(SUC(n),SUC(k)) = binom(n,SUC(k)) + binom(n,k))`;;

let BINOM_LT = Miz3_inline.prove
 (`!n k. n < k ==> (binom(n,k) = 0)`,
  ("@binding:Tutorial/Recursive_definitions.ml:35:4:BINOM_LT:0", {miz|forall n k. n < k ==> binom (n,k) = 0
proof
  forall k. 0 < k ==> binom (0,k) = 0 [base]
  proof
    0 < 0 ==> binom (0,0) = 0 [base2] by REWRITE_TAC [binom; ARITH; LT_SUC; LT];
    now [step]
      let k be num;
      thus 0 < SUC k ==> binom (0,SUC k) = 0 by REWRITE_TAC [binom; ARITH; LT_SUC; LT];
    end;
  qed by INDUCT_TAC, base2, step;
  now [step2]
    let n be num;
    assume forall k. n < k ==> binom (n,k) = 0 [hyp2];
    thus forall k. SUC n < k ==> binom (SUC n,k) = 0
    proof
      SUC n < 0 ==> binom (SUC n,0) = 0 [base3] by REWRITE_TAC [binom; ARITH; LT_SUC; LT];
      now [step3]
        let k be num;
        assume SUC n < k ==> binom (SUC n,k) = 0 [hyp3];
        thus SUC n < SUC k ==> binom (SUC n,SUC k) = 0 by (REWRITE_TAC [binom; ARITH; LT_SUC; LT] THEN ASM_SIMP_TAC [ARITH_RULE `n < k ==> n < SUC(k)`; ARITH]), hyp2, hyp3;
      end;
    qed by INDUCT_TAC, base3, step3;
  end;
qed by INDUCT_TAC, base, step2;
|miz}));;

let BINOM_REFL = Miz3_inline.prove
 (`!n. binom(n,n) = 1`,
  ("@binding:Tutorial/Recursive_definitions.ml:40:4:BINOM_REFL:0", {miz|forall n. binom (n,n) = 1
proof
  binom (0,0) = 1 [base] by ASM_SIMP_TAC [binom; BINOM_LT; LT; ARITH];
  now [step]
    let n be num;
    assume binom (n,n) = 1 [hyp];
    thus binom (SUC n,SUC n) = 1 by ASM_SIMP_TAC [binom; BINOM_LT; LT; ARITH], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let BINOM_FACT = Miz3_inline.prove
 (`!n k. FACT n * FACT k * binom(n+k,k) = FACT(n + k)`,
  ("@binding:Tutorial/Recursive_definitions.ml:44:4:BINOM_FACT:0", {miz|forall n k. FACT n * FACT k * binom (n + k,k) = FACT (n + k)
proof
  forall k. FACT 0 * FACT k * binom (0 + k,k) = FACT (0 + k) [base] by REWRITE_TAC [FACT; ADD_CLAUSES; MULT_CLAUSES; BINOM_REFL];
  now [step]
    let n be num;
    assume forall k. FACT n * FACT k * binom (n + k,k) = FACT (n + k) [hyp];
    thus forall k.
        FACT (SUC n) * FACT k * binom (SUC n + k,k) = FACT (SUC n + k)
    proof
      (n * FACT n + FACT n) * FACT 0 * binom (SUC (n + 0),0) =
      (n + 0) * FACT (n + 0) + FACT (n + 0) [base2] by REWRITE_TAC [ADD_CLAUSES; FACT; MULT_CLAUSES; binom];
      now [step2]
        let k be num;
        assume (n * FACT n + FACT n) * FACT k * binom (SUC (n + k),k) =
        (n + k) * FACT (n + k) + FACT (n + k) [hyp2];
        thus (n * FACT n + FACT n) * FACT (SUC k) * binom (SUC (n + SUC k),SUC k) =
        (n + SUC k) * FACT (n + SUC k) + FACT (n + SUC k)
        proof
          FACT n * FACT (SUC k) * binom (n + SUC k,SUC k) = FACT (n + SUC k) [fact] by SPEC `SUC k`, hyp;
          (n * FACT n + FACT n) * FACT k * binom (SUC (n + k),k) =
          (n + k) * FACT (n + k) + FACT (n + k)
          ==> FACT n * FACT (SUC k) * binom (n + SUC k,SUC k) = FACT (n + SUC k)
          ==> (n * FACT n + FACT n) *
              (k * FACT k + FACT k) *
              ((binom (n + k,SUC k) + binom (n + k,k)) + binom (SUC (n + k),k)) =
              ((n + k) * ((n + k) * FACT (n + k) + FACT (n + k)) +
               (n + k) * FACT (n + k) +
               FACT (n + k)) +
              (n + k) * FACT (n + k) +
              FACT (n + k) [sufficient4] by (REWRITE_TAC [ADD_CLAUSES; FACT; binom] THEN CONV_TAC NUM_RING);
          FACT n * FACT (SUC k) * binom (n + SUC k,SUC k) = FACT (n + SUC k)
          ==> (n * FACT n + FACT n) *
              (k * FACT k + FACT k) *
              ((binom (n + k,SUC k) + binom (n + k,k)) + binom (SUC (n + k),k)) =
              ((n + k) * ((n + k) * FACT (n + k) + FACT (n + k)) +
               (n + k) * FACT (n + k) +
               FACT (n + k)) +
              (n + k) * FACT (n + k) +
              FACT (n + k) [sufficient3] by MATCH_MP_TAC, sufficient4, hyp2;
          (n * FACT n + FACT n) *
          (k * FACT k + FACT k) *
          ((binom (n + k,SUC k) + binom (n + k,k)) + binom (SUC (n + k),k)) =
          ((n + k) * ((n + k) * FACT (n + k) + FACT (n + k)) +
           (n + k) * FACT (n + k) +
           FACT (n + k)) +
          (n + k) * FACT (n + k) +
          FACT (n + k) [sufficient2] by MATCH_MP_TAC, sufficient3, fact;
        qed by REWRITE_TAC [ADD_CLAUSES; FACT; MULT_CLAUSES; binom], sufficient2;
      end;
      forall k.
          (n * FACT n + FACT n) * FACT k * binom (SUC (n + k),k) =
          (n + k) * FACT (n + k) + FACT (n + k) [sufficient] by INDUCT_TAC, base2, step2;
    qed by REWRITE_TAC [FACT; ADD_CLAUSES; MULT_CLAUSES; BINOM_REFL], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let BINOMIAL_THEOREM = Miz3_inline.prove
 (`!n. (x + y) EXP n = nsum(0..n) (\k. binom(n,k) * x EXP k * y EXP (n - k))`,
  ("@binding:Tutorial/Recursive_definitions.ml:51:4:BINOMIAL_THEOREM:0", {miz|parameter x y be num;
!n. ((x + y) EXP n = nsum (0..n) (\k. binom (n,k) * x EXP k * y EXP (n - k)))
proof
  (x + y) EXP 0 = nsum (0..0) (\k. binom (0,k) * x EXP k * y EXP (0 - k)) [base] by (ASM_REWRITE_TAC [EXP] THEN REWRITE_TAC [NSUM_SING_NUMSEG; binom; SUB_REFL; EXP; MULT_CLAUSES]);
  now [step]
    let n be num;
    assume (x + y) EXP n = nsum (0..n) (\k. binom (n,k) * x EXP k * y EXP (n - k)) [hyp];
    thus (x + y) EXP SUC n =
    nsum (0..SUC n) (\k. binom (SUC n,k) * x EXP k * y EXP (SUC n - k))
    proof
      nsum (0..n) (\x'. x * binom (n,x') * x EXP x' * y EXP (n - x')) =
      nsum (0..n) (\i. binom (n,i) * (x * x EXP i) * y EXP (SUC n - SUC i)) /\
      nsum (0..n) (\x'. y * binom (n,x') * x EXP x' * y EXP (n - x')) =
      y EXP SUC n +
      nsum (0..n)
      (\i. binom (n,SUC i) * (x * x EXP i) * y EXP (SUC n - SUC i)) [sufficient5]
      proof
        thus nsum (0..n) (\x'. x * binom (n,x') * x EXP x' * y EXP (n - x')) =
        nsum (0..n) (\i. binom (n,i) * (x * x EXP i) * y EXP (SUC n - SUC i)) by REWRITE_TAC [MULT_AC; SUB_SUC];
        thus nsum (0..n) (\x'. y * binom (n,x') * x EXP x' * y EXP (n - x')) =
        y EXP SUC n +
        nsum (0..n)
        (\i. binom (n,SUC i) * (x * x EXP i) * y EXP (SUC n - SUC i))
        proof
          y * y EXP n +
          nsum (1..n) (\x'. y * binom (n,x') * x EXP x' * y EXP (n - x')) =
          y * y EXP n +
          nsum (SUC 0..n) (\i. binom (n,i) * x EXP i * y EXP (SUC n - i)) [sufficient10] by (SIMP_TAC
            [ARITH; ARITH_RULE `k <= n ==> SUC n - k = SUC(n - k)`; EXP] THEN REWRITE_TAC [MULT_AC]), hyp;
          y * binom (n,0) * x EXP 0 * y EXP (n - 0) +
          nsum (0 + 1..n) (\x'. y * binom (n,x') * x EXP x' * y EXP (n - x')) =
          y EXP SUC n +
          nsum (SUC 0..n) (\i. binom (n,i) * x EXP i * y EXP (SUC n - i)) +
          binom (n,SUC n) * x EXP SUC n * y EXP (SUC n - SUC n) [sufficient9] by SIMP_TAC [BINOM_LT; LT; MULT_CLAUSES; ADD_CLAUSES; SUB_0; EXP; binom], hyp, sufficient10;
          nsum (0..n) (\x'. y * binom (n,x') * x EXP x' * y EXP (n - x')) =
          y EXP SUC n +
          nsum (SUC 0..n) (\i. binom (n,i) * x EXP i * y EXP (SUC n - i)) +
          binom (n,SUC n) * x EXP SUC n * y EXP (SUC n - SUC n) [sufficient8] by SIMP_TAC [NSUM_CLAUSES_LEFT; LE_0], hyp, sufficient9;
          nsum (0..n) (\x'. y * binom (n,x') * x EXP x' * y EXP (n - x')) =
          y EXP (n + 1) +
          nsum (0 + 1..n + 1) (\i. binom (n,i) * x EXP i * y EXP ((n + 1) - i)) [sufficient7] by REWRITE_TAC [NSUM_CLAUSES_NUMSEG; GSYM ADD1; LE_SUC; LE_0], sufficient8;
          nsum (0..n) (\x'. y * binom (n,x') * x EXP x' * y EXP (n - x')) =
          y EXP SUC n +
          nsum (0..n) (\i. binom (n,SUC i) * x EXP SUC i * y EXP (SUC n - SUC i)) [sufficient6] by SIMP_TAC
            [ADD1;
            SYM (REWRITE_CONV [NSUM_OFFSET] `nsum(m+1..n+1) (\i. f i)`)], hyp, sufficient7;
        qed by REWRITE_TAC [GSYM EXP], sufficient6;
      end;
      nsum (0..n) (\x'. x * binom (n,x') * x EXP x' * y EXP (n - x')) +
      nsum (0..n) (\x'. y * binom (n,x') * x EXP x' * y EXP (n - x')) =
      y EXP SUC n +
      nsum (0..n)
      (\i. binom (n,SUC i) * (x * x EXP i) * y EXP (SUC n - SUC i)) +
      nsum (0..n) (\i. binom (n,i) * (x * x EXP i) * y EXP (SUC n - SUC i)) [sufficient4] by MATCH_MP_TAC
        (ARITH_RULE `a = e /\ b = c + d ==> a + b = c + d + e`), sufficient5;
      nsum (0..n) (\x'. (x + y) * binom (n,x') * x EXP x' * y EXP (n - x')) =
      1 * 1 * y EXP (SUC n - 0) +
      nsum (0..n)
      (\i.
           (binom (n,SUC i) + binom (n,i)) *
           (x * x EXP i) *
           y EXP (SUC n - SUC i)) [sufficient3] by REWRITE_TAC [RIGHT_ADD_DISTRIB; NSUM_ADD_NUMSEG; MULT_CLAUSES; SUB_0], sufficient4;
      (x + y) * nsum (0..n) (\k. binom (n,k) * x EXP k * y EXP (n - k)) =
      binom (n + 1,0) * x EXP 0 * y EXP ((n + 1) - 0) +
      nsum (0..n)
      (\i. binom (n + 1,i + 1) * x EXP (i + 1) * y EXP ((n + 1) - (i + 1))) [sufficient2] by ASM_REWRITE_TAC [EXP; binom; GSYM ADD1; GSYM NSUM_LMUL], hyp, sufficient3;
      (x + y) * nsum (0..n) (\k. binom (n,k) * x EXP k * y EXP (n - k)) =
      nsum (0..SUC n) (\k. binom (SUC n,k) * x EXP k * y EXP (SUC n - k)) [sufficient] by SIMP_TAC
        [NSUM_CLAUSES_LEFT;
        ADD1;
        ARITH_RULE `0 <= n + 1`;
        NSUM_OFFSET], hyp, sufficient2;
    qed by ASM_REWRITE_TAC [EXP], hyp, sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

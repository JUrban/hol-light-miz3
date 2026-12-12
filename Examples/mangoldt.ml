(* ========================================================================= *)
(* Mangoldt function and elementary Chebyshev/Mertens results.               *)
(* ========================================================================= *)

needs "Library/pocklington.ml";;
needs "Multivariate/transcendentals.ml";;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Useful approximation/bound lemmas, simple rather than sharp.              *)
(* ------------------------------------------------------------------------- *)

let LOG_FACT = Miz3_inline.prove
 (`!n. log(&(FACT n)) = sum(1..n) (\d. log(&d))`,
  ("@binding:Examples/mangoldt.ml:14:4:LOG_FACT:0", {miz|forall n. log (&(FACT n)) = sum (1..n) (\d. log (&d))
proof
  log (&(FACT 0)) = sum (1..0) (\d. log (&d)) [base] by SIMP_TAC
    [FACT;
    SUM_CLAUSES_NUMSEG;
    LOG_1;
    ARITH;
    ARITH_RULE `1 <= SUC n`];
  now [step]
    let n be num;
    assume log (&(FACT n)) = sum (1..n) (\d. log (&d)) [hyp];
    thus log (&(FACT (SUC n))) = sum (1..SUC n) (\d. log (&d))
    proof
      log (&(SUC n)) + log (&(FACT n)) =
      sum (1..n) (\d. log (&d)) + log (&(SUC n)) [sufficient2] by (ASM_REWRITE_TAC [ADD1] THEN REWRITE_TAC [ADD_AC; REAL_ADD_AC]), hyp;
      log (&(SUC n * FACT n)) = sum (1..n) (\d. log (&d)) + log (&(SUC n)) [sufficient] by SIMP_TAC [GSYM REAL_OF_NUM_MUL; LOG_MUL; REAL_OF_NUM_LT; FACT_LT; LT_0], hyp, sufficient2;
    qed by SIMP_TAC
      [FACT;
      SUM_CLAUSES_NUMSEG;
      LOG_1;
      ARITH;
      ARITH_RULE `1 <= SUC n`], hyp, sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let SUM_DIVISORS_FLOOR_LEMMA = Miz3_inline.prove
 (`!n d. ~(d = 0)
         ==> sum(1..n) (\m. if d divides m then &1 else &0) = floor(&n / &d)`,
  ("@binding:Examples/mangoldt.ml:21:4:SUM_DIVISORS_FLOOR_LEMMA:0", {miz|!n d.
    ~(d = 0)
    ==> sum (1..n)
        (\m.
             if num_divides d m
             then (real_of_num 1)
             else (real_of_num 0)) =
        floor (real_div (real_of_num n) (real_of_num d)) [1]
proof
  let n d be num;
  assume ~(d = 0) [2];
  !x. (~(x = 0) /\ x <= n) /\ x DIV d * d = x ==> ~(x DIV d = 0) [3]
  proof
    let x be num;
    x DIV d * d = x ==> x <= n ==> ~(x = 0) ==> ~(x DIV d = 0) [4]
    proof
      assume x DIV d * d = x [5];
      assume x <= n [6];
      assume ~(x = 0) [7];
      x DIV d * d <= n
      ==> ~(x DIV d * d = 0)
      ==> ~((x DIV d * d) DIV d = 0) [8]
      proof
        assume x DIV d * d <= n [9];
        assume ~(x DIV d * d = 0) [10];
        ~(x DIV d = 0) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [MULT_CLAUSES]),2,10,9;
        ~(x DIV d * d < 1 * d) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [LT_MULT_RCANCEL; ARITH_RULE (parse_term "n < 1 <=> n = 0")]),2,10,9,11;
        ~(x DIV d * d < d) [13] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV)
  [ARITH_RULE (parse_term "d = 1 * d")]),2,10,9,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [DIV_EQ_0]),2,10,9,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) SUBST_ALL_TAC SYM)),2,7,6,5,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),2,4;
  !y. ~(y = 0) /\ d * y <= n ==> y * d <= n [14]
    by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),2;
  (!x. (~(x = 0) /\ x <= n) /\ x DIV d * d = x ==> ~(x DIV d = 0)) /\
  (!y. ~(y = 0) /\ d * y <= n ==> y * d <= n) [15]
    by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),2,3,14;
  (!x. (1 <= x /\ x <= n) /\ x DIV d * d = x ==> 1 <= x DIV d) /\
  (!y. 1 <= y /\ y <= n DIV d ==> 1 <= y * d /\ y * d <= n) [16]
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [LE_RDIV_EQ; MULT_EQ_0; ARITH_RULE (parse_term "1 <= n <=> ~(n = 0)")]),2,15;
  (FINITE {m | m IN 1..n /\ num_divides d m} \/ FINITE (1..n DIV d)) /\
  (!x.
       x IN {m | m IN 1..n /\ num_divides d m}
       ==> (\m. m DIV d) x IN 1..n DIV d /\
           (\m. m * d) ((\m. m DIV d) x) = x) /\
  (!y.
       y IN 1..n DIV d
       ==> (\m. m * d) y IN {m | m IN 1..n /\ num_divides d m} /\
           (\m. m DIV d) ((\m. m * d) y) = y) [17] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [IN_ELIM_THM;
  IN_NUMSEG;
  LE_1;
  DIV_MULT;
  DIVIDES_DIV_MULT;
  FINITE_NUMSEG;
  ONCE_REWRITE_RULE [MULT_SYM] DIV_MULT;
  DIV_MONO;
  LE_1])),2,16;
  ?f g.
      (FINITE {m | m IN 1..n /\ num_divides d m} \/
       FINITE (1..n DIV d)) /\
      (!x.
           x IN {m | m IN 1..n /\ num_divides d m}
           ==> f x IN 1..n DIV d /\ g (f x) = x) /\
      (!y.
           y IN 1..n DIV d
           ==> g y IN {m | m IN 1..n /\ num_divides d m} /\ f (g y) = y) [18] by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "\\m:num. m DIV d"; parse_term "\\m:num. m * d"]),2,17;
  CARD {m | m IN 1..n /\ num_divides d m} = CARD (1..n DIV d) [19]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC BIJECTIONS_CARD_EQ),2,18;
  CARD {m | m IN 1..n /\ num_divides d m} = n DIV d [20]
    by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM CARD_NUMSEG_1]),2,19;
  sum (1..n)
  (\m. if num_divides d m then (real_of_num 1) else (real_of_num 0)) =
  (real_of_num (n DIV d)) [21] by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC
  [GSYM SUM_RESTRICT_SET;
  FINITE_NUMSEG;
  SUM_CONST;
  FINITE_RESTRICT;
  REAL_MUL_RID;
  REAL_OF_NUM_EQ]),2,20;
qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [FLOOR_DIV_DIV]),2,21;
|miz}));;

let LOG_2_BOUNDS = Miz3_inline.prove
 (`&1 / &2 <= log(&2) /\ log(&2) <= &1`,
  ("@binding:Examples/mangoldt.ml:40:4:LOG_2_BOUNDS:0", {miz|&1 / &2 <= log (&2) /\ log (&2) <= &1
proof
  thus &1 / &2 <= log (&2)
  proof
    &0 < exp (&1 / &2) /\ &0 < &2 [sufficient12] by REWRITE_TAC [REAL_EXP_POS_LT; REAL_OF_NUM_LT; ARITH];
    log (exp (&1 / &2)) <= log (&2) <=> exp (&1 / &2) <= &2 [sufficient11] by MATCH_MP_TAC LOG_MONO_LE, sufficient12;
    exp (&1 / &2) <= &2 <=> log (exp (&1 / &2)) <= log (&2) [sufficient10] by CONV_TAC SYM_CONV, sufficient11;
    exp (&1 / &2) <= &2 ==> log (exp (&1 / &2)) <= log (&2) [sufficient9] by MATCH_MP_TAC EQ_IMP, sufficient10;
    (&0 <= inv (&2) /\ inv (&2) <= inv (&2)
     ==> exp (inv (&2)) <= &1 + &2 * inv (&2))
    ==> log (exp (&1 / &2)) <= log (&2) [sufficient8] by CONV_TAC REAL_RAT_REDUCE_CONV, sufficient9;
    log (exp (&1 / &2)) <= log (&2) [sufficient7] by MP_TAC (SPEC `inv(&2)` REAL_EXP_BOUND_LEMMA), sufficient8;
  qed by GEN_REWRITE_TAC LAND_CONV [GSYM LOG_EXP], sufficient7;
  thus log (&2) <= &1
  proof
    &0 < &2 /\ &0 < exp (&1) [sufficient6] by REWRITE_TAC [REAL_EXP_POS_LT; REAL_OF_NUM_LT; ARITH];
    log (&2) <= log (exp (&1)) <=> &2 <= exp (&1) [sufficient5] by MATCH_MP_TAC LOG_MONO_LE, sufficient6;
    &2 <= exp (&1) <=> log (&2) <= log (exp (&1)) [sufficient4] by CONV_TAC SYM_CONV, sufficient5;
    &2 <= exp (&1) ==> log (&2) <= log (exp (&1)) [sufficient3] by MATCH_MP_TAC EQ_IMP, sufficient4;
    &1 + &1 <= exp (&1) ==> log (&2) <= log (exp (&1)) [sufficient2] by CONV_TAC REAL_RAT_REDUCE_CONV, sufficient3;
    log (&2) <= log (exp (&1)) [sufficient] by MP_TAC (SPEC `&1` REAL_EXP_LE_X), sufficient2;
  qed by GEN_REWRITE_TAC RAND_CONV [GSYM LOG_EXP], sufficient;
end;
|miz}));;

let LOG_LE_REFL = Miz3_inline.prove
 (`!n. ~(n = 0) ==> log(&n) <= &n`,
  ("@binding:Examples/mangoldt.ml:51:4:LOG_LE_REFL:0", {miz|forall n. ~(n = 0) ==> log (&n) <= &n
proof
  let n be num;
  assume ~(n = 0) [hyp];
  ~(n = 0) ==> 0 + 1 <= n [sufficient5] by ARITH_TAC;
  0 + 1 <= n [sufficient4] by MATCH_MP_TAC, sufficient5, hyp;
  &0 <= &n - &1 [sufficient3] by REWRITE_TAC [REAL_LE_SUB_LADD; REAL_OF_NUM_ADD; REAL_OF_NUM_LE], sufficient4;
  log (&1 + &n - &1) <= &n - &1 [sufficient2] by MATCH_MP_TAC LOG_LE, sufficient3;
  log (&n) <= &n - &1 [sufficient] by GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV)
    [REAL_ARITH `n = &1 + (n  - &1)`], hyp, sufficient2;
qed by MATCH_MP_TAC (REAL_ARITH `x <= y - &1 ==> x <= y`), sufficient;
|miz}));;

let LOG_FACT_BOUNDS = Miz3_inline.prove
 (`!n. ~(n = 0)
       ==> abs(log(&(FACT n)) - (&n * log(&n) - &n + &1)) <= &2 * log(&n)`,
  ("@binding:Examples/mangoldt.ml:61:4:LOG_FACT_BOUNDS:0", {miz|!n.
    ~(n = 0)
    ==> real_le
        (real_abs
        (real_sub (log (real_of_num (FACT n)))
        (real_add
         (real_sub (real_mul (real_of_num n) (log (real_of_num n)))
         (real_of_num n))
        (real_of_num 1))))
        (real_mul (real_of_num 2) (log (real_of_num n))) [1]
proof
  let n be num;
  assume ~(n = 0) [2];
  n = 1
  ==> real_le
      (real_abs
      (real_sub (log (real_of_num (FACT n)))
      (real_add
       (real_sub (real_mul (real_of_num n) (log (real_of_num n)))
       (real_of_num n))
      (real_of_num 1))))
      (real_mul (real_of_num 2) (log (real_of_num n))) [3]
  proof
    assume n = 1 [4];
    real_le
    (real_abs
    (real_sub (real_of_num 0)
    (real_add
    (real_sub (real_mul (real_of_num 1) (real_of_num 0)) (real_of_num 1))
    (real_of_num 1))))
    (real_mul (real_of_num 2) (real_of_num 0)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),2,4;
    real_le
    (real_abs
    (real_sub (log (real_of_num (SUC 0 * SUC 0)))
    (real_add
    (real_sub (real_mul (real_of_num (SUC 0)) (log (real_of_num (SUC 0))))
    (real_of_num (SUC 0)))
    (real_of_num (SUC 0)))))
    (real_mul (real_of_num 2) (log (real_of_num (SUC 0)))) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ARITH; LOG_1]),2,4,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [num_CONV (parse_term "1"); FACT]),2,4,6;
  ~(n = 1)
  ==> real_le
      (real_abs
      (real_sub (log (real_of_num (FACT n)))
      (real_add
       (real_sub (real_mul (real_of_num n) (log (real_of_num n)))
       (real_of_num n))
      (real_of_num 1))))
      (real_mul (real_of_num 2) (log (real_of_num n))) [7]
  proof
    assume ~(n = 1) [8];
    1 <= n [9] by MIZ3_HOL_CONTEXT [""; ""] (ASM_ARITH_TAC),2,8;
    !x.
    real_le (Re x) (real_add (real_of_num n) (real_of_num 1))
    ==> real_le (real_of_num 1) (Re x)
    ==> Im x = (real_of_num 0)
    ==> ((\z. vector_sub (complex_mul z (clog z)) z) has_complex_derivative
    clog x)
    (at x) [10]
    proof
      let x be real^2;
      assume real_le (Re x) (real_add (real_of_num n) (real_of_num 1)) [11];
      assume real_le (real_of_num 1) (Re x) [12];
      assume Im x = (real_of_num 0) [13];
      real_le (real_of_num 1) (Re x)
      ==> Im x = (real_of_num 0)
      ==> real_lt (real_of_num 0) (Re x) [14]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REAL_ARITH_TAC),2,8,13,11;
      Im x = (real_of_num 0) ==> real_lt (real_of_num 0) (Re x) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "&1 <= Re x")),2,8,13,12,11,14;
      x = Cx (real_of_num 0)
      ==> real_le (real_of_num 1) (Re x)
      ==> vector_sub
          (vector_add
           (complex_mul x
           (complex_mul (Cx (real_of_num 1)) (complex_inv x)))
          (complex_mul (Cx (real_of_num 1)) (clog x)))
          (Cx (real_of_num 1)) =
          clog x [16]
      proof
        assume x = Cx (real_of_num 0) [17];
        real_le (real_of_num 1) (real_of_num 0)
        ==> vector_sub
            (vector_add
             (complex_mul (Cx (real_of_num 0))
             (complex_mul (Cx (real_of_num 1))
             (complex_inv (Cx (real_of_num 0)))))
            (complex_mul (Cx (real_of_num 1))
            (clog (Cx (real_of_num 0)))))
            (Cx (real_of_num 1)) =
            clog (Cx (real_of_num 0)) [18]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REAL_ARITH_TAC),2,8,13,11,17;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [RE_CX]),2,8,13,11,17,18;
      ~(x = Cx (real_of_num 0))
      ==> real_le (real_of_num 1) (Re x)
      ==> vector_sub
          (vector_add
           (complex_mul x
           (complex_mul (Cx (real_of_num 1)) (complex_inv x)))
          (complex_mul (Cx (real_of_num 1)) (clog x)))
          (Cx (real_of_num 1)) =
          clog x [19]
      proof
        assume ~(x = Cx (real_of_num 0)) [20];
        ~(x = Cx (real_of_num 0))
        ==> real_le (real_of_num 1) (Re x)
        ==> vector_sub
            (vector_add
             (complex_mul x
             (complex_mul (Cx (real_of_num 1)) (complex_inv x)))
            (complex_mul (Cx (real_of_num 1)) (clog x)))
            (Cx (real_of_num 1)) =
            clog x [21]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (CONV_TAC COMPLEX_FIELD),2,8,13,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(x = Cx(&0))")),2,8,13,11,20,21;
      real_le (real_of_num 1) (Re x)
      ==> vector_sub
          (vector_add
           (complex_mul x
           (complex_mul (Cx (real_of_num 1)) (complex_inv x)))
          (complex_mul (Cx (real_of_num 1)) (clog x)))
          (Cx (real_of_num 1)) =
          clog x [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "x = Cx(&0)")),2,8,13,11,16,19;
      vector_sub
      (vector_add
       (complex_mul x
       (complex_mul (Cx (real_of_num 1)) (complex_inv x)))
      (complex_mul (Cx (real_of_num 1)) (clog x)))
      (Cx (real_of_num 1)) =
      clog x [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "&1 <= Re x")),2,8,13,12,11,22;
      (Im x = (real_of_num 0) ==> real_lt (real_of_num 0) (Re x)) /\
      vector_sub
      (vector_add
       (complex_mul x
       (complex_mul (Cx (real_of_num 1)) (complex_inv x)))
      (complex_mul (Cx (real_of_num 1)) (clog x)))
      (Cx (real_of_num 1)) =
      clog x [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),2,8,13,12,11,15,23;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (COMPLEX_DIFF_TAC),2,8,13,12,11,24;
    !x.
    real_le (Re x) (real_of_num 1)
    ==> real_le (real_add (real_of_num n) (real_of_num 1)) (Re x)
    ==> Im x = (real_of_num 0)
    ==> ((\z. vector_sub (complex_mul z (clog z)) z) has_complex_derivative
    clog x)
    (at x) [25]
    proof
      let x be real^2;
      assume real_le (Re x) (real_of_num 1) [26];
      assume real_le (real_add (real_of_num n) (real_of_num 1)) (Re x) [27];
      assume Im x = (real_of_num 0) [28];
      real_lt (real_of_num 0) (real_of_num n)
      ==> ((\z. vector_sub (complex_mul z (clog z)) z) has_complex_derivative
           clog x)
          (at x) [29]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REAL_ARITH_TAC),8,28,27,26;
      0 < n
      ==> ((\z. vector_sub (complex_mul z (clog z)) z) has_complex_derivative
           clog x)
          (at x) [30]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_LT]),8,28,27,26,29;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM LT_NZ]))),2,8,28,27,26,30;
    !x.
    Im x = (real_of_num 0) /\
    (real_le (real_of_num 1) (Re x) /\
    real_le (Re x) (real_add (real_of_num n) (real_of_num 1)) \/
    real_le (real_add (real_of_num n) (real_of_num 1)) (Re x) /\
    real_le (Re x) (real_of_num 1))
    ==> ((\z. vector_sub (complex_mul z (clog z)) z) has_complex_derivative
    clog x)
    (at x) [31]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (REPEAT STRIP_TAC),2,8,10,25;
    !x.
    x IN
    closed_segment
    [Cx (real_of_num 1),Cx (real_add (real_of_num n) (real_of_num 1))]
    ==> ((\z. vector_sub (complex_mul z (clog z)) z) has_complex_derivative
    clog x)
    (at x) [32]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_SEGMENT_CX_GEN]),2,8,31;
    !a b.
    real_le (real_of_num 1) a /\
    real_le a b /\
    real_le b (real_add (real_of_num n) (real_of_num 1))
    ==> real_le (Re (clog (Cx a))) (Re (clog (Cx b))) [33]
    proof
      let a b be real;
      real_le b (real_add (real_of_num n) (real_of_num 1))
      ==> real_le a b
      ==> real_le (real_of_num 1) a
      ==> real_le (Re (clog (Cx a))) (Re (clog (Cx b))) [34]
      proof
        assume real_le b (real_add (real_of_num n) (real_of_num 1)) [35];
        assume real_le a b [36];
        assume real_le (real_of_num 1) a [37];
        real_lt (real_of_num 0) a /\ real_lt (real_of_num 0) b [38]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),2,8,37,36,35;
        real_lt (real_of_num 0) a /\ real_lt (real_of_num 0) b
        ==> real_le (Re (clog (Cx a))) (Re (clog (Cx b))) [39]
        proof
          assume real_lt (real_of_num 0) a /\ real_lt (real_of_num 0) b [40];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [GSYM CX_LOG; RE_CX; LOG_MONO_LE_IMP]),2,8,37,36,35,40;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&0 < a /\\ &0 < b") ASSUME_TAC),2,8,37,36,35,38,39;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),2,8,34;
    !x y.
    real_le (real_of_num 1) x /\
    real_le x y /\
    real_le y (real_add (real_of_num n) (real_of_num 1))
    ==> real_le (Re (clog (Cx x))) (Re (clog (Cx y))) [41]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "a:real"; parse_term "b:real"]),2,8,33;
    (!x.
    x IN
    closed_segment
    [Cx (real_of_num 1),Cx (real_add (real_of_num n) (real_of_num 1))]
    ==> ((\z. vector_sub (complex_mul z (clog z)) z) has_complex_derivative
    clog x)
    (at x)) /\
    (!x y.
    real_le (real_of_num 1) x /\
    real_le x y /\
    real_le y (real_add (real_of_num n) (real_of_num 1))
    ==> real_le (Re (clog (Cx x))) (Re (clog (Cx y)))) [42]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),2,8,32,41;
    1 <= n /\
    (!x.
    x IN
    closed_segment
    [Cx (real_of_num 1),Cx (real_add (real_of_num n) (real_of_num 1))]
    ==> ((\z. vector_sub (complex_mul z (clog z)) z) has_complex_derivative
    clog x)
    (at x)) /\
    (!x y.
    real_le (real_of_num 1) x /\
    real_le x y /\
    real_le y (real_add (real_of_num n) (real_of_num 1))
    ==> real_le (Re (clog (Cx x))) (Re (clog (Cx y)))) [43]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),2,8,9,42;
    real_le (real_of_num 0) (real_add (real_of_num n) (real_of_num 1)) [44]
      by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),2,8;
    real_le (real_of_num 0) (real_div (real_of_num 1) (real_of_num n)) [45]
      by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [REAL_LE_DIV; REAL_POS]),2,8;
    real_le
    (log (real_add (real_of_num 1) (real_div (real_of_num 1) (real_of_num n))))
    (real_div (real_of_num 1) (real_of_num n)) [46]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LOG_LE),2,8,45;
    real_le
    (real_sub (log (real_add (real_of_num n) (real_of_num 1)))
    (log (real_of_num n)))
    (real_div (real_of_num 1) (real_of_num n)) [47]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [GSYM LOG_DIV;
  REAL_OF_NUM_LT;
  LT_NZ;
  REAL_ARITH (parse_term "&0 < &n + &1");
  REAL_FIELD (parse_term "&0 < x ==> (x + &1) / x = &1 + &1 / x")]),2,8,46;
    real_le (log (real_add (real_of_num n) (real_of_num 1)))
    (real_add (log (real_of_num n)) (real_div (real_of_num 1) (real_of_num n))) [48]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "x <= y + z <=> x - y <= z")]),2,8,47;
    real_le (real_of_num 0) (real_add (real_of_num n) (real_of_num 1)) /\
    real_le (log (real_add (real_of_num n) (real_of_num 1)))
    (real_add (log (real_of_num n)) (real_div (real_of_num 1) (real_of_num n))) [49]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),2,8,44,48;
    real_le
    (real_mul (real_add (real_of_num n) (real_of_num 1))
    (log (real_add (real_of_num n) (real_of_num 1))))
    (real_mul (real_add (real_of_num n) (real_of_num 1))
    (real_add (log (real_of_num n)) (real_div (real_of_num 1) (real_of_num n)))) [50]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),2,8,49;
    0 < 2 /\ 2 <= n [51]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_ARITH_TAC),2,8;
    real_lt (real_of_num 0) (real_of_num 2) /\
    real_le (real_of_num 2) (real_of_num n) [52]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_LE; REAL_OF_NUM_LT]),2,8,51;
    real_le (real_inv (real_of_num n)) (real_inv (real_of_num 2)) [53]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),2,8,52;
    real_le (log (real_of_num 2)) (log (real_of_num n)) [54]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LOG_MONO_LE_IMP),2,8,52;
    real_le (real_div (real_of_num 1) (real_of_num 2)) (log (real_of_num 2)) /\
    real_le (log (real_of_num 2)) (log (real_of_num n)) [55]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LOG_2_BOUNDS]),2,8,54;
    ?y.
    real_le (real_div (real_of_num 1) (real_of_num 2)) y /\
    real_le y (log (real_of_num n)) [56]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "log(&2)")),2,8,55;
    real_le (real_div (real_of_num 1) (real_of_num 2)) (log (real_of_num n)) [57]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),2,8,56;
    real_le (real_div (real_of_num 1) (real_of_num 2))
    (real_mul (real_of_num 1) (log (real_of_num n))) [58]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_MUL_LID]),2,8,57;
    real_le (real_inv (real_of_num 2))
    (real_mul (real_sub (real_of_num 2) (real_of_num 1)) (log (real_of_num n))) [59]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),2,8,58;
    real_le (real_inv (real_of_num n)) (real_inv (real_of_num 2)) /\
    real_le (real_inv (real_of_num 2))
    (real_mul (real_sub (real_of_num 2) (real_of_num 1)) (log (real_of_num n))) [60]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),2,8,53,59;
    ?y.
    real_le (real_inv (real_of_num n)) y /\
    real_le y
    (real_mul (real_sub (real_of_num 2) (real_of_num 1))
    (log (real_of_num n))) [61]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "inv(&2)")),2,8,60;
    real_le (real_inv (real_of_num n))
    (real_mul (real_sub (real_of_num 2) (real_of_num 1)) (log (real_of_num n))) [62]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),2,8,61;
    real_le
    (real_mul (real_div (real_of_num 1) (real_of_num n))
    (real_add (real_of_num n) (real_of_num 1)))
    (real_add
    (real_mul (real_sub (real_of_num 2) (real_of_num 1)) (log (real_of_num n)))
    (real_of_num 1)) [63]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [REAL_OF_NUM_EQ;
  REAL_LE_RADD;
  REAL_FIELD (parse_term "~(n = &0) ==> &1 / n * (n + &1) = inv(n) + &1")]),2,8,62;
    real_le
    (real_mul (real_add (real_of_num n) (real_of_num 1))
    (real_add (log (real_of_num n)) (real_div (real_of_num 1) (real_of_num n))))
    (real_add
    (real_mul (real_add (real_of_num n) (real_of_num 2)) (log (real_of_num n)))
    (real_of_num 1)) [64]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "(n + &1) * (l + n') <= (n + k) * l + &1 <=>\n      n' * (n + &1) <= (k - &1) * l + &1")]),2,8,63;
    real_le
    (real_mul (real_add (real_of_num n) (real_of_num 1))
    (log (real_add (real_of_num n) (real_of_num 1))))
    (real_mul (real_add (real_of_num n) (real_of_num 1))
    (real_add (log (real_of_num n)) (real_div (real_of_num 1) (real_of_num n)))) /\
    real_le
    (real_mul (real_add (real_of_num n) (real_of_num 1))
    (real_add (log (real_of_num n)) (real_div (real_of_num 1) (real_of_num n))))
    (real_add
    (real_mul (real_add (real_of_num n) (real_of_num 2)) (log (real_of_num n)))
    (real_of_num 1)) [65]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),2,8,50,64;
    ?y.
    real_le
    (real_mul (real_add (real_of_num n) (real_of_num 1))
    (log (real_add (real_of_num n) (real_of_num 1))))
    y /\
    real_le y
    (real_add
    (real_mul (real_add (real_of_num n) (real_of_num 2))
    (log (real_of_num n)))
    (real_of_num 1)) [66]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "(&n + &1) * (log(&n) + &1 / &n)")),2,8,65;
    real_le
    (real_mul (real_add (real_of_num n) (real_of_num 1))
    (log (real_add (real_of_num n) (real_of_num 1))))
    (real_add
    (real_mul (real_add (real_of_num n) (real_of_num 2)) (log (real_of_num n)))
    (real_of_num 1)) [67]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),2,8,66;
    real_le
    (real_add
    (real_sub
    (real_mul (real_add (real_of_num n) (real_of_num 1))
    (log (real_add (real_of_num n) (real_of_num 1))))
    (real_add (real_of_num n) (real_of_num 1)))
    (real_of_num 1))
    (real_add
    (real_add
    (real_sub (real_mul (real_of_num n) (log (real_of_num n))) (real_of_num n))
    (real_of_num 1))
    (real_mul (real_of_num 2) (log (real_of_num n)))) [68]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "(n + &1) * l' - (n + &1) + &1 <= (n * l - n + &1) + k * l <=>\n      (n + &1) * l' <= (n + k) * l + &1")]),2,8,67;
    real_le
    (real_sub
    (real_sub
    (real_mul (real_add (real_of_num n) (real_of_num 1))
    (log (real_add (real_of_num n) (real_of_num 1))))
    (real_add (real_of_num n) (real_of_num 1)))
    (real_neg (real_of_num 1)))
    (real_add
    (real_add
    (real_sub (real_mul (real_of_num n) (log (real_of_num n))) (real_of_num n))
    (real_of_num 1))
    (real_mul (real_of_num 2) (log (real_of_num n)))) [69]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_SUB_RNEG]),2,8,68;
    real_le
    (real_sub
    (real_sub
    (real_mul (real_add (real_of_num n) (real_of_num 1))
    (log (real_add (real_of_num n) (real_of_num 1))))
    (real_add (real_of_num n) (real_of_num 1)))
    (real_sub (real_mul (real_of_num 1) (real_of_num 0)) (real_of_num 1)))
    (real_add
    (real_add
    (real_sub (real_mul (real_of_num n) (log (real_of_num n))) (real_of_num n))
    (real_of_num 1))
    (real_mul (real_of_num 2) (log (real_of_num n)))) [70]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),2,8,69;
    real_le
    (Re
    (vector_sub
    (vector_sub
    (complex_mul (Cx (real_add (real_of_num n) (real_of_num 1)))
    (Cx (log (real_add (real_of_num n) (real_of_num 1)))))
    (Cx (real_add (real_of_num n) (real_of_num 1))))
    (vector_sub (complex_mul (Cx (real_of_num 1)) (Cx (real_of_num 0)))
    (Cx (real_of_num 1)))))
    (real_add
    (real_add
    (real_sub (real_mul (real_of_num n) (log (real_of_num n))) (real_of_num n))
    (real_of_num 1))
    (real_mul (real_of_num 2) (log (real_of_num n)))) [71]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM CX_MUL; GSYM CX_SUB; GSYM CX_ADD; RE_CX]),2,8,70;
    real_le (sum (1..n) (\d. log (real_of_num d)))
    (sum (1..n) (\k. Re (clog (Cx (real_of_num k))))) /\
    real_le
    (Re
    (vector_sub
    (vector_sub
    (complex_mul (Cx (real_add (real_of_num n) (real_of_num 1)))
    (clog (Cx (real_add (real_of_num n) (real_of_num 1)))))
    (Cx (real_add (real_of_num n) (real_of_num 1))))
    (vector_sub (complex_mul (Cx (real_of_num 1)) (clog (Cx (real_of_num 1))))
    (Cx (real_of_num 1)))))
    (real_add
    (real_add
    (real_sub (real_mul (real_of_num n) (log (real_of_num n))) (real_of_num n))
    (real_of_num 1))
    (real_mul (real_of_num 2) (log (real_of_num n)))) [72] by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [GSYM CX_LOG;
  SUM_EQ_NUMSEG;
  REAL_OF_NUM_LT;
  LE_1;
  CLOG_1;
  ARITH_RULE (parse_term "2 <= n ==> 0 < n");
  RE_CX;
  REAL_ARITH (parse_term "&0 < &n + &1");
  REAL_EQ_IMP_LE]),2,8,71;
    real_le (sum (1..n) (\k. Re (clog (Cx (real_of_num k)))))
    (Re
    (vector_sub
    (vector_sub
    (complex_mul (Cx (real_add (real_of_num n) (real_of_num 1)))
    (clog (Cx (real_add (real_of_num n) (real_of_num 1)))))
    (Cx (real_add (real_of_num n) (real_of_num 1))))
    (vector_sub (complex_mul (Cx (real_of_num 1)) (clog (Cx (real_of_num 1))))
    (Cx (real_of_num 1)))))
    ==> real_le (sum (1..n) (\d. log (real_of_num d)))
    (real_add
    (real_add
    (real_sub (real_mul (real_of_num n) (log (real_of_num n)))
    (real_of_num n))
    (real_of_num 1))
    (real_mul (real_of_num 2) (log (real_of_num n)))) [73]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "y <= x /\\ a <= b ==> x <= a ==> y <= b"))),2,8,72;
    (1 <= n /\
    (!x.
    x IN
    closed_segment
    [Cx (real_of_num 1),Cx (real_add (real_of_num n) (real_of_num 1))]
    ==> ((\z. vector_sub (complex_mul z (clog z)) z) has_complex_derivative
     clog x)
    (at x)) /\
    (!x y.
    real_le (real_of_num 1) x /\
    real_le x y /\
    real_le y (real_add (real_of_num n) (real_of_num 1))
    ==> real_le (Re (clog (Cx x))) (Re (clog (Cx y))))
    ==> real_le (sum (1..n) (\k. Re (clog (Cx (real_of_num k)))))
    (Re
    (vector_sub
    (vector_sub
    (complex_mul (Cx (real_add (real_of_num n) (real_of_num 1)))
    (clog (Cx (real_add (real_of_num n) (real_of_num 1)))))
    (Cx (real_add (real_of_num n) (real_of_num 1))))
    (vector_sub
    (complex_mul (Cx (real_of_num 1)) (clog (Cx (real_of_num 1))))
    (Cx (real_of_num 1))))))
    ==> real_le (sum (1..n) (\d. log (real_of_num d)))
    (real_add
    (real_add
    (real_sub (real_mul (real_of_num n) (log (real_of_num n)))
    (real_of_num n))
    (real_of_num 1))
    (real_mul (real_of_num 2) (log (real_of_num n)))) [74]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ANTS_TAC),2,8,43,73;
    (1 <= n /\
    (!x.
    x IN
    closed_segment
    [Cx (real_of_num 1),Cx (real_add (real_of_num n) (real_of_num 1))]
    ==> ((\z. vector_sub (complex_mul z (clog z)) z) has_complex_derivative
     (\z. clog z) x)
    (at x)) /\
    (!x y.
    real_le (real_of_num 1) x /\
    real_le x y /\
    real_le y (real_add (real_of_num n) (real_of_num 1))
    ==> real_le (Re ((\z. clog z) (Cx x))) (Re ((\z. clog z) (Cx y))))
    ==> real_le (sum (1..n) (\k. Re ((\z. clog z) (Cx (real_of_num k)))))
    (Re
    (vector_sub
    ((\z. vector_sub (complex_mul z (clog z)) z)
    (Cx (real_add (real_of_num n) (real_of_num 1))))
    ((\z. vector_sub (complex_mul z (clog z)) z) (Cx (real_of_num 1))))))
    ==> real_le (sum (1..n) (\d. log (real_of_num d)))
    (real_add
    (real_add
    (real_sub (real_mul (real_of_num n) (log (real_of_num n)))
    (real_of_num n))
    (real_of_num 1))
    (real_mul (real_of_num 2) (log (real_of_num n)))) [75]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [])),2,8,74;
    real_le (sum (1..n) (\d. log (real_of_num d)))
    (real_add
    (real_add
    (real_sub (real_mul (real_of_num n) (log (real_of_num n))) (real_of_num n))
    (real_of_num 1))
    (real_mul (real_of_num 2) (log (real_of_num n)))) [76] by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "\\z. clog(z)";
     parse_term "\\z. z * clog z - z";
     parse_term "1";
     parse_term "n:num"] SUM_INTEGRAL_UBOUND_INCREASING)),2,8,75;
    n = 1
    ==> real_le
    (real_sub
    (real_add
    (real_sub (real_mul (real_of_num n) (log (real_of_num n)))
    (real_of_num n))
    (real_of_num 1))
    (real_mul (real_of_num 2) (log (real_of_num n))))
    (sum (2..n) (\d. log (real_of_num d))) [77]
    proof
      assume n = 1 [78];
      real_le
      (real_sub
       (real_add
        (real_sub (real_mul (real_of_num 1) (real_of_num 0))
        (real_of_num 1))
       (real_of_num 1))
      (real_mul (real_of_num 2) (real_of_num 0)))
      (real_of_num 0) [79]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),2,8,78;
      real_le
      (real_sub
       (real_add
        (real_sub (real_mul (real_of_num 1) (log (real_of_num 1)))
        (real_of_num 1))
       (real_of_num 1))
      (real_mul (real_of_num 2) (log (real_of_num 1))))
      (sum {} (\d. log (real_of_num d))) [80]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LOG_1; SUM_CLAUSES]),2,8,78,79;
      real_le
      (real_sub
       (real_add
        (real_sub (real_mul (real_of_num 1) (log (real_of_num 1)))
        (real_of_num 1))
       (real_of_num 1))
      (real_mul (real_of_num 2) (log (real_of_num 1))))
      (sum (2..1) (\d. log (real_of_num d))) [81]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV NUMSEG_CONV)),2,8,78,80;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),2,8,78,81;
    2 <= n
    ==> real_le
    (real_sub
    (real_add
    (real_sub (real_mul (real_of_num n) (log (real_of_num n)))
    (real_of_num n))
    (real_of_num 1))
    (real_mul (real_of_num 2) (log (real_of_num n))))
    (sum (2..n) (\d. log (real_of_num d))) [82]
    proof
      assume 2 <= n [83];
      !x.
          real_le (Re x) (real_of_num n)
          ==> real_le (real_of_num 1) (Re x)
          ==> Im x = (real_of_num 0)
          ==> ((\z. vector_sub (complex_mul z (clog z)) z) has_complex_derivative
               clog x)
              (at x) [84]
      proof
        let x be real^2;
        assume real_le (Re x) (real_of_num n) [85];
        assume real_le (real_of_num 1) (Re x) [86];
        assume Im x = (real_of_num 0) [87];
        real_le (real_of_num 1) (Re x)
        ==> Im x = (real_of_num 0)
        ==> real_lt (real_of_num 0) (Re x) [88]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REAL_ARITH_TAC),2,8,83,87,85;
        Im x = (real_of_num 0) ==> real_lt (real_of_num 0) (Re x) [89]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "&1 <= Re x")),2,8,83,87,86,85,88;
        x = Cx (real_of_num 0)
        ==> real_le (real_of_num 1) (Re x)
        ==> vector_sub
            (vector_add
             (complex_mul x
             (complex_mul (Cx (real_of_num 1)) (complex_inv x)))
            (complex_mul (Cx (real_of_num 1)) (clog x)))
            (Cx (real_of_num 1)) =
            clog x [90]
        proof
          assume x = Cx (real_of_num 0) [91];
          real_le (real_of_num 1) (real_of_num 0)
          ==> vector_sub
              (vector_add
               (complex_mul (Cx (real_of_num 0))
               (complex_mul (Cx (real_of_num 1))
               (complex_inv (Cx (real_of_num 0)))))
              (complex_mul (Cx (real_of_num 1))
              (clog (Cx (real_of_num 0)))))
              (Cx (real_of_num 1)) =
              clog (Cx (real_of_num 0)) [92]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),2,8,83,87,85,91;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [RE_CX]),2,8,83,87,85,91,92;
        ~(x = Cx (real_of_num 0))
        ==> real_le (real_of_num 1) (Re x)
        ==> vector_sub
            (vector_add
             (complex_mul x
             (complex_mul (Cx (real_of_num 1)) (complex_inv x)))
            (complex_mul (Cx (real_of_num 1)) (clog x)))
            (Cx (real_of_num 1)) =
            clog x [93]
        proof
          assume ~(x = Cx (real_of_num 0)) [94];
          ~(x = Cx (real_of_num 0))
          ==> real_le (real_of_num 1) (Re x)
          ==> vector_sub
              (vector_add
               (complex_mul x
               (complex_mul (Cx (real_of_num 1)) (complex_inv x)))
              (complex_mul (Cx (real_of_num 1)) (clog x)))
              (Cx (real_of_num 1)) =
              clog x [95]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (CONV_TAC COMPLEX_FIELD),2,8,83,87,85;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(x = Cx(&0))")),2,8,83,87,85,94,95;
        real_le (real_of_num 1) (Re x)
        ==> vector_sub
            (vector_add
             (complex_mul x
             (complex_mul (Cx (real_of_num 1)) (complex_inv x)))
            (complex_mul (Cx (real_of_num 1)) (clog x)))
            (Cx (real_of_num 1)) =
            clog x [96]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "x = Cx(&0)")),2,8,83,87,85,90,93;
        vector_sub
        (vector_add
         (complex_mul x
         (complex_mul (Cx (real_of_num 1)) (complex_inv x)))
        (complex_mul (Cx (real_of_num 1)) (clog x)))
        (Cx (real_of_num 1)) =
        clog x [97]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "&1 <= Re x")),2,8,83,87,86,85,96;
        (Im x = (real_of_num 0) ==> real_lt (real_of_num 0) (Re x)) /\
        vector_sub
        (vector_add
         (complex_mul x
         (complex_mul (Cx (real_of_num 1)) (complex_inv x)))
        (complex_mul (Cx (real_of_num 1)) (clog x)))
        (Cx (real_of_num 1)) =
        clog x [98]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),2,8,83,87,86,85,89,97;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (COMPLEX_DIFF_TAC),2,8,83,87,86,85,98;
      !x.
          real_le (Re x) (real_of_num 1)
          ==> real_le (real_of_num n) (Re x)
          ==> Im x = (real_of_num 0)
          ==> ((\z. vector_sub (complex_mul z (clog z)) z) has_complex_derivative
               clog x)
              (at x) [99]
      proof
        let x be real^2;
        assume real_le (Re x) (real_of_num 1) [100];
        assume real_le (real_of_num n) (Re x) [101];
        assume Im x = (real_of_num 0) [102];
        real_le (real_of_num 2) (real_of_num n)
        ==> ((\z. vector_sub (complex_mul z (clog z)) z) has_complex_derivative
             clog x)
            (at x) [103]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),2,8,102,101,100;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM REAL_OF_NUM_LE]))),2,8,83,102,101,100,103;
      !x.
          Im x = (real_of_num 0) /\
          (real_le (real_of_num 1) (Re x) /\
           real_le (Re x) (real_of_num n) \/
           real_le (real_of_num n) (Re x) /\
           real_le (Re x) (real_of_num 1))
          ==> ((\z. vector_sub (complex_mul z (clog z)) z) has_complex_derivative
               clog x)
              (at x) [104]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (REPEAT STRIP_TAC),2,8,83,84,99;
      !x.
          x IN closed_segment [Cx (real_of_num 1),Cx (real_of_num n)]
          ==> ((\z. vector_sub (complex_mul z (clog z)) z) has_complex_derivative
               clog x)
              (at x) [105]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_SEGMENT_CX_GEN]),2,8,83,104;
      !a b.
          real_le (real_of_num 1) a /\
          real_le a b /\
          real_le b (real_of_num n)
          ==> real_le (Re (clog (Cx a))) (Re (clog (Cx b))) [106]
      proof
        let a b be real;
        real_le b (real_of_num n)
        ==> real_le a b
        ==> real_le (real_of_num 1) a
        ==> real_le (Re (clog (Cx a))) (Re (clog (Cx b))) [107]
        proof
          assume real_le b (real_of_num n) [108];
          assume real_le a b [109];
          assume real_le (real_of_num 1) a [110];
          real_lt (real_of_num 0) a /\ real_lt (real_of_num 0) b [111]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),2,8,83,110,109,108;
          real_lt (real_of_num 0) a /\ real_lt (real_of_num 0) b
          ==> real_le (Re (clog (Cx a))) (Re (clog (Cx b))) [112]
          proof
            assume real_lt (real_of_num 0) a /\
                   real_lt (real_of_num 0) b [113];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [GSYM CX_LOG; RE_CX; LOG_MONO_LE_IMP]),2,8,83,110,109,108,113;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&0 < a /\\ &0 < b") ASSUME_TAC),2,8,83,110,109,108,111,112;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),2,8,83,107;
      !x y.
          real_le (real_of_num 1) x /\
          real_le x y /\
          real_le y (real_of_num n)
          ==> real_le (Re (clog (Cx x))) (Re (clog (Cx y))) [114]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "a:real"; parse_term "b:real"]),2,8,83,106;
      (!x.
           x IN closed_segment [Cx (real_of_num 1),Cx (real_of_num n)]
           ==> ((\z. vector_sub (complex_mul z (clog z)) z) has_complex_derivative
                clog x)
               (at x)) /\
      (!x y.
           real_le (real_of_num 1) x /\
           real_le x y /\
           real_le y (real_of_num n)
           ==> real_le (Re (clog (Cx x))) (Re (clog (Cx y)))) [115]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),2,8,83,105,114;
      (!x.
           x IN
           closed_segment
           [Cx (real_sub (real_of_num 2) (real_of_num 1)),
            Cx (real_of_num n)]
           ==> ((\z. vector_sub (complex_mul z (clog z)) z) has_complex_derivative
                clog x)
               (at x)) /\
      (!x y.
           real_le (real_sub (real_of_num 2) (real_of_num 1)) x /\
           real_le x y /\
           real_le y (real_of_num n)
           ==> real_le (Re (clog (Cx x))) (Re (clog (Cx y)))) [116]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),2,8,83,115;
      2 <= n /\
      (!x.
           x IN
           closed_segment
           [Cx (real_sub (real_of_num 2) (real_of_num 1)),
            Cx (real_of_num n)]
           ==> ((\z. vector_sub (complex_mul z (clog z)) z) has_complex_derivative
                clog x)
               (at x)) /\
      (!x y.
           real_le (real_sub (real_of_num 2) (real_of_num 1)) x /\
           real_le x y /\
           real_le y (real_of_num n)
           ==> real_le (Re (clog (Cx x))) (Re (clog (Cx y)))) [117]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),2,8,83,83,116;
      real_le (real_of_num 1) (real_of_num n) [118]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_LE]),2,8,83,9;
      real_le (real_of_num 0) (log (real_of_num n)) [119]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LOG_POS),2,8,83,118;
      real_le (real_of_num 0) (log (real_of_num n))
      ==> real_le
          (real_sub
           (real_add
            (real_sub (real_mul (real_of_num n) (log (real_of_num n)))
            (real_of_num n))
           (real_of_num 1))
          (real_mul (real_of_num 2) (log (real_of_num n))))
          (real_add
           (real_sub (real_mul (real_of_num n) (log (real_of_num n)))
           (real_of_num n))
          (real_of_num 1)) [120]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),2,8,83;
      real_le
      (real_sub
       (real_add
        (real_sub (real_mul (real_of_num n) (log (real_of_num n)))
        (real_of_num n))
       (real_of_num 1))
      (real_mul (real_of_num 2) (log (real_of_num n))))
      (real_add
       (real_sub (real_mul (real_of_num n) (log (real_of_num n)))
       (real_of_num n))
      (real_of_num 1)) [121]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&0 <= log(&n)") MP_TAC),2,8,83,119,120;
      real_le
      (real_sub
       (real_add
        (real_sub (real_mul (real_of_num n) (log (real_of_num n)))
        (real_of_num n))
       (real_of_num 1))
      (real_mul (real_of_num 2) (log (real_of_num n))))
      (real_sub
       (real_sub (real_mul (real_of_num n) (log (real_of_num n)))
       (real_of_num n))
      (real_neg (real_of_num 1))) [122]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_SUB_RNEG]),2,8,83,121;
      real_le
      (real_sub
       (real_add
        (real_sub (real_mul (real_of_num n) (log (real_of_num n)))
        (real_of_num n))
       (real_of_num 1))
      (real_mul (real_of_num 2) (log (real_of_num n))))
      (real_sub
       (real_sub (real_mul (real_of_num n) (log (real_of_num n)))
       (real_of_num n))
      (real_sub (real_mul (real_of_num 1) (real_of_num 0))
      (real_of_num 1))) [123]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),2,8,83,122;
      real_le
      (real_sub
       (real_add
        (real_sub (real_mul (real_of_num n) (log (real_of_num n)))
        (real_of_num n))
       (real_of_num 1))
      (real_mul (real_of_num 2) (log (real_of_num n))))
      (Re
      (vector_sub
       (vector_sub
        (complex_mul (Cx (real_of_num n)) (Cx (log (real_of_num n))))
       (Cx (real_of_num n)))
      (vector_sub
       (complex_mul (Cx (real_of_num 1)) (Cx (real_of_num 0)))
      (Cx (real_of_num 1))))) [124]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM CX_MUL; GSYM CX_SUB; GSYM CX_ADD; RE_CX]),2,8,83,123;
      real_le
      (real_sub
       (real_add
        (real_sub (real_mul (real_of_num n) (log (real_of_num n)))
        (real_of_num n))
       (real_of_num 1))
      (real_mul (real_of_num 2) (log (real_of_num n))))
      (Re
      (vector_sub
       (vector_sub
        (complex_mul (Cx (real_of_num n)) (clog (Cx (real_of_num n))))
       (Cx (real_of_num n)))
      (vector_sub
       (complex_mul (Cx (real_of_num 1)) (clog (Cx (real_of_num 1))))
      (Cx (real_of_num 1))))) /\
      real_le (sum (2..n) (\k. Re (clog (Cx (real_of_num k)))))
      (sum (2..n) (\d. log (real_of_num d))) [125] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [GSYM CX_LOG;
  SUM_EQ_NUMSEG;
  REAL_OF_NUM_LT;
  LE_1;
  CLOG_1;
  ARITH_RULE (parse_term "2 <= n ==> 0 < n");
  RE_CX;
  REAL_ARITH (parse_term "&0 < &n + &1");
  REAL_EQ_IMP_LE]),2,8,83,124;
      real_le
      (Re
      (vector_sub
       (vector_sub
        (complex_mul (Cx (real_of_num n)) (clog (Cx (real_of_num n))))
       (Cx (real_of_num n)))
      (vector_sub
       (complex_mul (Cx (real_of_num 1)) (clog (Cx (real_of_num 1))))
      (Cx (real_of_num 1)))))
      (sum (2..n) (\k. Re (clog (Cx (real_of_num k)))))
      ==> real_le
          (real_sub
           (real_add
            (real_sub (real_mul (real_of_num n) (log (real_of_num n)))
            (real_of_num n))
           (real_of_num 1))
          (real_mul (real_of_num 2) (log (real_of_num n))))
          (sum (2..n) (\d. log (real_of_num d))) [126]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "y <= x /\\ a <= b ==> x <= a ==> y <= b"))),2,8,83,125;
      real_le
      (Re
      (vector_sub
       (vector_sub
        (complex_mul (Cx (real_of_num n)) (clog (Cx (real_of_num n))))
       (Cx (real_of_num n)))
      (vector_sub
       (complex_mul (Cx (real_sub (real_of_num 2) (real_of_num 1)))
       (clog (Cx (real_sub (real_of_num 2) (real_of_num 1)))))
      (Cx (real_sub (real_of_num 2) (real_of_num 1))))))
      (sum (2..n) (\k. Re (clog (Cx (real_of_num k)))))
      ==> real_le
          (real_sub
           (real_add
            (real_sub (real_mul (real_of_num n) (log (real_of_num n)))
            (real_of_num n))
           (real_of_num 1))
          (real_mul (real_of_num 2) (log (real_of_num n))))
          (sum (2..n) (\d. log (real_of_num d))) [127]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),2,8,83,126;
      (2 <= n /\
       (!x.
            x IN
            closed_segment
            [Cx (real_sub (real_of_num 2) (real_of_num 1)),
             Cx (real_of_num n)]
            ==> ((\z. vector_sub (complex_mul z (clog z)) z) has_complex_derivative
                 clog x)
                (at x)) /\
       (!x y.
            real_le (real_sub (real_of_num 2) (real_of_num 1)) x /\
            real_le x y /\
            real_le y (real_of_num n)
            ==> real_le (Re (clog (Cx x))) (Re (clog (Cx y))))
       ==> real_le
           (Re
           (vector_sub
            (vector_sub
             (complex_mul (Cx (real_of_num n))
             (clog (Cx (real_of_num n))))
            (Cx (real_of_num n)))
           (vector_sub
            (complex_mul
             (Cx (real_sub (real_of_num 2) (real_of_num 1)))
            (clog (Cx (real_sub (real_of_num 2) (real_of_num 1)))))
           (Cx (real_sub (real_of_num 2) (real_of_num 1))))))
           (sum (2..n) (\k. Re (clog (Cx (real_of_num k))))))
      ==> real_le
          (real_sub
           (real_add
            (real_sub (real_mul (real_of_num n) (log (real_of_num n)))
            (real_of_num n))
           (real_of_num 1))
          (real_mul (real_of_num 2) (log (real_of_num n))))
          (sum (2..n) (\d. log (real_of_num d))) [128]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),2,8,83,117,127;
      (2 <= n /\
       (!x.
            x IN
            closed_segment
            [Cx (real_sub (real_of_num 2) (real_of_num 1)),
             Cx (real_of_num n)]
            ==> ((\z. vector_sub (complex_mul z (clog z)) z) has_complex_derivative
                 (\z. clog z) x)
                (at x)) /\
       (!x y.
            real_le (real_sub (real_of_num 2) (real_of_num 1)) x /\
            real_le x y /\
            real_le y (real_of_num n)
            ==> real_le (Re ((\z. clog z) (Cx x)))
                (Re ((\z. clog z) (Cx y))))
       ==> real_le
           (Re
           (vector_sub
            ((\z. vector_sub (complex_mul z (clog z)) z)
            (Cx (real_of_num n)))
           ((\z. vector_sub (complex_mul z (clog z)) z)
           (Cx (real_sub (real_of_num 2) (real_of_num 1))))))
           (sum (2..n) (\k. Re ((\z. clog z) (Cx (real_of_num k))))))
      ==> real_le
          (real_sub
           (real_add
            (real_sub (real_mul (real_of_num n) (log (real_of_num n)))
            (real_of_num n))
           (real_of_num 1))
          (real_mul (real_of_num 2) (log (real_of_num n))))
          (sum (2..n) (\d. log (real_of_num d))) [129]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [])),2,8,83,128;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "\\z. clog(z)";
     parse_term "\\z. z * clog z - z";
     parse_term "2";
     parse_term "n:num"] SUM_INTEGRAL_LBOUND_INCREASING)),2,8,83,129;
    real_le
    (real_sub
    (real_add
    (real_sub (real_mul (real_of_num n) (log (real_of_num n))) (real_of_num n))
    (real_of_num 1))
    (real_mul (real_of_num 2) (log (real_of_num n))))
    (sum (2..n) (\d. log (real_of_num d))) [130]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (FIRST_ASSUM
  ((o) DISJ_CASES_TAC
     (MATCH_MP (ARITH_RULE (parse_term "~(n = 0) ==> n = 1 \\/ 2 <= n"))))),2,8,77,82;
    real_le
    (real_sub
    (real_add
    (real_sub (real_mul (real_of_num n) (log (real_of_num n))) (real_of_num n))
    (real_of_num 1))
    (real_mul (real_of_num 2) (log (real_of_num n))))
    (real_add (log (real_of_num 1)) (sum (1 + 1..n) (\d. log (real_of_num d)))) [131]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LOG_1; REAL_ADD_LID; ARITH]),2,8,130;
    real_le
    (real_sub
    (real_add
    (real_sub (real_mul (real_of_num n) (log (real_of_num n))) (real_of_num n))
    (real_of_num 1))
    (real_mul (real_of_num 2) (log (real_of_num n))))
    (sum (1..n) (\d. log (real_of_num d))) [132]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [SUM_CLAUSES_LEFT; ARITH_RULE (parse_term "1 <= n <=> ~(n = 0)")]),2,8,131;
    real_le (sum (1..n) (\d. log (real_of_num d)))
    (real_add
    (real_add
    (real_sub (real_mul (real_of_num n) (log (real_of_num n))) (real_of_num n))
    (real_of_num 1))
    (real_mul (real_of_num 2) (log (real_of_num n)))) /\
    real_le
    (real_sub
    (real_add
    (real_sub (real_mul (real_of_num n) (log (real_of_num n))) (real_of_num n))
    (real_of_num 1))
    (real_mul (real_of_num 2) (log (real_of_num n))))
    (sum (1..n) (\d. log (real_of_num d))) [133]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),2,8,76,132;
    real_le
    (real_abs
    (real_sub (sum (1..n) (\d. log (real_of_num d)))
    (real_add
    (real_sub (real_mul (real_of_num n) (log (real_of_num n))) (real_of_num n))
    (real_of_num 1))))
    (real_mul (real_of_num 2) (log (real_of_num n))) [134]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [REAL_ARITH (parse_term "abs(x - y) <= e <=> x <= y + e /\\ y - e <= x")]),2,8,133;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [LOG_FACT]),2,8,134;
qed
  by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 1")),2,3,7;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The Mangoldt function and its key expansion.                              *)
(* ------------------------------------------------------------------------- *)

let mangoldt = new_definition
 `mangoldt n = if ?p k. 1 <= k /\ prime p /\ n = p EXP k
               then log(&(@p. prime p /\ p divides n))
               else &0`;;

let MANGOLDT_1 = Miz3_inline.prove
 (`mangoldt 1 = &0`,
  ("@binding:Examples/mangoldt.ml:163:4:MANGOLDT_1:0", {miz|mangoldt 1 = &0
proof
  (if exists p k. 1 <= k /\ prime p /\ p EXP k = 1
   then log (&(@p. prime p /\ p divides 1))
   else &0) =
  &0 [sufficient2] by (REWRITE_TAC [EXP_EQ_1] THEN MESON_TAC [PRIME_1; ARITH_RULE `~(1 <= 0)`]);
  (if exists p k. 1 <= k /\ prime p /\ 1 = p EXP k
   then log (&(@p. prime p /\ p divides 1))
   else &0) =
  &0 [sufficient] by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [EQ_SYM_EQ], sufficient2;
qed by REWRITE_TAC [mangoldt], sufficient;
|miz}));;

let MANGOLDT_PRIMEPOW = Miz3_inline.prove
 (`!p k. prime p ==> mangoldt(p EXP k) = if 1 <= k then log(&p) else &0`,
  ("@binding:Examples/mangoldt.ml:169:4:MANGOLDT_PRIMEPOW:0", {miz|!p k.
    prime p
    ==> mangoldt (p EXP k) =
        (if 1 <= k then log (real_of_num p) else (real_of_num 0)) [1]
proof
  !k p.
      prime p
      ==> mangoldt (p EXP k) =
          (if 1 <= k then log (real_of_num p) else (real_of_num 0)) [2]
  proof
    let k p be num;
    assume prime p [3];
    1 <= k
    ==> log (real_of_num (@p'. prime p' /\ num_divides p' (p EXP k))) =
    (if T then log (real_of_num p) else (real_of_num 0)) [4]
    proof
      assume 1 <= k [5];
      !y. (\p'. prime p' /\ (?i. i <= k /\ p' = p EXP i)) y = y = p [6]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [PRIME_DIVEXP; prime; PRIME_1; DIVIDES_REFL; EXP_1])),3,5;
      (@p'. prime p' /\ (?i. i <= k /\ p' = p EXP i)) = p [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SELECT_UNIQUE),3,5,6;
      (@p'. prime p' /\ num_divides p' (p EXP k)) = p [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [DIVIDES_PRIMEPOW]),3,5,7;
      log (real_of_num (@p'. prime p' /\ num_divides p' (p EXP k))) =
      log (real_of_num p) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT AP_TERM_TAC),3,5,8;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,5,9;
    ~(1 <= k)
    ==> (real_of_num 0) = (if F then log (real_of_num p) else (real_of_num 0)) [10]
    proof
      assume ~(1 <= k) [11];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),3,11;
    (if 1 <= k
     then log (real_of_num (@p'. prime p' /\ num_divides p' (p EXP k)))
     else (real_of_num 0)) =
    (if 1 <= k then log (real_of_num p) else (real_of_num 0)) [12]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),3,4,10;
    (if ?p' k'. k = k' /\ p = p' /\ 1 <= k' /\ prime p'
     then log (real_of_num (@p'. prime p' /\ num_divides p' (p EXP k)))
     else (real_of_num 0)) =
    (if 1 <= k then log (real_of_num p) else (real_of_num 0)) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [UNWIND_THM1]),3,12;
    (if ?p' k'. ~(1 <= k' /\ prime p' ==> ~(p = p' /\ k = k'))
     then log (real_of_num (@p'. prime p' /\ num_divides p' (p EXP k)))
     else (real_of_num 0)) =
    (if 1 <= k then log (real_of_num p) else (real_of_num 0)) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [TAUT (parse_term "~(a /\\ b ==> ~(c /\\ d)) <=> d /\\ c /\\ a /\\ b")]),3,13;
    (if ?p' k'. ~(1 <= k' /\ prime p' ==> ~(p EXP k = p' EXP k'))
     then log (real_of_num (@p'. prime p' /\ num_divides p' (p EXP k)))
     else (real_of_num 0)) =
    (if 1 <= k then log (real_of_num p) else (real_of_num 0)) [15]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [EQ_PRIME_EXP; LE_1]),3,14;
    (if ?p' k'. 1 <= k' /\ prime p' /\ p EXP k = p' EXP k'
     then log (real_of_num (@p'. prime p' /\ num_divides p' (p EXP k)))
     else (real_of_num 0)) =
    (if 1 <= k then log (real_of_num p) else (real_of_num 0)) [16]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "a /\\ b /\\ c <=> ~(a /\\ b ==> ~c)")]),3,15;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [mangoldt]),3,16;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MANGOLDT_POS_LE = Miz3_inline.prove
 (`!n. &0 <= mangoldt n`,
  ("@binding:Examples/mangoldt.ml:180:4:MANGOLDT_POS_LE:0", {miz|!n. real_le (real_of_num 0) (mangoldt n) [1]
proof
  let n be num;
  (?p k. 1 <= k /\ prime p /\ n = p EXP k)
  ==> real_le (real_of_num 0) (mangoldt n) [2]
  proof
    assume ?p k. 1 <= k /\ prime p /\ n = p EXP k [3];
    !p k.
    n = p EXP k
    ==> prime p
    ==> 1 <= k
    ==> real_le (real_of_num 0) (mangoldt n) [4]
    proof
      let p k be num;
      assume n = p EXP k [5];
      assume prime p [6];
      assume 1 <= k [7];
      2 <= p ==> 1 <= p [8] by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),7,5;
      1 <= p [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP PRIME_GE_2))),7,6,5,8;
      real_le (real_of_num 1) (real_of_num p) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_LE]),7,6,5,9;
      real_le (real_of_num 0) (log (real_of_num p)) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LOG_POS),7,6,5,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [MANGOLDT_PRIMEPOW]),7,6,5,11;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM (REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC)),3,4;
  ~(?p k. 1 <= k /\ prime p /\ n = p EXP k)
  ==> real_le (real_of_num 0) (mangoldt n) [12]
  proof
    assume ~(?p k. 1 <= k /\ prime p /\ n = p EXP k) [13];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [mangoldt; REAL_LE_REFL]),13;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "?p k. 1 <= k /\\ prime p /\\ n = p EXP k")),2,12;
|miz}));;

let LOG_MANGOLDT_SUM = Miz3_inline.prove
 (`!n. ~(n = 0) ==> log(&n) = sum {d | d divides n} (\d. mangoldt(d))`,
  ("@binding:Examples/mangoldt.ml:189:4:LOG_MANGOLDT_SUM:0", {miz|!n.
    ~(n = 0)
    ==> log (real_of_num n) =
        sum {d | num_divides d n} (\d. mangoldt d) [1]
proof
  let n be num;
  assume ~(n = 0) [2];
  n = 1
  ==> log (real_of_num n) = sum {d | num_divides d n} (\d. mangoldt d) [3]
  proof
    assume n = 1 [4];
    (real_of_num 0) =
    (if ?p k. 1 <= k /\ prime p /\ (p = 1 \/ k = 0)
     then log (real_of_num (@p. prime p /\ num_divides p 1))
     else (real_of_num 0)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [PRIME_1; ARITH_RULE (parse_term "~(1 <= 0)")]),2,4;
    (real_of_num 0) =
    (if ?p k. 1 <= k /\ prime p /\ p EXP k = 1
     then log (real_of_num (@p. prime p /\ num_divides p 1))
     else (real_of_num 0)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXP_EQ_1]),2,4,5;
    (real_of_num 0) =
    (if ?p k. 1 <= k /\ prime p /\ 1 = p EXP k
     then log (real_of_num (@p. prime p /\ num_divides p 1))
     else (real_of_num 0)) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [EQ_SYM_EQ]),2,4,6;
    (real_of_num 0) = sum {1} (\d. mangoldt d) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SUM_SING; mangoldt]),2,4,7;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC
  [LOG_1; DIVIDES_ONE; SET_RULE (parse_term "{x | x = a} = {a}")]),2,4,8;
  ~(n = 1)
  ==> log (real_of_num n) = sum {d | num_divides d n} (\d. mangoldt d) [9]
  proof
    assume ~(n = 1) [10];
    1 < n [11] by MIZ3_HOL_CONTEXT [""; ""] (ASM_ARITH_TAC),2,10;
    !a b.
    log (real_of_num b) = sum {d | num_divides d b} (\d. mangoldt d)
    ==> log (real_of_num a) = sum {d | num_divides d a} (\d. mangoldt d)
    ==> num_coprime (a,b)
    ==> 1 < b
    ==> 1 < a
    ==> log (real_of_num (a * b)) =
    sum {d | num_divides d (a * b)} (\d. mangoldt d) [12]
    proof
      let a b be num;
      assume log (real_of_num b) =
             sum {d | num_divides d b} (\d. mangoldt d) [13];
      assume log (real_of_num a) =
             sum {d | num_divides d a} (\d. mangoldt d) [14];
      assume num_coprime (a,b) [15];
      assume 1 < b [16];
      assume 1 < a [17];
      !x.
          num_divides x a /\ num_divides x b
          ==> mangoldt x = (real_of_num 0) [18]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [coprime; MANGOLDT_1]),17,16,15,14,13;
      !x.
          x IN {d | num_divides d a} /\ x IN {d | num_divides d b}
          ==> mangoldt x = (real_of_num 0) [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),17,16,15,14,13,18;
      FINITE {d | num_divides d a} /\
      FINITE {d | num_divides d b} /\
      (!x.
           x IN {d | num_divides d a} /\ x IN {d | num_divides d b}
           ==> mangoldt x = (real_of_num 0)) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_DIVISORS; ARITH_RULE (parse_term "1 < n ==> ~(n = 0)")]),17,16,15,14,13,19;
      FINITE {d | num_divides d a} /\
      FINITE {d | num_divides d b} /\
      (!x.
           x IN {d | num_divides d a} INTER {d | num_divides d b}
           ==> (\d. mangoldt d) x = (real_of_num 0)) [21]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INTER])),17,16,15,14,13,20;
      sum ({d | num_divides d a} UNION {d | num_divides d b})
      (\d. mangoldt d) =
      real_add (sum {d | num_divides d a} (\d. mangoldt d))
      (sum {d | num_divides d b} (\d. mangoldt d)) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_UNION_NONZERO),17,16,15,14,13,21;
      real_add (sum {d | num_divides d a} (\d. mangoldt d))
      (sum {d | num_divides d b} (\d. mangoldt d)) =
      sum ({d | num_divides d a} UNION {d | num_divides d b})
      (\d. mangoldt d) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),17,16,15,14,13,22;
      !d.
          num_divides d (a * b) /\
          ~(num_divides d a \/ num_divides d b)
          ==> mangoldt d = (real_of_num 0) [24]
      proof
        let d be num;
        ~(num_divides d a \/ num_divides d b)
        ==> num_divides d (a * b)
        ==> mangoldt d = (real_of_num 0) [25]
        proof
          assume ~(num_divides d a \/ num_divides d b) [26];
          assume num_divides d (a * b) [27];
          (?p k. 1 <= k /\ prime p /\ d = p EXP k)
          ==> log (real_of_num (@p. prime p /\ num_divides p d)) =
              (real_of_num 0) [28]
          proof
            assume ?p k. 1 <= k /\ prime p /\ d = p EXP k [29];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_DIVPROD_POW]),17,16,15,14,13,27,26,29;
          ~(?p k. 1 <= k /\ prime p /\ d = p EXP k)
          ==> (real_of_num 0) = (real_of_num 0) [30]
          proof
            assume ~(?p k. 1 <= k /\ prime p /\ d = p EXP k) [31];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),17,16,15,14,13,27,26,31;
          (if ?p k. 1 <= k /\ prime p /\ d = p EXP k
           then log (real_of_num (@p. prime p /\ num_divides p d))
           else (real_of_num 0)) =
          (real_of_num 0) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),17,16,15,14,13,27,26,28,30;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [mangoldt]),17,16,15,14,13,27,26,32;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),17,16,15,14,13,25;
      !x.
          num_divides x (a * b) /\
          ~(num_divides x a \/ num_divides x b)
          ==> mangoldt x = (real_of_num 0) [33]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "d:num")),17,16,15,14,13,24;
      ({d | num_divides d a} SUBSET {d | num_divides d (a * b)} /\
       {d | num_divides d b} SUBSET {d | num_divides d (a * b)}) /\
      (!x.
           x IN {d | num_divides d (a * b)} /\
           ~(x IN {d | num_divides d a} \/ x IN {d | num_divides d b})
           ==> mangoldt x = (real_of_num 0)) [34]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [SUBSET; IN_ELIM_THM; DIVIDES_LMUL; DIVIDES_RMUL]),17,16,15,14,13,33;
      {d | num_divides d a} UNION {d | num_divides d b} SUBSET
      {d | num_divides d (a * b)} /\
      (!x.
           x IN {d | num_divides d (a * b)} /\
           ~(x IN {d | num_divides d a} UNION {d | num_divides d b})
           ==> (\d. mangoldt d) x = (real_of_num 0)) [35]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNION_SUBSET; IN_UNION])),17,16,15,14,13,34;
      sum {d | num_divides d (a * b)} (\d. mangoldt d) =
      sum ({d | num_divides d a} UNION {d | num_divides d b})
      (\d. mangoldt d) [36]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_SUPERSET),17,16,15,14,13,35;
      sum ({d | num_divides d a} UNION {d | num_divides d b})
      (\d. mangoldt d) =
      sum {d | num_divides d (a * b)} (\d. mangoldt d) [37]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),17,16,15,14,13,36;
      real_add (sum {d | num_divides d a} (\d. mangoldt d))
      (sum {d | num_divides d b} (\d. mangoldt d)) =
      sum ({d | num_divides d a} UNION {d | num_divides d b})
      (\d. mangoldt d) /\
      sum ({d | num_divides d a} UNION {d | num_divides d b})
      (\d. mangoldt d) =
      sum {d | num_divides d (a * b)} (\d. mangoldt d) [38]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),17,16,15,14,13,23,37;
      ?y.
          real_add (sum {d | num_divides d a} (\d. mangoldt d))
          (sum {d | num_divides d b} (\d. mangoldt d)) =
          y /\
          y = sum {d | num_divides d (a * b)} (\d. mangoldt d) [39]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "sum ({d | d divides a} UNION {d | d divides b}) (\\d. mangoldt d)")),17,16,15,14,13,38;
      real_add (sum {d | num_divides d a} (\d. mangoldt d))
      (sum {d | num_divides d b} (\d. mangoldt d)) =
      sum {d | num_divides d (a * b)} (\d. mangoldt d) [40]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),17,16,15,14,13,39;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [LOG_MUL;
  GSYM REAL_OF_NUM_MUL;
  REAL_OF_NUM_LT;
  ARITH_RULE (parse_term "1 < a ==> 0 < a")]),17,16,15,14,13,40;
    !p k.
    prime p
    ==> log (real_of_num (p EXP k)) =
    sum {d | num_divides d (p EXP k)} (\d. mangoldt d) [41]
    proof
      let p k be num;
      assume prime p [42];
      real_mul (real_of_num k) (log (real_of_num p)) =
      sum (1..k) (\x. log (real_of_num p)) [43]
        by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [SUM_CONST; CARD_NUMSEG_1; FINITE_NUMSEG]),42;
      log (real_pow (real_of_num p) k) =
      sum (1..k) (\x. log (real_of_num p)) [44]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [LOG_POW; PRIME_IMP_NZ; REAL_OF_NUM_LT; LT_NZ]),42,43;
      log (real_pow (real_of_num p) k) =
      sum {x | 1 <= x /\ x <= k} (\x. log (real_of_num p)) [45]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM numseg]),42,44;
      log (real_pow (real_of_num p) k) =
      sum {x | x <= k /\ 1 <= x} (\x. log (real_of_num p)) [46]
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [CONJ_SYM]),42,45;
      log (real_pow (real_of_num p) k) =
      sum {i | i <= k}
      (\x. if 1 <= x then log (real_of_num p) else (real_of_num 0)) [47]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [GSYM SUM_RESTRICT_SET; IN_ELIM_THM; FINITE_NUMSEG_LE]),42,46;
      log (real_pow (real_of_num p) k) =
      sum {i | i <= k} ((\d. mangoldt d) o (\i. p EXP i)) [48]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [MANGOLDT_PRIMEPOW; o_DEF]),42,47;
      log (real_pow (real_of_num p) k) =
      sum (IMAGE (\i. p EXP i) {i | i <= k}) (\d. mangoldt d) [49] by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [EQ_EXP;
  SUM_IMAGE;
  PRIME_GE_2;
  ARITH_RULE (parse_term "2 <= p ==> ~(p = 0) /\\ ~(p = 1)")]),42,48;
      log (real_pow (real_of_num p) k) =
      sum {d | ?i. i <= k /\ d = p EXP i} (\d. mangoldt d) [50]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [SET_RULE
     (parse_term
        "{d | ?i. i <= k /\\ d = p EXP i} =\n                        IMAGE (\\i. p EXP i) {i | i <= k}")]),42,49;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [DIVIDES_PRIMEPOW; GSYM REAL_OF_NUM_POW]),42,50;
    (!a b.
    1 < a /\
    1 < b /\
    num_coprime (a,b) /\
    log (real_of_num a) = sum {d | num_divides d a} (\d. mangoldt d) /\
    log (real_of_num b) = sum {d | num_divides d b} (\d. mangoldt d)
    ==> log (real_of_num (a * b)) =
    sum {d | num_divides d (a * b)} (\d. mangoldt d)) /\
    (!p k.
    prime p
    ==> log (real_of_num (p EXP k)) =
    sum {d | num_divides d (p EXP k)} (\d. mangoldt d)) [51]
      by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),12,41;
    !n.
    1 < n
    ==> log (real_of_num n) = sum {d | num_divides d n} (\d. mangoldt d) [52]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC INDUCT_COPRIME),51;
    1 < n ==> log (real_of_num n) = sum {d | num_divides d n} (\d. mangoldt d) [53]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),2,10,52;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "1 < n") MP_TAC),2,10,11,53;
qed
  by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n = 1")),2,3,9;
|miz}));;

let MANGOLDT = Miz3_inline.prove
 (`!n. log(&(FACT n)) = sum(1..n) (\d. mangoldt(d) * floor(&n / &d))`,
  ("@binding:Examples/mangoldt.ml:227:4:MANGOLDT:0", {miz|!n. (log (&(FACT n)) = sum (1..n) (\d. mangoldt d * floor (&n / &d)))
proof
  let n be num;
  exists y.
      sum (1..n) (\d. log (&d)) = y /\
      y = sum (1..n) (\d. mangoldt d * floor (&n / &d)) [sufficient2]
  proof
    take sum (1..n) (\m. sum {d | d divides m} (\d. mangoldt d));
    exists y.
        sum (1..n) (\m. sum {d | d divides m} (\d. mangoldt d)) = y /\
        y = sum (1..n) (\d. mangoldt d * floor (&n / &d)) [sufficient4]
    proof
      take sum (1..n)
      (\m. sum (1..n) (\d. mangoldt d * (if d divides m then &1 else &0)));
      thus sum (1..n) (\m. sum {d | d divides m} (\d. mangoldt d)) =
      sum (1..n)
      (\m. sum (1..n) (\d. mangoldt d * (if d divides m then &1 else &0)))
      proof
        now [sufficient9]
          let m be num;
          thus 1 <= m /\ m <= n
          ==> (\m. sum {d | d divides m} (\d. mangoldt d)) m =
              (\m.
                   sum (1..n) (\d. mangoldt d * (if d divides m then &1 else &0)))
              m
          proof
            assume 1 <= m /\ m <= n [hyp];
            forall x. x divides m ==> 1 <= x /\ x <= n [sufficient13]
            proof
              let x be num;
            qed by (DISCH_THEN ((o) MP_TAC (MATCH_MP DIVIDES_LE_STRONG)) THEN ASM_ARITH_TAC), hyp;
            FINITE {d | d divides m} /\
            {d | d divides m} SUBSET 1..n /\
            (forall x.
                 x IN {d | d divides m}
                 ==> (\d. mangoldt d * (if d divides m then &1 else &0)) x =
                     (\d. mangoldt d) x) /\
            (forall x.
                 x IN 1..n /\ ~(x IN {d | d divides m})
                 ==> (\d. mangoldt d * (if d divides m then &1 else &0)) x = &0) [sufficient12] by ASM_SIMP_TAC
              [LE_1;
              FINITE_DIVISORS;
              IN_ELIM_THM;
              REAL_MUL_RZERO;
              REAL_MUL_RID;
              SUBSET;
              IN_NUMSEG], hyp, sufficient13;
            sum (1..n) (\d. mangoldt d * (if d divides m then &1 else &0)) =
            sum {d | d divides m} (\d. mangoldt d) [sufficient11] by MATCH_MP_TAC SUM_EQ_SUPERSET, sufficient12;
            sum {d | d divides m} (\d. mangoldt d) =
            sum (1..n) (\d. mangoldt d * (if d divides m then &1 else &0)) [sufficient10] by CONV_TAC SYM_CONV, hyp, sufficient11;
          qed by REWRITE_TAC [], sufficient10;
        end;
        forall i.
            1 <= i /\ i <= n
            ==> (\m. sum {d | d divides m} (\d. mangoldt d)) i =
                (\m.
                     sum (1..n)
                     (\d. mangoldt d * (if d divides m then &1 else &0)))
                i [sufficient8] by X_GEN_TAC `m:num`, sufficient9;
      qed by MATCH_MP_TAC SUM_EQ_NUMSEG, sufficient8;
      thus sum (1..n)
      (\m. sum (1..n) (\d. mangoldt d * (if d divides m then &1 else &0))) =
      sum (1..n) (\d. mangoldt d * floor (&n / &d))
      proof
        now [sufficient7]
          let d be num;
          thus 1 <= d /\ d <= n
          ==> (\j.
                   sum (1..n)
                   (\m. (\d. mangoldt d * (if d divides m then &1 else &0)) j))
              d =
              (\d. mangoldt d * floor (&n / &d)) d by ASM_SIMP_TAC [SUM_DIVISORS_FLOOR_LEMMA; LE_1; SUM_LMUL];
        end;
        forall i.
            1 <= i /\ i <= n
            ==> (\j.
                     sum (1..n)
                     (\m.
                          (\d. mangoldt d * (if d divides m then &1 else &0)) j))
                i =
                (\d. mangoldt d * floor (&n / &d)) i [sufficient6] by X_GEN_TAC `d:num`, sufficient7;
        sum (1..n)
        (\j.
             sum (1..n)
             (\m. (\d. mangoldt d * (if d divides m then &1 else &0)) j)) =
        sum (1..n) (\d. mangoldt d * floor (&n / &d)) [sufficient5] by MATCH_MP_TAC SUM_EQ_NUMSEG, sufficient6;
      qed by GEN_REWRITE_TAC LAND_CONV [SUM_SWAP_NUMSEG], sufficient5;
    end;
    sum (1..n) (\m. sum {d | d divides m} (\d. mangoldt d)) =
    sum (1..n) (\d. mangoldt d * floor (&n / &d)) [sufficient3] by MATCH_MP_TAC EQ_TRANS, sufficient4;
  qed by SIMP_TAC [LOG_MANGOLDT_SUM; SUM_EQ_NUMSEG; LE_1], sufficient3;
  sum (1..n) (\d. log (&d)) =
  sum (1..n) (\d. mangoldt d * floor (&n / &d)) [sufficient] by MATCH_MP_TAC EQ_TRANS, sufficient2;
qed by REWRITE_TAC [LOG_FACT], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The Chebyshev psi function and the key bounds on it.                      *)
(* ------------------------------------------------------------------------- *)

let PSI_BOUND_INDUCT = Miz3_inline.prove
 (`!n. ~(n = 0)
       ==> sum(1..2*n) (\d. mangoldt(d)) -
           sum(1..n) (\d. mangoldt(d)) <= &9 * &n`,
  ("@binding:Examples/mangoldt.ml:252:4:PSI_BOUND_INDUCT:0", {miz|!n. (~(n = 0)
==> sum (1..2 * n) (\d. mangoldt d) - sum (1..n) (\d. mangoldt d) <=
    &9 * &n)
proof
  let n be num;
  assume ~(n = 0) [hyp];
  exists y.
      sum (1..2 * n) (\d. mangoldt d) - sum (1..n) (\d. mangoldt d) <= y /\
      y <= &9 * &n [sufficient]
  proof
    take sum (n + 1..2 * n) (\d. mangoldt d);
    thus sum (1..2 * n) (\d. mangoldt d) - sum (1..n) (\d. mangoldt d) <=
    sum (n + 1..2 * n) (\d. mangoldt d)
    proof
      (n + 1..2 * n) INTER (1..n) = {} [sufficient45] by (REWRITE_TAC [EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_NUMSEG] THEN ARITH_TAC), hyp;
      (n + 1..2 * n) INTER (1..n) = {} /\
      (1..n) UNION (n + 1..2 * n) = 1..2 * n [sufficient44] by ASM_SIMP_TAC
        [NUMSEG_COMBINE_R;
        ARITH_RULE `~(n = 0) ==> 1 <= n + 1 /\ n <= 2 * n`], hyp, sufficient45;
      FINITE (1..2 * n) /\
      (n + 1..2 * n) INTER (1..n) = {} /\
      (1..n) UNION (n + 1..2 * n) = 1..2 * n [sufficient43] by REWRITE_TAC [FINITE_NUMSEG], sufficient44;
      FINITE (1..2 * n) /\
      (n + 1..2 * n) INTER (1..n) = {} /\
      (n + 1..2 * n) UNION (1..n) = 1..2 * n [sufficient42] by ONCE_REWRITE_TAC [UNION_COMM], sufficient43;
      sum (n + 1..2 * n) (\d. mangoldt d) + sum (1..n) (\d. mangoldt d) =
      sum (1..2 * n) (\d. mangoldt d) [sufficient41] by MATCH_MP_TAC SUM_UNION_EQ, sufficient42;
      sum (1..2 * n) (\d. mangoldt d) =
      sum (n + 1..2 * n) (\d. mangoldt d) + sum (1..n) (\d. mangoldt d) [sufficient40] by CONV_TAC SYM_CONV, hyp, sufficient41;
      sum (1..2 * n) (\d. mangoldt d) - sum (1..n) (\d. mangoldt d) =
      sum (n + 1..2 * n) (\d. mangoldt d) [sufficient39] by REWRITE_TAC [REAL_EQ_SUB_RADD], sufficient40;
    qed by MATCH_MP_TAC REAL_EQ_IMP_LE, sufficient39;
    thus sum (n + 1..2 * n) (\d. mangoldt d) <= &9 * &n
    proof
      exists y. sum (n + 1..2 * n) (\d. mangoldt d) <= y /\ y <= &9 * &n [sufficient2]
      proof
        take sum (n + 1..2 * n)
        (\d. mangoldt d * (floor (&(2 * n) / &d) - &2 * floor (&n / &d)));
        thus sum (n + 1..2 * n) (\d. mangoldt d) <=
        sum (n + 1..2 * n)
        (\d. mangoldt d * (floor (&(2 * n) / &d) - &2 * floor (&n / &d)))
        proof
          now [sufficient32]
            let r be num;
            thus n + 1 <= r /\ r <= 2 * n
            ==> (\d. mangoldt d) r <=
                (\d. mangoldt d * (floor (&(2 * n) / &d) - &2 * floor (&n / &d))) r
            proof
              assume n + 1 <= r /\ r <= 2 * n [hyp3];
              ~(r = 0) [fact2] by ASM_ARITH_TAC, hyp3;
              1 <= (2 * n) DIV r /\ n DIV r = 0 [sufficient38] by (ASM_SIMP_TAC [DIV_EQ_0; LE_RDIV_EQ] THEN ASM_ARITH_TAC), hyp, hyp3, fact2;
              &1 <= floor (&(2 * n) / &r) /\ floor (&n / &r) = &0 [sufficient37] by ASM_SIMP_TAC [FLOOR_DIV_DIV; FLOOR_NUM; REAL_OF_NUM_LE; REAL_OF_NUM_EQ], hyp, hyp3, fact2, sufficient38;
              &1 <= floor (&(2 * n) / &r) - &2 * floor (&n / &r) [sufficient36] by MATCH_MP_TAC
                (REAL_ARITH `&1 <= a /\ b = &0 ==> &1 <= a - &2 * b`), sufficient37;
              &0 <= mangoldt r /\ &1 <= floor (&(2 * n) / &r) - &2 * floor (&n / &r) [sufficient35] by REWRITE_TAC [MANGOLDT_POS_LE], sufficient36;
              mangoldt r * &1 <=
              mangoldt r * (floor (&(2 * n) / &r) - &2 * floor (&n / &r)) [sufficient34] by MATCH_MP_TAC REAL_LE_LMUL, sufficient35;
              mangoldt r <=
              mangoldt r * (floor (&(2 * n) / &r) - &2 * floor (&n / &r)) [sufficient33] by GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID], hyp, hyp3, sufficient34;
            qed by REWRITE_TAC [], sufficient33;
          end;
          forall i.
              n + 1 <= i /\ i <= 2 * n
              ==> (\d. mangoldt d) i <=
                  (\d.
                       mangoldt d *
                       (floor (&(2 * n) / &d) - &2 * floor (&n / &d)))
                  i [sufficient31] by X_GEN_TAC `r:num`, hyp, sufficient32;
        qed by MATCH_MP_TAC SUM_LE_NUMSEG, sufficient31;
        thus sum (n + 1..2 * n)
        (\d. mangoldt d * (floor (&(2 * n) / &d) - &2 * floor (&n / &d))) <=
        &9 * &n
        proof
          exists y.
              sum (n + 1..2 * n)
              (\d. mangoldt d * (floor (&(2 * n) / &d) - &2 * floor (&n / &d))) <=
              y /\
              y <= &9 * &n [sufficient3]
          proof
            take sum (1..2 * n)
            (\d. mangoldt d * (floor (&(2 * n) / &d) - &2 * floor (&n / &d)));
            thus sum (n + 1..2 * n)
            (\d. mangoldt d * (floor (&(2 * n) / &d) - &2 * floor (&n / &d))) <=
            sum (1..2 * n)
            (\d. mangoldt d * (floor (&(2 * n) / &d) - &2 * floor (&n / &d)))
            proof
              (forall x.
                   (n + 1 <= x /\ x <= 2 * n) /\ ~(1 <= x /\ x <= 2 * n)
                   ==> mangoldt x * (floor (&(2 * n) / &x) - &2 * floor (&n / &x)) <=
                       &0) /\
              (forall x.
                   (1 <= x /\ x <= 2 * n) /\ ~(n + 1 <= x /\ x <= 2 * n)
                   ==> &0 <=
                       mangoldt x * (floor (&(2 * n) / &x) - &2 * floor (&n / &x))) [sufficient27]
              proof
                thus forall x.
                    (n + 1 <= x /\ x <= 2 * n) /\ ~(1 <= x /\ x <= 2 * n)
                    ==> mangoldt x * (floor (&(2 * n) / &x) - &2 * floor (&n / &x)) <=
                        &0 by ARITH_TAC, hyp;
                thus forall x.
                    (1 <= x /\ x <= 2 * n) /\ ~(n + 1 <= x /\ x <= 2 * n)
                    ==> &0 <=
                        mangoldt x * (floor (&(2 * n) / &x) - &2 * floor (&n / &x))
                proof
                  now [sufficient28]
                    let r be num;
                    thus (1 <= r /\ r <= 2 * n) /\ ~(n + 1 <= r /\ r <= 2 * n)
                    ==> &0 <= mangoldt r * (floor (&(2 * n) / &r) - &2 * floor (&n / &r))
                    proof
                      assume (1 <= r /\ r <= 2 * n) /\ ~(n + 1 <= r /\ r <= 2 * n) [hyp2];
                      ~(r = 0) [fact] by ASM_ARITH_TAC, hyp2;
                      &0 <= floor (&(2 * n) / &r) - &2 * floor (&n / &r) [sufficient30] by ASM_SIMP_TAC [FLOOR_DIV_DIV; REAL_NEG_SUB; REAL_SUB_LE; REAL_OF_NUM_MUL; REAL_OF_NUM_LE; MULT_DIV_LE], fact;
                      &0 <= mangoldt r /\ &0 <= floor (&(2 * n) / &r) - &2 * floor (&n / &r) [sufficient29] by REWRITE_TAC [MANGOLDT_POS_LE], sufficient30;
                    qed by MATCH_MP_TAC REAL_LE_MUL, sufficient29;
                  end;
                qed by X_GEN_TAC `r:num`, hyp, sufficient28;
              end;
              FINITE (n + 1..2 * n) /\
              FINITE (1..2 * n) /\
              (forall x.
                   x IN (n + 1..2 * n) DIFF (1..2 * n)
                   ==> (\d.
                            mangoldt d *
                            (floor (&(2 * n) / &d) - &2 * floor (&n / &d)))
                       x <=
                       &0) /\
              (forall x.
                   x IN (1..2 * n) DIFF (n + 1..2 * n)
                   ==> &0 <=
                       (\d.
                            mangoldt d *
                            (floor (&(2 * n) / &d) - &2 * floor (&n / &d)))
                       x) [sufficient26] by REWRITE_TAC [FINITE_NUMSEG; IN_DIFF; IN_NUMSEG], sufficient27;
            qed by MATCH_MP_TAC SUM_SUBSET, sufficient26;
            thus sum (1..2 * n)
            (\d. mangoldt d * (floor (&(2 * n) / &d) - &2 * floor (&n / &d))) <=
            &9 * &n
            proof
              exists y.
                  sum (1..2 * n) (\d. mangoldt d * floor (&(2 * n) / &d)) -
                  &2 * sum (1..2 * n) (\d. mangoldt d * floor (&n / &d)) <=
                  y /\
                  y <= &9 * &n [sufficient6]
              proof
                take sum (1..2 * n) (\d. mangoldt d * floor (&(2 * n) / &d)) -
                &2 * sum (1..n) (\d. mangoldt d * floor (&n / &d));
                thus sum (1..2 * n) (\d. mangoldt d * floor (&(2 * n) / &d)) -
                &2 * sum (1..2 * n) (\d. mangoldt d * floor (&n / &d)) <=
                sum (1..2 * n) (\d. mangoldt d * floor (&(2 * n) / &d)) -
                &2 * sum (1..n) (\d. mangoldt d * floor (&n / &d))
                proof
                  (forall x.
                       (1 <= x /\ x <= n) /\ ~(1 <= x /\ x <= 2 * n)
                       ==> mangoldt x * floor (&n / &x) <= &0) /\
                  (forall x.
                       (1 <= x /\ x <= 2 * n) /\ ~(1 <= x /\ x <= n)
                       ==> &0 <= mangoldt x * floor (&n / &x)) [sufficient25] by (SIMP_TAC
                    [FLOOR_DIV_DIV; LE_1; FLOOR_NUM; REAL_LE_MUL; REAL_POS; MANGOLDT_POS_LE] THEN ARITH_TAC), hyp;
                  FINITE (1..n) /\
                  FINITE (1..2 * n) /\
                  (forall x.
                       x IN (1..n) DIFF (1..2 * n)
                       ==> (\d. mangoldt d * floor (&n / &d)) x <= &0) /\
                  (forall x.
                       x IN (1..2 * n) DIFF (1..n)
                       ==> &0 <= (\d. mangoldt d * floor (&n / &d)) x) [sufficient24] by REWRITE_TAC [FINITE_NUMSEG; IN_DIFF; IN_NUMSEG], sufficient25;
                  sum (1..n) (\d. mangoldt d * floor (&n / &d)) <=
                  sum (1..2 * n) (\d. mangoldt d * floor (&n / &d)) [sufficient23] by MATCH_MP_TAC SUM_SUBSET, sufficient24;
                  &0 <= &2 /\
                  sum (1..n) (\d. mangoldt d * floor (&n / &d)) <=
                  sum (1..2 * n) (\d. mangoldt d * floor (&n / &d)) [sufficient22] by REWRITE_TAC [REAL_POS], sufficient23;
                  &2 * sum (1..n) (\d. mangoldt d * floor (&n / &d)) <=
                  &2 * sum (1..2 * n) (\d. mangoldt d * floor (&n / &d)) [sufficient21] by MATCH_MP_TAC REAL_LE_LMUL, sufficient22;
                qed by MATCH_MP_TAC (REAL_ARITH `y' <= y ==> x - y <= x - y'`), sufficient21;
                thus sum (1..2 * n) (\d. mangoldt d * floor (&(2 * n) / &d)) -
                &2 * sum (1..n) (\d. mangoldt d * floor (&n / &d)) <=
                &9 * &n
                proof
                  exists y.
                      ((&2 * &n) * (log (&2) + log (&n)) - &2 * &n + &1) +
                      &2 * (log (&2) + log (&n)) +
                      &2 * (&2 * log (&n) - (&n * log (&n) - &n + &1)) <=
                      y /\
                      y <= &9 * &n [sufficient12]
                  proof
                    take &6 * log (&n) + (&2 * log (&2) - &1) * &1 + (&2 * log (&2)) * &n;
                    thus ((&2 * &n) * (log (&2) + log (&n)) - &2 * &n + &1) +
                    &2 * (log (&2) + log (&n)) +
                    &2 * (&2 * log (&n) - (&n * log (&n) - &n + &1)) <=
                    &6 * log (&n) + (&2 * log (&2) - &1) * &1 + (&2 * log (&2)) * &n by REAL_ARITH_TAC, hyp;
                    thus &6 * log (&n) + (&2 * log (&2) - &1) * &1 + (&2 * log (&2)) * &n <=
                    &9 * &n
                    proof
                      exists y.
                          &6 * log (&n) + (&2 * log (&2) - &1) * &1 + (&2 * log (&2)) * &n <=
                          y /\
                          y <= &9 * &n [sufficient13]
                      proof
                        take &6 * &n + (&2 * log (&2) - &1) * &n + (&2 * log (&2)) * &n;
                        thus &6 * log (&n) + (&2 * log (&2) - &1) * &1 + (&2 * log (&2)) * &n <=
                        &6 * &n + (&2 * log (&2) - &1) * &n + (&2 * log (&2)) * &n
                        proof
                          &0 <= &2 * log (&2) - &1 [sufficient20] by (MP_TAC LOG_2_BOUNDS THEN REAL_ARITH_TAC), hyp;
                          &0 <= &2 * log (&2) - &1 /\ &1 <= &n [sufficient19] by ASM_REWRITE_TAC
                            [REAL_OF_NUM_LE; ARITH_RULE `1 <= n <=> ~(n = 0)`], hyp, sufficient20;
                          (&2 * log (&2) - &1) * &1 <= (&2 * log (&2) - &1) * &n [sufficient18] by MATCH_MP_TAC REAL_LE_LMUL, sufficient19;
                          &6 * log (&n) <= &6 * &n /\
                          (&2 * log (&2) - &1) * &1 + (&2 * log (&2)) * &n <=
                          (&2 * log (&2) - &1) * &n + (&2 * log (&2)) * &n [sufficient17] by ASM_SIMP_TAC [LOG_LE_REFL; REAL_LE_LMUL; REAL_POS; REAL_LE_RADD], hyp, sufficient18;
                        qed by MATCH_MP_TAC REAL_LE_ADD2, sufficient17;
                        thus &6 * &n + (&2 * log (&2) - &1) * &n + (&2 * log (&2)) * &n <= &9 * &n
                        proof
                          &6 + &2 * log (&2) - &1 + &2 * log (&2) <= &9 [sufficient16] by (MP_TAC LOG_2_BOUNDS THEN REAL_ARITH_TAC), hyp;
                          &6 + &2 * log (&2) - &1 + &2 * log (&2) <= &9 /\ &0 <= &n [sufficient15] by REWRITE_TAC [REAL_POS], sufficient16;
                          (&6 + &2 * log (&2) - &1 + &2 * log (&2)) * &n <= &9 * &n [sufficient14] by MATCH_MP_TAC REAL_LE_RMUL, sufficient15;
                        qed by REWRITE_TAC [GSYM REAL_ADD_RDISTRIB], sufficient14;
                      end;
                    qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient13;
                  end;
                  ((&2 * &n) * (log (&2) + log (&n)) - &2 * &n + &1) +
                  &2 * (log (&2) + log (&n)) +
                  &2 * (&2 * log (&n) - (&n * log (&n) - &n + &1)) <=
                  &9 * &n [sufficient11] by MATCH_MP_TAC REAL_LE_TRANS, sufficient12;
                  (&(2 * n) * log (&(2 * n)) - &(2 * n) + &1) +
                  &2 * log (&(2 * n)) +
                  &2 * (&2 * log (&n) - (&n * log (&n) - &n + &1)) <=
                  &9 * &n [sufficient10] by ASM_SIMP_TAC [GSYM REAL_OF_NUM_MUL; LOG_MUL; REAL_OF_NUM_LT; LT_NZ; ARITH], hyp, sufficient11;
                  abs
                  (log (&(FACT (2 * n))) - (&(2 * n) * log (&(2 * n)) - &(2 * n) + &1)) <=
                  &2 * log (&(2 * n))
                  ==> abs (log (&(FACT n)) - (&n * log (&n) - &n + &1)) <= &2 * log (&n)
                  ==> log (&(FACT (2 * n))) - &2 * log (&(FACT n)) <= &9 * &n [sufficient9] by MATCH_MP_TAC
                    (REAL_ARITH
                       `a2 + e2 + &2 * (e1 - a1) <= m
                       ==> abs(f2 - a2) <= e2 ==> abs(f1 - a1) <= e1 ==> f2 - &2 * f1 <= m`), sufficient10;
                  (~(2 * n = 0)
                   ==> abs
                       (log (&(FACT (2 * n))) -
                        (&(2 * n) * log (&(2 * n)) - &(2 * n) + &1)) <=
                       &2 * log (&(2 * n)))
                  ==> (~(n = 0)
                       ==> abs (log (&(FACT n)) - (&n * log (&n) - &n + &1)) <=
                           &2 * log (&n))
                  ==> log (&(FACT (2 * n))) - &2 * log (&(FACT n)) <= &9 * &n [sufficient8] by ASM_REWRITE_TAC [MULT_EQ_0; ARITH_EQ], hyp, sufficient9;
                  log (&(FACT (2 * n))) - &2 * log (&(FACT n)) <= &9 * &n [sufficient7] by MAP_EVERY ((o) MP_TAC (C SPEC LOG_FACT_BOUNDS))
                    [`n:num`; `2 * n`], hyp, sufficient8;
                qed by REWRITE_TAC [GSYM MANGOLDT], sufficient7;
              end;
              sum (1..2 * n) (\d. mangoldt d * floor (&(2 * n) / &d)) -
              &2 * sum (1..2 * n) (\d. mangoldt d * floor (&n / &d)) <=
              &9 * &n [sufficient5] by MATCH_MP_TAC REAL_LE_TRANS, sufficient6;
              sum (1..2 * n)
              (\d.
                   mangoldt d * floor (&(2 * n) / &d) -
                   &2 * mangoldt d * floor (&n / &d)) <=
              &9 * &n [sufficient4] by REWRITE_TAC [SUM_SUB_NUMSEG; SUM_LMUL], sufficient5;
            qed by REWRITE_TAC
              [REAL_ARITH `m * (f1 - &2 * f2) = m * f1 - &2 * m * f2`], sufficient4;
          end;
        qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient3;
      end;
    qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient2;
  end;
qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient;
|miz}));;

let PSI_BOUND_EXP = Miz3_inline.prove
 (`!n. sum(1..2 EXP n) (\d. mangoldt(d)) <= &9 * &(2 EXP n)`,
  ("@binding:Examples/mangoldt.ml:325:4:PSI_BOUND_EXP:0", {miz|!n.
    real_le (sum (1..2 EXP n) (\d. mangoldt d))
    (real_mul (real_of_num 9) (real_of_num (2 EXP n))) [1]
proof
  real_le (sum (1..2 EXP 0) (\d. mangoldt d))
  (real_mul (real_of_num 9) (real_of_num (2 EXP 0))) [2]
    by SIMP_TAC [EXP; SUM_SING_NUMSEG; MANGOLDT_1; REAL_LE_MUL; REAL_POS];
  !n.
      real_le (sum (1..2 EXP n) (\d. mangoldt d))
      (real_mul (real_of_num 9) (real_of_num (2 EXP n)))
      ==> real_le (sum (1..2 EXP SUC n) (\d. mangoldt d))
          (real_mul (real_of_num 9) (real_of_num (2 EXP SUC n))) [3]
  proof
    let n be num;
    assume real_le (sum (1..2 EXP n) (\d. mangoldt d))
           (real_mul (real_of_num 9) (real_of_num (2 EXP n))) [4];
    ~(2 EXP n = 0) [5] from REWRITE_TAC [EXP_EQ_0; ARITH];
    real_le
    (real_sub (sum (1..2 * 2 EXP n) (\d. mangoldt d))
    (sum (1..2 EXP n) (\d. mangoldt d)))
    (real_mul (real_of_num 9) (real_of_num (2 EXP n))) [6]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC PSI_BOUND_INDUCT),5;
    real_le (sum (1..2 * 2 EXP n) (\d. mangoldt d))
    (real_mul (real_of_num 9) (real_mul (real_of_num 2) (real_of_num (2 EXP n)))) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP
        (REAL_ARITH
           (parse_term
              "s1 <= &9 * e ==> s2 - s1 <= &9 * e ==> s2 <= &9 * &2 * e"))))),4,6;
    real_le (sum (1..2 * 2 EXP n) (\d. mangoldt d))
    (real_mul (real_of_num 9) (real_of_num (2 * 2 EXP n))) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_MUL]),4,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [EXP; SUM_SING_NUMSEG; MANGOLDT_1; REAL_LE_MUL; REAL_POS]),4,8;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let PSI_BOUND = Miz3_inline.prove
 (`!n. sum(1..n) (\d. mangoldt(d)) <= &18 * &n`,
  ("@binding:Examples/mangoldt.ml:335:4:PSI_BOUND:0", {miz|!n.
    real_le (sum (1..n) (\d. mangoldt d))
    (real_mul (real_of_num 18) (real_of_num n)) [1]
proof
  let n be num;
  n <= 1
  ==> real_le (sum (1..n) (\d. mangoldt d))
      (real_mul (real_of_num 18) (real_of_num n)) [2]
  proof
    assume n <= 1 [3];
    !x.
    (1 <= x /\ x <= n) /\ ~(1 <= x /\ x <= 1)
    ==> real_le (mangoldt x) (real_of_num 0) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_ARITH_TAC),3;
    (!x.
    (1 <= x /\ x <= n) /\ ~(1 <= x /\ x <= 1)
    ==> real_le (mangoldt x) (real_of_num 0)) /\
    (!x.
    (1 <= x /\ x <= 1) /\ ~(1 <= x /\ x <= n)
    ==> real_le (real_of_num 0) (mangoldt x)) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [MANGOLDT_POS_LE; MANGOLDT_1; REAL_LE_MUL; REAL_POS]),3,4;
    FINITE (1..n) /\
    FINITE (1..1) /\
    (!x.
    x IN (1..n) DIFF (1..1) ==> real_le ((\d. mangoldt d) x) (real_of_num 0)) /\
    (!x.
    x IN (1..1) DIFF (1..n) ==> real_le (real_of_num 0) ((\d. mangoldt d) x)) [6]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SUM_SING_NUMSEG; FINITE_NUMSEG; IN_DIFF; IN_NUMSEG])),3,5;
    real_le (sum (1..n) (\d. mangoldt d)) (sum (1..1) (\d. mangoldt d)) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SUM_SUBSET),3,6;
    real_le (mangoldt 1) (real_mul (real_of_num 18) (real_of_num n)) [8]
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [MANGOLDT_POS_LE; MANGOLDT_1; REAL_LE_MUL; REAL_POS]),3;
    real_le (sum (1..1) (\d. mangoldt d))
    (real_mul (real_of_num 18) (real_of_num n)) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SUM_SING_NUMSEG; FINITE_NUMSEG; IN_DIFF; IN_NUMSEG]),3,8;
    real_le (sum (1..n) (\d. mangoldt d)) (sum (1..1) (\d. mangoldt d)) /\
    real_le (sum (1..1) (\d. mangoldt d))
    (real_mul (real_of_num 18) (real_of_num n)) [10]
      by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),3,7,9;
    ?y.
    real_le (sum (1..n) (\d. mangoldt d)) y /\
    real_le y (real_mul (real_of_num 18) (real_of_num n)) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "sum(1..1) (\\d. mangoldt d)")),3,10;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_LE_TRANS),3,11;
  ~(n <= 1)
  ==> real_le (sum (1..n) (\d. mangoldt d))
      (real_mul (real_of_num 18) (real_of_num n)) [12]
  proof
    assume ~(n <= 1) [13];
    n < 2 EXP n ==> n <= 2 EXP n [14]
      by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),13;
    n <= 2 EXP n [15]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "n:num") LT_POW2_REFL)),13,14;
    ?k. n <= 2 EXP k [16]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "n:num")),13,15;
    ?k. n <= 2 EXP k /\ (!l. l < k ==> ~(n <= 2 EXP l)) [17]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM num_WOP]),13,16;
    !k.
    (!l. l < k ==> ~(n <= 2 EXP l))
    ==> n <= 2 EXP k
    ==> real_le (sum (1..n) (\d. mangoldt d))
    (real_mul (real_of_num 18) (real_of_num n)) [18]
    proof
      let k be num;
      assume !l. l < k ==> ~(n <= 2 EXP l) [19];
      assume n <= 2 EXP k [20];
      !x.
          (1 <= x /\ x <= n) /\ ~(1 <= x /\ x <= 2 EXP k)
          ==> real_le (mangoldt x) (real_of_num 0) [21]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_ARITH_TAC),13,20,19;
      FINITE (1..n) /\
      FINITE (1..2 EXP k) /\
      (!x.
           x IN (1..n) DIFF (1..2 EXP k)
           ==> real_le ((\d. mangoldt d) x) (real_of_num 0)) /\
      (!x.
           x IN (1..2 EXP k) DIFF (1..n)
           ==> real_le (real_of_num 0) ((\d. mangoldt d) x)) [22]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FINITE_NUMSEG; IN_DIFF; IN_NUMSEG; MANGOLDT_POS_LE])),13,20,19,21;
      real_le (sum (1..n) (\d. mangoldt d))
      (sum (1..2 EXP k) (\d. mangoldt d)) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SUM_SUBSET),13,20,19,22;
      k = 0
      ==> real_le (real_mul (real_of_num 9) (real_of_num (2 EXP k)))
          (real_mul (real_of_num 18) (real_of_num n)) [24]
      proof
        assume k = 0 [25];
        (!l. l < 0 ==> ~(n <= 2 EXP l))
        ==> n <= 2 EXP 0
        ==> real_le (real_mul (real_of_num 9) (real_of_num (2 EXP 0)))
            (real_mul (real_of_num 18) (real_of_num n)) [26]
        proof
          assume !l. l < 0 ==> ~(n <= 2 EXP l) [27];
          assume n <= 2 EXP 0 [28];
        qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_ARITH_TAC),13,28,27;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),13,20,19,25,26;
      ~(k = 0)
      ==> real_le (real_mul (real_of_num 9) (real_of_num (2 EXP k)))
          (real_mul (real_of_num 18) (real_of_num n)) [29]
      proof
        assume ~(k = 0) [30];
        k - 1 < k [31]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_ARITH_TAC),13,20,30;
        ~(n <= 2 EXP (k - 1)) ==> 9 * 2 * 2 EXP (k - 1) <= 18 * n [32]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),13,20,30;
        ~(n <= 2 EXP (k - 1))
        ==> real_le
            (real_mul (real_of_num 9)
            (real_of_num (2 EXP SUC (k - 1))))
            (real_mul (real_of_num 18) (real_of_num n)) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_MUL; EXP; REAL_OF_NUM_LE]),13,20,30,32;
        (k - 1 < k ==> ~(n <= 2 EXP (k - 1)))
        ==> real_le
            (real_mul (real_of_num 9)
            (real_of_num (2 EXP SUC (k - 1))))
            (real_mul (real_of_num 18) (real_of_num n)) [34]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),13,20,30,31,33;
        real_le
        (real_mul (real_of_num 9) (real_of_num (2 EXP SUC (k - 1))))
        (real_mul (real_of_num 18) (real_of_num n)) [35]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "k - 1")))),13,20,19,30,34;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) SUBST1_TAC
     (MATCH_MP (ARITH_RULE (parse_term "~(k = 0) ==> k = SUC(k - 1)"))))),13,20,19,30,35;
      real_le (real_mul (real_of_num 9) (real_of_num (2 EXP k)))
      (real_mul (real_of_num 18) (real_of_num n)) [36]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "k = 0")),13,20,19,24,29;
      real_le (sum (1..2 EXP k) (\d. mangoldt d))
      (real_mul (real_of_num 9) (real_of_num (2 EXP k))) /\
      real_le (real_mul (real_of_num 9) (real_of_num (2 EXP k)))
      (real_mul (real_of_num 18) (real_of_num n)) [37]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [PSI_BOUND_EXP]),13,20,19,36;
      ?y.
          real_le (sum (1..2 EXP k) (\d. mangoldt d)) y /\
          real_le y (real_mul (real_of_num 18) (real_of_num n)) [38]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "&9 * &(2 EXP k)")),13,20,19,37;
      real_le (sum (1..2 EXP k) (\d. mangoldt d))
      (real_mul (real_of_num 18) (real_of_num n)) [39]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),13,20,19,38;
      real_le (sum (1..n) (\d. mangoldt d))
      (sum (1..2 EXP k) (\d. mangoldt d)) /\
      real_le (sum (1..2 EXP k) (\d. mangoldt d))
      (real_mul (real_of_num 18) (real_of_num n)) [40]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),13,20,19,23,39;
      ?y.
          real_le (sum (1..n) (\d. mangoldt d)) y /\
          real_le y (real_mul (real_of_num 18) (real_of_num n)) [41]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "sum(1..2 EXP k) (\\d. mangoldt d)")),13,20,19,40;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),13,20,19,41;
  qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term "?k. n <= 2 EXP k /\\ !l. l < k ==> ~(n <= 2 EXP l)")
  STRIP_ASSUME_TAC),13,17,18;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n <= 1")),2,12;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now Mertens's first theorem.                                              *)
(* ------------------------------------------------------------------------- *)

let MERTENS_LEMMA = Miz3_inline.prove
 (`!n. ~(n = 0) ==> abs(sum(1..n) (\d. mangoldt(d) / &d) - log(&n)) <= &21`,
  ("@binding:Examples/mangoldt.ml:369:4:MERTENS_LEMMA:0", {miz|!n. (~(n = 0) ==> abs (sum (1..n) (\d. mangoldt d / &d) - log (&n)) <= &21)
proof
  let n be num;
  assume ~(n = 0) [hyp];
  exists x.
      &0 < x /\
      x * abs (sum (1..n) (\d. mangoldt d / &d) - log (&n)) <= x * &21 [sufficient]
  proof
    take &n;
    abs (log (&(FACT n)) - (&n * log (&n) - &n + &1)) <= &2 * log (&n) [fact] by MATCH_MP LOG_FACT_BOUNDS, hyp;
    abs (&n - &1) <= &n /\
    abs
    (sum (1..n) (\d. mangoldt d * floor (&n / &d)) -
     sum (1..n) (\x. &n * mangoldt x / &x)) <=
    (&21 - &1) * &n - &2 * log (&n) [sufficient7]
    proof
      thus abs (&n - &1) <= &n
      proof
        &1 <= &n [sufficient27] by (REWRITE_TAC [REAL_OF_NUM_LE] THEN ASM_ARITH_TAC), hyp;
      qed by MATCH_MP_TAC (REAL_ARITH `&1 <= x ==> abs(x - &1) <= x`), sufficient27;
      thus abs
      (sum (1..n) (\d. mangoldt d * floor (&n / &d)) -
       sum (1..n) (\x. &n * mangoldt x / &x)) <=
      (&21 - &1) * &n - &2 * log (&n)
      proof
        exists y.
            abs (sum (1..n) (\i. mangoldt i * (floor (&n / &i) - &n / &i))) <=
            y /\
            y <= &20 * &n - &2 * log (&n) [sufficient12]
        proof
          take sum (1..n) (\i. mangoldt i);
          thus abs (sum (1..n) (\i. mangoldt i * (floor (&n / &i) - &n / &i))) <=
          sum (1..n) (\i. mangoldt i)
          proof
            &0 <= sum (1..n) (\x. mangoldt x * (&n / &x - floor (&n / &x))) /\
            sum (1..n) (\x. mangoldt x * (&n / &x - floor (&n / &x))) <=
            sum (1..n) (\i. mangoldt i) [sufficient16]
            proof
              thus &0 <= sum (1..n) (\x. mangoldt x * (&n / &x - floor (&n / &x)))
              proof
                now [sufficient24]
                  let i be num;
                  thus 1 <= i /\ i <= n ==> &0 <= mangoldt i * (&n / &i - floor (&n / &i))
                  proof
                    assume 1 <= i /\ i <= n [hyp3];
                    floor (&n / &i) <= &n / &i [sufficient26] by (MP_TAC (SPEC `&n / &i` FLOOR) THEN REAL_ARITH_TAC), hyp, hyp3;
                    &0 <= mangoldt i /\ &0 <= &n / &i - floor (&n / &i) [sufficient25] by ASM_REWRITE_TAC [MANGOLDT_POS_LE; REAL_SUB_LE; REAL_LE_SUB_RADD], hyp, hyp3, sufficient26;
                  qed by MATCH_MP_TAC REAL_LE_MUL, sufficient25;
                end;
                forall p.
                    1 <= p /\ p <= n ==> &0 <= mangoldt p * (&n / &p - floor (&n / &p)) [sufficient23] by X_GEN_TAC `i:num`, hyp, sufficient24;
                forall p.
                    1 <= p /\ p <= n
                    ==> &0 <= (\x. mangoldt x * (&n / &x - floor (&n / &x))) p [sufficient22] by SIMP_TAC [], hyp, sufficient23;
              qed by MATCH_MP_TAC SUM_POS_LE_NUMSEG, sufficient22;
              thus sum (1..n) (\x. mangoldt x * (&n / &x - floor (&n / &x))) <=
              sum (1..n) (\i. mangoldt i)
              proof
                forall i.
                    1 <= i /\ i <= n
                    ==> mangoldt i * (&n / &i - floor (&n / &i)) <= mangoldt i [sufficient18]
                proof
                  let i be num;
                  assume 1 <= i /\ i <= n [hyp2];
                  &n / &i <= &1 + floor (&n / &i) [sufficient21] by (MP_TAC (SPEC `&n / &i` FLOOR) THEN REAL_ARITH_TAC), hyp, hyp2;
                  &0 <= mangoldt i /\ &n / &i - floor (&n / &i) <= &1 [sufficient20] by ASM_REWRITE_TAC [MANGOLDT_POS_LE; REAL_SUB_LE; REAL_LE_SUB_RADD], hyp, hyp2, sufficient21;
                  mangoldt i * (&n / &i - floor (&n / &i)) <= mangoldt i * &1 [sufficient19] by MATCH_MP_TAC REAL_LE_LMUL, sufficient20;
                qed by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID], hyp, hyp2, sufficient19;
                forall i.
                    1 <= i /\ i <= n
                    ==> (\x. mangoldt x * (&n / &x - floor (&n / &x))) i <=
                        (\i. mangoldt i) i [sufficient17] by SIMP_TAC [], hyp, sufficient18;
              qed by MATCH_MP_TAC SUM_LE_NUMSEG, sufficient17;
            end;
            &0 <= --sum (1..n) (\i. mangoldt i * (floor (&n / &i) - &n / &i)) /\
            --sum (1..n) (\i. mangoldt i * (floor (&n / &i) - &n / &i)) <=
            sum (1..n) (\i. mangoldt i) [sufficient15] by REWRITE_TAC
              [GSYM SUM_NEG;
              REAL_ARITH `--(a * (x - y)):real = a * (y - x)`], sufficient16;
          qed by MATCH_MP_TAC
            (REAL_ARITH `&0 <= --x /\ --x <= y ==> abs(x) <= y`), sufficient15;
          thus sum (1..n) (\i. mangoldt i) <= &20 * &n - &2 * log (&n)
          proof
            sum (1..n) (\i. mangoldt i) <= (&20 - &2) * &n [sufficient14] by (CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REWRITE_TAC [PSI_BOUND]), hyp;
            sum (1..n) (\i. mangoldt i) <= (&20 - &2) * &n /\ log (&n) <= &n [sufficient13] by ASM_SIMP_TAC [LOG_LE_REFL], hyp, sufficient14;
          qed by MATCH_MP_TAC
            (REAL_ARITH
               `x <= (k - &2) * n /\ l <= n ==> x <= k * n - &2 * l`), sufficient13;
        end;
        abs (sum (1..n) (\i. mangoldt i * (floor (&n / &i) - &n / &i))) <=
        &20 * &n - &2 * log (&n) [sufficient11] by MATCH_MP_TAC REAL_LE_TRANS, sufficient12;
        abs
        (sum (1..n) (\i. mangoldt i * floor (&n / &i) - mangoldt i * &n / &i)) <=
        &20 * &n - &2 * log (&n) [sufficient10] by REWRITE_TAC [GSYM REAL_SUB_LDISTRIB], sufficient11;
        abs
        (sum (1..n) (\i. mangoldt i * floor (&n / &i) - &n * mangoldt i / &i)) <=
        &20 * &n - &2 * log (&n) [sufficient9] by ONCE_REWRITE_TAC [REAL_ARITH `n * i / x:real = i * n / x`], sufficient10;
        abs
        (sum (1..n) (\i. mangoldt i * floor (&n / &i) - &n * mangoldt i / &i)) <=
        (&21 - &1) * &n - &2 * log (&n) [sufficient8] by CONV_TAC REAL_RAT_REDUCE_CONV, hyp, sufficient9;
      qed by REWRITE_TAC [GSYM SUM_SUB_NUMSEG], sufficient8;
    end;
    abs
    (sum (1..n) (\d. mangoldt d * floor (&n / &d)) -
     (&n * log (&n) - &n + &1)) <=
    &2 * log (&n)
    ==> abs (sum (1..n) (\x. &n * mangoldt x / &x) - &n * log (&n)) <=
        &n * &21 [sufficient6] by MATCH_MP_TAC
      (REAL_ARITH
         `abs(n - &1) <= n /\ abs(s' - s) <= (k - &1) * n - a
        ==> abs(s' - (nl - n + &1)) <= a
            ==> abs(s - nl) <= n * k`), sufficient7;
    abs (log (&(FACT n)) - (&n * log (&n) - &n + &1)) <= &2 * log (&n)
    ==> abs (sum (1..n) (\x. &n * mangoldt x / &x) - &n * log (&n)) <=
        &n * &21 [sufficient5] by REWRITE_TAC [MANGOLDT], sufficient6;
    abs (sum (1..n) (\x. &n * mangoldt x / &x) - &n * log (&n)) <= &n * &21 [sufficient4] by MATCH_MP_TAC, sufficient5, fact;
    abs (&n) * abs (sum (1..n) (\d. mangoldt d / &d) - log (&n)) <=
    &n * &21 [sufficient3] by REWRITE_TAC [GSYM REAL_ABS_MUL; REAL_SUB_LDISTRIB; GSYM SUM_LMUL], sufficient4;
    &n * abs (sum (1..n) (\d. mangoldt d / &d) - log (&n)) <= &n * &21 [sufficient2] by GEN_REWRITE_TAC ((o) LAND_CONV LAND_CONV) [GSYM REAL_ABS_NUM], hyp, sufficient3;
  qed by ASM_SIMP_TAC [REAL_OF_NUM_LT; LT_NZ], hyp, sufficient2;
qed by MATCH_MP_TAC REAL_LE_LCANCEL_IMP, sufficient;
|miz}));;

let MERTENS_MANGOLDT_VERSUS_LOG = Miz3_inline.prove
 (`!n s. s SUBSET (1..n)
         ==> abs (sum s (\d. mangoldt d / &d) -
                  sum {p | prime p /\ p IN s} (\p. log (&p) / &p)) <= &3`,
  ("@binding:Examples/mangoldt.ml:406:4:MERTENS_MANGOLDT_VERSUS_LOG:0", {miz|!n s.
    s SUBSET 1..n
    ==> real_le
        (real_abs
        (real_sub (sum s (\d. real_div (mangoldt d) (real_of_num d)))
        (sum {p | prime p /\ p IN s}
        (\p. real_div (log (real_of_num p)) (real_of_num p)))))
        (real_of_num 3) [1]
proof
  let n be num;
  let s be num->bool;
  n = 0
  ==> s SUBSET 1..n
  ==> real_le
      (real_abs
      (real_sub (sum s (\d. real_div (mangoldt d) (real_of_num d)))
      (sum {p | prime p /\ p IN s}
      (\p. real_div (log (real_of_num p)) (real_of_num p)))))
      (real_of_num 3) [2]
  proof
    assume n = 0 [3];
    real_le (real_abs (real_sub (real_of_num 0) (real_of_num 0))) (real_of_num 3) [4]
      by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),3;
    real_le
    (real_abs
    (real_sub (sum {} (\d. real_div (mangoldt d) (real_of_num d)))
    (sum {p | prime p /\ p IN {}}
    (\p. real_div (log (real_of_num p)) (real_of_num p)))))
    (real_of_num 3) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_IN_EMPTY; EMPTY_GSPEC; SUM_CLAUSES]),3,4;
    s = {}
    ==> real_le
    (real_abs
    (real_sub (sum s (\d. real_div (mangoldt d) (real_of_num d)))
    (sum {p | prime p /\ p IN s}
    (\p. real_div (log (real_of_num p)) (real_of_num p)))))
    (real_of_num 3) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN SUBST_ALL_TAC),3,5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [NUMSEG_CLAUSES; ARITH; SUBSET_EMPTY]),3,6;
  ~(n = 0)
  ==> s SUBSET 1..n
  ==> real_le
      (real_abs
      (real_sub (sum s (\d. real_div (mangoldt d) (real_of_num d)))
      (sum {p | prime p /\ p IN s}
      (\p. real_div (log (real_of_num p)) (real_of_num p)))))
      (real_of_num 3) [7]
  proof
    assume ~(n = 0) [8];
    s SUBSET 1..n
    ==> real_le
    (real_abs
    (real_sub (sum s (\d. real_div (mangoldt d) (real_of_num d)))
    (sum {p | prime p /\ p IN s}
    (\p. real_div (log (real_of_num p)) (real_of_num p)))))
    (real_of_num 3) [9]
    proof
      assume s SUBSET 1..n [10];
      FINITE s [11]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [FINITE_SUBSET; FINITE_NUMSEG]),8,10;
      FINITE s
      ==> real_le
          (real_abs
          (real_sub (sum s (\d. real_div (mangoldt d) (real_of_num d)))
          (sum {p | prime p /\ p IN s}
          (\p. real_div (log (real_of_num p)) (real_of_num p)))))
          (real_abs
          (real_sub
           (sum (1..n) (\d. real_div (mangoldt d) (real_of_num d)))
          (sum {p | prime p /\ p IN 1..n}
          (\p. real_div (log (real_of_num p)) (real_of_num p))))) [12]
      proof
        assume FINITE s [13];
        !x.
            x IN s
            ==> real_le
                (if prime x
                 then real_div (log (real_of_num x)) (real_of_num x)
                 else (real_of_num 0))
                (real_div (mangoldt x) (real_of_num x)) [14]
        proof
          let x be num;
          x IN s
          ==> real_le
              (if prime x
               then real_div (log (real_of_num x)) (real_of_num x)
               else (real_of_num 0))
              (real_div (mangoldt x) (real_of_num x)) [15]
          proof
            assume x IN s [16];
            prime x
            ==> real_le
                (real_div (log (real_of_num x)) (real_of_num x))
                (real_div (mangoldt x) (real_of_num x)) [17]
            proof
              assume prime x [18];
              real_le (real_div (log (real_of_num x)) (real_of_num x))
              (real_div (mangoldt (x EXP 1)) (real_of_num x)) [19]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [MANGOLDT_PRIMEPOW; LE_REFL; REAL_LE_REFL]),8,10,13,16,18;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) ((o) RAND_CONV LAND_CONV) RAND_CONV) [GSYM EXP_1]),8,10,13,16,18,19;
            ~prime x
            ==> real_le (real_of_num 0)
                (real_div (mangoldt x) (real_of_num x)) [20]
            proof
              assume ~prime x [21];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [REAL_LE_DIV; MANGOLDT_POS_LE; REAL_POS]),8,10,13,16,21;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),8,10,13,16,17,20;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),8,10,13,15;
        !x.
            x IN s
            ==> real_le (real_of_num 0)
                ((\x.
                      real_sub (real_div (mangoldt x) (real_of_num x))
                      (if prime x
                       then real_div (log (real_of_num x))
                            (real_of_num x)
                       else (real_of_num 0)))
                x) [22]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [IN_DIFF; FINITE_NUMSEG; REAL_SUB_LE])),8,10,13,14;
        real_le (real_of_num 0)
        (sum s
        (\x.
             real_sub (real_div (mangoldt x) (real_of_num x))
             (if prime x
              then real_div (log (real_of_num x)) (real_of_num x)
              else (real_of_num 0)))) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SUM_POS_LE),8,10,13,22;
        !x.
            x IN 1..n /\ ~(x IN s)
            ==> real_le
                (if prime x
                 then real_div (log (real_of_num x)) (real_of_num x)
                 else (real_of_num 0))
                (real_div (mangoldt x) (real_of_num x)) [24]
        proof
          let x be num;
          ~(x IN s)
          ==> x IN 1..n
          ==> real_le
              (if prime x
               then real_div (log (real_of_num x)) (real_of_num x)
               else (real_of_num 0))
              (real_div (mangoldt x) (real_of_num x)) [25]
          proof
            assume ~(x IN s) [26];
            assume x IN 1..n [27];
            prime x
            ==> real_le
                (real_div (log (real_of_num x)) (real_of_num x))
                (real_div (mangoldt x) (real_of_num x)) [28]
            proof
              assume prime x [29];
              real_le (real_div (log (real_of_num x)) (real_of_num x))
              (real_div (mangoldt (x EXP 1)) (real_of_num x)) [30]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [MANGOLDT_PRIMEPOW; LE_REFL; REAL_LE_REFL]),8,10,13,27,26,29;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) ((o) RAND_CONV LAND_CONV) RAND_CONV) [GSYM EXP_1]),8,10,13,27,26,29,30;
            ~prime x
            ==> real_le (real_of_num 0)
                (real_div (mangoldt x) (real_of_num x)) [31]
            proof
              assume ~prime x [32];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [REAL_LE_DIV; MANGOLDT_POS_LE; REAL_POS]),8,10,13,27,26,32;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),8,10,13,27,26,28,31;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),8,10,13,25;
        FINITE (1..n) /\
        s SUBSET 1..n /\
        (!x.
             x IN (1..n) DIFF s
             ==> real_le (real_of_num 0)
                 ((\x.
                       real_sub (real_div (mangoldt x) (real_of_num x))
                       (if prime x
                        then real_div (log (real_of_num x))
                             (real_of_num x)
                        else (real_of_num 0)))
                 x)) [33]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [IN_DIFF; FINITE_NUMSEG; REAL_SUB_LE])),8,10,13,24;
        real_le
        (sum s
        (\x.
             real_sub (real_div (mangoldt x) (real_of_num x))
             (if prime x
              then real_div (log (real_of_num x)) (real_of_num x)
              else (real_of_num 0))))
        (sum (1..n)
        (\x.
             real_sub (real_div (mangoldt x) (real_of_num x))
             (if prime x
              then real_div (log (real_of_num x)) (real_of_num x)
              else (real_of_num 0)))) [34]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SUM_SUBSET_SIMPLE),8,10,13,33;
        real_le (real_of_num 0)
        (sum s
        (\x.
             real_sub (real_div (mangoldt x) (real_of_num x))
             (if prime x
              then real_div (log (real_of_num x)) (real_of_num x)
              else (real_of_num 0)))) /\
        real_le
        (sum s
        (\x.
             real_sub (real_div (mangoldt x) (real_of_num x))
             (if prime x
              then real_div (log (real_of_num x)) (real_of_num x)
              else (real_of_num 0))))
        (sum (1..n)
        (\x.
             real_sub (real_div (mangoldt x) (real_of_num x))
             (if prime x
              then real_div (log (real_of_num x)) (real_of_num x)
              else (real_of_num 0)))) [35]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),8,10,13,23,34;
        real_le
        (real_abs
        (sum s
        (\x.
             real_sub (real_div (mangoldt x) (real_of_num x))
             (if prime x
              then real_div (log (real_of_num x)) (real_of_num x)
              else (real_of_num 0)))))
        (real_abs
        (sum (1..n)
        (\x.
             real_sub (real_div (mangoldt x) (real_of_num x))
             (if prime x
              then real_div (log (real_of_num x)) (real_of_num x)
              else (real_of_num 0))))) [36]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "&0 <= x /\\ x <= y ==> abs x <= abs y"))),8,10,13,35;
        real_le
        (real_abs
        (real_sub (sum s (\d. real_div (mangoldt d) (real_of_num d)))
        (sum s
        (\x.
             if prime x
             then real_div (log (real_of_num x)) (real_of_num x)
             else (real_of_num 0)))))
        (real_abs
        (real_sub
         (sum (1..n) (\d. real_div (mangoldt d) (real_of_num d)))
        (sum (1..n)
        (\p.
             if prime p
             then real_div (log (real_of_num p)) (real_of_num p)
             else (real_of_num 0))))) [37]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [GSYM SUM_SUB; FINITE_NUMSEG]),8,10,13,36;
        real_le
        (real_abs
        (real_sub (sum s (\d. real_div (mangoldt d) (real_of_num d)))
        (sum {p | p IN s /\ prime p}
        (\p. real_div (log (real_of_num p)) (real_of_num p)))))
        (real_abs
        (real_sub
         (sum (1..n) (\d. real_div (mangoldt d) (real_of_num d)))
        (sum {p | p IN 1..n /\ prime p}
        (\p. real_div (log (real_of_num p)) (real_of_num p))))) [38]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [SUM_RESTRICT_SET; FINITE_NUMSEG]),8,10,13,37;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [CONJ_SYM]),8,10,13,38;
      real_le
      (real_abs
      (real_sub (sum s (\d. real_div (mangoldt d) (real_of_num d)))
      (sum {p | prime p /\ p IN s}
      (\p. real_div (log (real_of_num p)) (real_of_num p)))))
      (real_abs
      (real_sub
       (sum (1..n) (\d. real_div (mangoldt d) (real_of_num d)))
      (sum {p | prime p /\ p IN 1..n}
      (\p. real_div (log (real_of_num p)) (real_of_num p))))) [39]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE(s:num->bool)") ASSUME_TAC),8,10,11,12;
      !x. (prime x /\ 1 <= x /\ x <= n) = (prime x /\ x <= n) [40]
        by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [ARITH_RULE (parse_term "2 <= p ==> 1 <= p"); PRIME_GE_2]),8,10;
      {p | prime p /\ p IN 1..n} = {p | prime p /\ p <= n} [41]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_NUMSEG]),8,10,40;
      !x.
          x <= n
          ==> prime x
          ==> real_div (log (real_of_num x)) (real_of_num x) =
              real_div (mangoldt x) (real_of_num x) [42]
      proof
        let x be num;
        assume x <= n [43];
        assume prime x [44];
        real_div (log (real_of_num x)) (real_of_num x) =
        real_div (mangoldt (x EXP 1)) (real_of_num x) [45]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [MANGOLDT_PRIMEPOW; ARITH]),8,10,44,43;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) ((o) RAND_CONV LAND_CONV) RAND_CONV) [GSYM EXP_1]),8,10,44,43,45;
      !x.
          prime x /\ x <= n
          ==> real_div (log (real_of_num x)) (real_of_num x) =
              real_div (mangoldt x) (real_of_num x) [46]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),8,10,42;
      !x.
          x IN {p | prime p /\ p <= n}
          ==> (\p. real_div (log (real_of_num p)) (real_of_num p)) x =
              (\d. real_div (mangoldt d) (real_of_num d)) x [47]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_ELIM_THM])),8,10,46;
      sum {p | prime p /\ p <= n}
      (\p. real_div (log (real_of_num p)) (real_of_num p)) =
      sum {p | prime p /\ p <= n}
      (\d. real_div (mangoldt d) (real_of_num d)) [48]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SUM_EQ),8,10,47;
      !x.
          (?p k. (prime p /\ p EXP k <= n /\ k >= 1) /\ x = p EXP k)
          ==> 1 <= x /\ x <= n [49]
      proof
        let x be num;
        !k p.
            x = p EXP k
            ==> k >= 1
            ==> p EXP k <= n
            ==> prime p
            ==> 1 <= x /\ x <= n [50]
        proof
          let k p be num;
          assume x = p EXP k [51];
          assume k >= 1 [52];
          assume p EXP k <= n [53];
          assume prime p [54];
          ~(p = 0 /\ ~(k = 0)) [55]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_0]),8,10,54,53,52,51;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH_RULE (parse_term "1 <= x <=> ~(x = 0)"); EXP_EQ_0]),8,10,54,53,52,51,55;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),8,10,50;
      !x.
          (1 <= x /\ x <= n) /\
          ~(?p k. (prime p /\ p EXP k <= n /\ k >= 1) /\ x = p EXP k)
          ==> real_div (mangoldt x) (real_of_num x) = (real_of_num 0) [56]
      proof
        let x be num;
        ~(?p k. (prime p /\ p EXP k <= n /\ k >= 1) /\ x = p EXP k)
        ==> x <= n
        ==> 1 <= x
        ==> real_div (mangoldt x) (real_of_num x) = (real_of_num 0) [57]
        proof
          assume ~(?p k.
                       (prime p /\ p EXP k <= n /\ k >= 1) /\
                       x = p EXP k) [58];
          assume x <= n [59];
          assume 1 <= x [60];
          (if ?p k. 1 <= k /\ prime p /\ x = p EXP k
           then log (real_of_num (@p. prime p /\ num_divides p x))
           else (real_of_num 0)) =
          (real_of_num 0) [61]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [GE]),8,10,60,59,58;
          mangoldt x = (real_of_num 0) [62]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [mangoldt]),8,10,60,59,58,61;
          mangoldt x = (real_of_num 0) \/
          real_inv (real_of_num x) = (real_of_num 0) [63]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISJ1_TAC),8,10,60,59,58,62;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; REAL_ENTIRE]),8,10,60,59,58,63;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),8,10,57;
      (!x.
           (?p k. (prime p /\ p EXP k <= n /\ k >= 1) /\ x = p EXP k)
           ==> 1 <= x /\ x <= n) /\
      (!x.
           (1 <= x /\ x <= n) /\
           ~(?p k. (prime p /\ p EXP k <= n /\ k >= 1) /\ x = p EXP k)
           ==> real_div (mangoldt x) (real_of_num x) = (real_of_num 0)) [64]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),8,10,49,56;
      {p EXP k | prime p /\ p EXP k <= n /\ k >= 1} SUBSET 1..n /\
      (!x.
           x IN 1..n /\
           ~(x IN {p EXP k | prime p /\ p EXP k <= n /\ k >= 1})
           ==> (\d. real_div (mangoldt d) (real_of_num d)) x =
               (real_of_num 0)) [65]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [IN_ELIM_THM; SUBSET; IN_NUMSEG])),8,10,64;
      sum (1..n) (\d. real_div (mangoldt d) (real_of_num d)) =
      sum {p EXP k | prime p /\ p EXP k <= n /\ k >= 1}
      (\d. real_div (mangoldt d) (real_of_num d)) [66]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SUM_SUPERSET),8,10,65;
      !x.
          (?p k. (prime p /\ p EXP k <= n /\ k >= 1) /\ x = p EXP k)
          ==> x <= n [67]
        by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),8,10;
      FINITE (0..n) /\
      {p EXP k | prime p /\ p EXP k <= n /\ k >= 1} SUBSET 0..n [68]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SUBSET; IN_ELIM_THM; FINITE_NUMSEG; IN_NUMSEG; LE_0]),8,10,67;
      ?t.
          FINITE t /\
          {p EXP k | prime p /\ p EXP k <= n /\ k >= 1} SUBSET t [69]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "0..n")),8,10,68;
      FINITE {p EXP k | prime p /\ p EXP k <= n /\ k >= 1} [70]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),8,10,69;
      !x.
          ~((?p k. (prime p /\ p EXP k <= n /\ k >= 2) /\ x = p EXP k) /\
            prime x /\
            x <= n) [71]
        by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [PRIME_EXP; ARITH_RULE (parse_term "~(1 >= 2)")]),8,10;
      {p EXP k | prime p /\ p EXP k <= n /\ k >= 2} INTER
      {p | prime p /\ p <= n} =
      {} [72]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXTENSION; IN_INTER; IN_ELIM_THM; NOT_IN_EMPTY]),8,10,71;
      !x.
          ((?p k. (prime p /\ p EXP k <= n /\ k >= 2) /\ x = p EXP k) \/
           prime x /\ x <= n) =
          (?p k.
               (prime p /\ p EXP k <= n /\ (k >= 2 \/ k = 1)) /\
               x = p EXP k) [73]
        by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [EXP_1]),8,10;
      {p EXP k | prime p /\ p EXP k <= n /\ k >= 2} UNION
      {p | prime p /\ p <= n} =
      {p EXP k | prime p /\ p EXP k <= n /\ (k >= 2 \/ k = 1)} [74]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXTENSION; IN_UNION; IN_ELIM_THM]),8,10,73;
      {p EXP k | prime p /\ p EXP k <= n /\ k >= 2} UNION
      {p | prime p /\ p <= n} =
      {p EXP k | prime p /\ p EXP k <= n /\ k >= 1} [75]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "k >= 1 <=> k >= 2 \\/ k = 1")]),8,10,74;
      {p EXP k | prime p /\ p EXP k <= n /\ k >= 2} INTER
      {p | prime p /\ p <= n} =
      {} /\
      {p EXP k | prime p /\ p EXP k <= n /\ k >= 2} UNION
      {p | prime p /\ p <= n} =
      {p EXP k | prime p /\ p EXP k <= n /\ k >= 1} [76]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),8,10,72,75;
      FINITE {p EXP k | prime p /\ p EXP k <= n /\ k >= 1} /\
      {p EXP k | prime p /\ p EXP k <= n /\ k >= 2} INTER
      {p | prime p /\ p <= n} =
      {} /\
      {p EXP k | prime p /\ p EXP k <= n /\ k >= 2} UNION
      {p | prime p /\ p <= n} =
      {p EXP k | prime p /\ p EXP k <= n /\ k >= 1} [77]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),8,10,70,76;
      real_add
      (sum {p EXP k | prime p /\ p EXP k <= n /\ k >= 2}
      (\d. real_div (mangoldt d) (real_of_num d)))
      (sum {p | prime p /\ p <= n}
      (\d. real_div (mangoldt d) (real_of_num d))) =
      sum {p EXP k | prime p /\ p EXP k <= n /\ k >= 1}
      (\d. real_div (mangoldt d) (real_of_num d)) [78]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SUM_UNION_EQ),8,10,77;
      sum {p EXP k | prime p /\ p EXP k <= n /\ k >= 1}
      (\d. real_div (mangoldt d) (real_of_num d)) =
      real_add
      (sum {p EXP k | prime p /\ p EXP k <= n /\ k >= 2}
      (\d. real_div (mangoldt d) (real_of_num d)))
      (sum {p | prime p /\ p <= n}
      (\d. real_div (mangoldt d) (real_of_num d))) [79]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC SYM_CONV),8,10,78;
      sum (1..n) (\d. real_div (mangoldt d) (real_of_num d)) =
      sum {p EXP k | prime p /\ p EXP k <= n /\ k >= 1}
      (\d. real_div (mangoldt d) (real_of_num d)) /\
      sum {p EXP k | prime p /\ p EXP k <= n /\ k >= 1}
      (\d. real_div (mangoldt d) (real_of_num d)) =
      real_add
      (sum {p EXP k | prime p /\ p EXP k <= n /\ k >= 2}
      (\d. real_div (mangoldt d) (real_of_num d)))
      (sum {p | prime p /\ p <= n}
      (\d. real_div (mangoldt d) (real_of_num d))) [80]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),8,10,66,79;
      ?y.
          sum (1..n) (\d. real_div (mangoldt d) (real_of_num d)) = y /\
          y =
          real_add
          (sum {p EXP k | prime p /\ p EXP k <= n /\ k >= 2}
          (\d. real_div (mangoldt d) (real_of_num d)))
          (sum {p | prime p /\ p <= n}
          (\d. real_div (mangoldt d) (real_of_num d))) [81]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "sum {p EXP k | prime p /\\ p EXP k <= n /\\ k >= 1}\n          (\\d. mangoldt d / &d)")),8,10,80;
      sum (1..n) (\d. real_div (mangoldt d) (real_of_num d)) =
      real_add
      (sum {p EXP k | prime p /\ p EXP k <= n /\ k >= 2}
      (\d. real_div (mangoldt d) (real_of_num d)))
      (sum {p | prime p /\ p <= n}
      (\d. real_div (mangoldt d) (real_of_num d))) [82]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC EQ_TRANS),8,10,81;
      real_sub (sum (1..n) (\d. real_div (mangoldt d) (real_of_num d)))
      (sum {p | prime p /\ p <= n}
      (\d. real_div (mangoldt d) (real_of_num d))) =
      sum {p EXP k | prime p /\ p EXP k <= n /\ k >= 2}
      (\d. real_div (mangoldt d) (real_of_num d)) [83]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_EQ_SUB_RADD]),8,10,82;
      real_sub (sum (1..n) (\d. real_div (mangoldt d) (real_of_num d)))
      (sum {p | prime p /\ p <= n}
      (\p. real_div (log (real_of_num p)) (real_of_num p))) =
      sum {p EXP k | prime p /\ p EXP k <= n /\ k >= 2}
      (\d. real_div (mangoldt d) (real_of_num d)) [84] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "sum {p | prime p /\\ p <= n} (\\p. log (&p) / &p) =\n      sum {p | prime p /\\ p <= n} (\\d. mangoldt d / &d)")
  SUBST1_TAC),8,10,48,83;
      !x.
          x IN {p EXP k | prime p /\ p EXP k <= n /\ k >= 2}
          ==> real_le (real_of_num 0)
              ((\d. real_div (mangoldt d) (real_of_num d)) x) [85]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [REAL_LE_DIV; REAL_POS; MANGOLDT_POS_LE])),8,10;
      real_le (real_of_num 0)
      (sum {p EXP k | prime p /\ p EXP k <= n /\ k >= 2}
      (\d. real_div (mangoldt d) (real_of_num d))) [86]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SUM_POS_LE),8,10,85;
      !x.
          (?p k. (prime p /\ p EXP k <= n /\ k >= 2) /\ x = p EXP k)
          ==> x <= n [87]
        by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),8,10;
      FINITE (0..n) /\
      {p EXP k | prime p /\ p EXP k <= n /\ k >= 2} SUBSET 0..n [88]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SUBSET; IN_ELIM_THM; FINITE_NUMSEG; IN_NUMSEG; LE_0]),8,10,87;
      ?t.
          FINITE t /\
          {p EXP k | prime p /\ p EXP k <= n /\ k >= 2} SUBSET t [89]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "0..n")),8,10,88;
      FINITE {p EXP k | prime p /\ p EXP k <= n /\ k >= 2} [90]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),8,10,89;
      !x.
          (?p k. (prime p /\ p EXP k <= n /\ k >= 2) /\ x = p EXP k)
          ==> (?p1 p2.
                   (((1 <= p1 /\ p1 <= n) /\ prime p1) /\
                    2 <= p2 /\
                    p2 <= n) /\
                   p1 EXP p2 = x /\
                   real_le (real_div (mangoldt x) (real_of_num x))
                   (real_div (log (real_of_num p1))
                   (real_pow (real_of_num p1) p2))) [91]
      proof
        let x be num;
        !p.
            (?k. (prime p /\ p EXP k <= n /\ k >= 2) /\ x = p EXP k)
            ==> (?p2.
                     (((1 <= p /\ p <= n) /\ prime p) /\
                      2 <= p2 /\
                      p2 <= n) /\
                     p EXP p2 = x /\
                     real_le (real_div (mangoldt x) (real_of_num x))
                     (real_div (log (real_of_num p))
                     (real_pow (real_of_num p) p2))) [92]
        proof
          let p be num;
          !k.
              (prime p /\ p EXP k <= n /\ k >= 2) /\ x = p EXP k
              ==> (((1 <= p /\ p <= n) /\ prime p) /\ 2 <= k /\ k <= n) /\
                  p EXP k = x /\
                  real_le (real_div (mangoldt x) (real_of_num x))
                  (real_div (log (real_of_num p))
                  (real_pow (real_of_num p) k)) [93]
          proof
            let k be num;
            x = p EXP k
            ==> k >= 2
            ==> p EXP k <= n
            ==> prime p
            ==> (((1 <= p /\ p <= n) /\ prime p) /\ 2 <= k /\ k <= n) /\
                p EXP k = x /\
                real_le (real_div (mangoldt x) (real_of_num x))
                (real_div (log (real_of_num p))
                (real_pow (real_of_num p) k)) [94]
            proof
              assume x = p EXP k [95];
              assume k >= 2 [96];
              assume p EXP k <= n [97];
              assume prime p [98];
              p = 1 \/ 1 <= k [99]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),8,10,98,97,96;
              p EXP 1 <= p EXP k [100]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [PRIME_IMP_NZ; LE_EXP]),8,10,98,97,96,99;
              p <= p EXP k [101]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1]),8,10,98,97,96,100;
              p <= p EXP k /\ p EXP k <= n [102]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),8,10,98,97,96,101;
              ?n'. p <= n' /\ n' <= n [103]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p EXP k")),8,10,98,97,96,102;
              p <= n [104]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),8,10,98,97,96,103;
              k <= 2 EXP k /\ 2 EXP k <= p EXP k [105]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [LT_POW2_REFL; LT_IMP_LE; EXP_MONO_LE; PRIME_GE_2]),8,10,98,97,96;
              ?n. k <= n /\ n <= p EXP k [106]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "2 EXP k")),8,10,98,97,96,105;
              k <= p EXP k [107]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),8,10,98,97,96,106;
              k <= p EXP k /\ p EXP k <= n [108]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),8,10,98,97,96,107;
              ?n'. k <= n' /\ n' <= n [109]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p EXP k")),8,10,98,97,96,108;
              k <= n [110]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),8,10,98,97,96,109;
              p <= n /\ k <= n [111]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),8,10,98,97,96,104,110;
              (1 <= p /\ p <= n) /\ k <= n [112]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [PRIME_IMP_NZ; ARITH_RULE (parse_term "1 <= k <=> ~(k = 0)")]),8,10,98,97,96,111;
              (((1 <= p /\ p <= n) /\ prime p) /\ 2 <= k /\ k <= n) /\
              p EXP k = p EXP k /\
              real_le
              (real_div (mangoldt (p EXP k)) (real_of_num (p EXP k)))
              (real_div (log (real_of_num p))
              (real_pow (real_of_num p) k)) [113]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [MANGOLDT_PRIMEPOW;
  GSYM REAL_OF_NUM_POW;
  REAL_LE_REFL;
  ARITH_RULE (parse_term "k >= 2 ==> 1 <= k /\\ 2 <= k")]),8,10,98,97,96,112;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),8,10,98,97,96,95,113;
          qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),8,10,94;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),8,10,93;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),8,10,92;
      (!p1 p2.
           p1 IN {p | p IN 1..n /\ prime p} /\ p2 IN 2..n
           ==> real_le (real_of_num 0)
               (real_div (log (real_of_num p1))
               (real_pow (real_of_num p1) p2))) /\
      (!x.
           x IN {p EXP k | prime p /\ p EXP k <= n /\ k >= 2}
           ==> (?p1 p2.
                    (p1 IN {p | p IN 1..n /\ prime p} /\ p2 IN 2..n) /\
                    p1 EXP p2 = x /\
                    real_le (real_div (mangoldt x) (real_of_num x))
                    (real_div (log (real_of_num p1))
                    (real_pow (real_of_num p1) p2)))) [114] by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC
  [IN_ELIM_THM;
  IN_NUMSEG;
  REAL_LE_DIV;
  REAL_POW_LE;
  REAL_POS;
  LOG_POS;
  REAL_OF_NUM_LE]),8,10,91;
      (!y.
           y IN {p,j | p IN {p | p IN 1..n /\ prime p} /\ j IN 2..n}
           ==> real_le (real_of_num 0)
               ((\(p,j).
                     real_div (log (real_of_num p))
                     (real_pow (real_of_num p) j))
               y)) /\
      (!x.
           x IN {p EXP k | prime p /\ p EXP k <= n /\ k >= 2}
           ==> (?y.
                    y IN
                    {p,j | p IN {p | p IN 1..n /\ prime p} /\ j IN 2..n} /\
                    (\(p,k). p EXP k) y = x /\
                    real_le (real_div (mangoldt x) (real_of_num x))
                    ((\(p,j).
                          real_div (log (real_of_num p))
                          (real_pow (real_of_num p) j))
                    y))) [115]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM; IN_ELIM_PAIR_THM; EXISTS_PAIR_THM]),8,10,114;
      FINITE {p EXP k | prime p /\ p EXP k <= n /\ k >= 2} /\
      (!y.
           y IN {p,j | p IN {p | p IN 1..n /\ prime p} /\ j IN 2..n}
           ==> real_le (real_of_num 0)
               ((\(p,j).
                     real_div (log (real_of_num p))
                     (real_pow (real_of_num p) j))
               y)) /\
      (!x.
           x IN {p EXP k | prime p /\ p EXP k <= n /\ k >= 2}
           ==> (?y.
                    y IN
                    {p,j | p IN {p | p IN 1..n /\ prime p} /\ j IN 2..n} /\
                    (\(p,k). p EXP k) y = x /\
                    real_le (real_div (mangoldt x) (real_of_num x))
                    ((\(p,j).
                          real_div (log (real_of_num p))
                          (real_pow (real_of_num p) j))
                    y))) [116]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),8,10,90,115;
      FINITE {p EXP k | prime p /\ p EXP k <= n /\ k >= 2} /\
      FINITE {p,j | p IN {p | p IN 1..n /\ prime p} /\ j IN 2..n} /\
      (!y.
           y IN {p,j | p IN {p | p IN 1..n /\ prime p} /\ j IN 2..n}
           ==> real_le (real_of_num 0)
               ((\(p,j).
                     real_div (log (real_of_num p))
                     (real_pow (real_of_num p) j))
               y)) /\
      (!x.
           x IN {p EXP k | prime p /\ p EXP k <= n /\ k >= 2}
           ==> (?y.
                    y IN
                    {p,j | p IN {p | p IN 1..n /\ prime p} /\ j IN 2..n} /\
                    (\(p,k). p EXP k) y = x /\
                    real_le
                    ((\d. real_div (mangoldt d) (real_of_num d)) x)
                    ((\(p,j).
                          real_div (log (real_of_num p))
                          (real_pow (real_of_num p) j))
                    y))) [117]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [FINITE_PRODUCT; FINITE_NUMSEG; FINITE_RESTRICT])),8,10,116;
      ?i.
          FINITE {p EXP k | prime p /\ p EXP k <= n /\ k >= 2} /\
          FINITE {p,j | p IN {p | p IN 1..n /\ prime p} /\ j IN 2..n} /\
          (!y.
               y IN
               {p,j | p IN {p | p IN 1..n /\ prime p} /\ j IN 2..n}
               ==> real_le (real_of_num 0)
                   ((\(p,j).
                         real_div (log (real_of_num p))
                         (real_pow (real_of_num p) j))
                   y)) /\
          (!x.
               x IN {p EXP k | prime p /\ p EXP k <= n /\ k >= 2}
               ==> (?y.
                        y IN
                        {p,j | p IN {p | p IN 1..n /\ prime p} /\
                               j IN 2..n} /\
                        i y = x /\
                        real_le
                        ((\d. real_div (mangoldt d) (real_of_num d)) x)
                        ((\(p,j).
                              real_div (log (real_of_num p))
                              (real_pow (real_of_num p) j))
                        y))) [118]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "\\(p,k). p EXP k"))),8,10,117;
      real_le
      (sum {p EXP k | prime p /\ p EXP k <= n /\ k >= 2}
      (\d. real_div (mangoldt d) (real_of_num d)))
      (sum {p,j | p IN {p | p IN 1..n /\ prime p} /\ j IN 2..n}
      (\(p,j).
           real_div (log (real_of_num p)) (real_pow (real_of_num p) j))) [119]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SUM_LE_INCLUDED),8,10,118;
      real_le
      (sum {p EXP k | prime p /\ p EXP k <= n /\ k >= 2}
      (\d. real_div (mangoldt d) (real_of_num d)))
      (sum {p | p IN 1..n /\ prime p}
      (\p.
           sum (2..n)
           (\k.
                real_div (log (real_of_num p))
                (real_pow (real_of_num p) k)))) [120]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [SUM_SUM_PRODUCT; FINITE_NUMSEG; FINITE_RESTRICT]),8,10,119;
      !p.
          p IN {p | p IN 1..n /\ prime p}
          ==> real_le
              (real_mul (log (real_of_num p))
              (if n < 2
               then (real_of_num 0)
               else if real_inv (real_of_num p) = (real_of_num 1)
                    then (real_of_num ((n + 1) - 2))
                    else real_mul
                         (real_sub
                          (real_pow (real_inv (real_of_num p)) 2)
                         (real_pow (real_inv (real_of_num p)) (SUC n)))
                         (real_inv
                         (real_sub (real_of_num 1)
                         (real_inv (real_of_num p))))))
              (real_div (log (real_of_num p))
              (real_mul (real_of_num p)
              (real_sub (real_of_num p) (real_of_num 1)))) [121]
      proof
        let p be num;
        prime p
        ==> p <= n
        ==> 1 <= p
        ==> real_le
            (real_mul (log (real_of_num p))
            (if n < 2
             then (real_of_num 0)
             else real_mul
                  (real_sub (real_pow (real_inv (real_of_num p)) 2)
                  (real_pow (real_inv (real_of_num p)) (SUC n)))
                  (real_inv
                  (real_sub (real_of_num 1) (real_inv (real_of_num p))))))
            (real_div (log (real_of_num p))
            (real_mul (real_of_num p)
            (real_sub (real_of_num p) (real_of_num 1)))) [122]
        proof
          assume prime p [123];
          assume p <= n [124];
          assume 1 <= p [125];
          n < 2
          ==> real_le (real_mul (log (real_of_num p)) (real_of_num 0))
              (real_div (log (real_of_num p))
              (real_mul (real_of_num p)
              (real_sub (real_of_num p) (real_of_num 1)))) [126]
          proof
            assume n < 2 [127];
          qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [REAL_MUL_RZERO;
  REAL_LE_DIV;
  REAL_LE_MUL;
  REAL_SUB_LE;
  REAL_OF_NUM_LE;
  LOG_POS;
  LE_0]),8,10,125,124,123,127;
          ~(n < 2)
          ==> real_le
              (real_mul (log (real_of_num p))
              (real_mul
               (real_sub (real_pow (real_inv (real_of_num p)) 2)
               (real_pow (real_inv (real_of_num p)) (SUC n)))
              (real_inv
              (real_sub (real_of_num 1) (real_inv (real_of_num p))))))
              (real_div (log (real_of_num p))
              (real_mul (real_of_num p)
              (real_sub (real_of_num p) (real_of_num 1)))) [128]
          proof
            assume ~(n < 2) [129];
            real_le (real_of_num 1) (real_of_num p) [130]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_OF_NUM_LE]),8,10,125,124,123,129;
            real_le (real_inv (real_of_num p)) (real_of_num 1) [131]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_INV_LE_1),8,10,125,124,123,129,130;
            real_le (real_of_num 0)
            (real_pow (real_inv (real_of_num p)) (SUC n)) /\
            real_le (real_of_num 0)
            (real_inv
            (real_sub (real_of_num 1) (real_inv (real_of_num p)))) [132]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_POW_LE; REAL_LE_INV_EQ; REAL_POS; REAL_SUB_LE]),8,10,125,124,123,129,131;
            real_le (real_of_num 0)
            (real_mul (real_pow (real_inv (real_of_num p)) (SUC n))
            (real_inv
            (real_sub (real_of_num 1) (real_inv (real_of_num p))))) [133]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL),8,10,125,124,123,129,132;
            real_le (real_of_num 2) (real_of_num p)
            ==> real_mul (real_pow (real_inv (real_of_num p)) 2)
                (real_inv
                (real_sub (real_of_num 1) (real_inv (real_of_num p)))) =
                real_inv
                (real_mul (real_of_num p)
                (real_sub (real_of_num p) (real_of_num 1))) [134]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (CONV_TAC REAL_FIELD),8,10,125,124,123,129;
            2 <= p
            ==> real_mul (real_pow (real_inv (real_of_num p)) 2)
                (real_inv
                (real_sub (real_of_num 1) (real_inv (real_of_num p)))) =
                real_inv
                (real_mul (real_of_num p)
                (real_sub (real_of_num p) (real_of_num 1))) [135]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_LE]),8,10,125,124,123,129,134;
            real_mul (real_pow (real_inv (real_of_num p)) 2)
            (real_inv
            (real_sub (real_of_num 1) (real_inv (real_of_num p)))) =
            real_inv
            (real_mul (real_of_num p)
            (real_sub (real_of_num p) (real_of_num 1))) [136]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP PRIME_GE_2))),8,10,125,124,123,129,135;
            real_le
            (real_mul (real_pow (real_inv (real_of_num p)) 2)
            (real_inv
            (real_sub (real_of_num 1) (real_inv (real_of_num p)))))
            (real_inv
            (real_mul (real_of_num p)
            (real_sub (real_of_num p) (real_of_num 1)))) [137]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_EQ_IMP_LE),8,10,125,124,123,129,136;
            real_le (real_of_num 0)
            (real_mul (real_pow (real_inv (real_of_num p)) (SUC n))
            (real_inv
            (real_sub (real_of_num 1) (real_inv (real_of_num p))))) /\
            real_le
            (real_mul (real_pow (real_inv (real_of_num p)) 2)
            (real_inv
            (real_sub (real_of_num 1) (real_inv (real_of_num p)))))
            (real_inv
            (real_mul (real_of_num p)
            (real_sub (real_of_num p) (real_of_num 1)))) [138]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,10,125,124,123,129,133,137;
            real_le
            (real_mul
             (real_sub (real_pow (real_inv (real_of_num p)) 2)
             (real_pow (real_inv (real_of_num p)) (SUC n)))
            (real_inv
            (real_sub (real_of_num 1) (real_inv (real_of_num p)))))
            (real_inv
            (real_mul (real_of_num p)
            (real_sub (real_of_num p) (real_of_num 1)))) [139]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "&0 <= y * z /\\ x * z <= a ==> (x - y) * z <= a"))),8,10,125,124,123,129,138;
            real_le (real_of_num 0) (log (real_of_num p)) /\
            real_le
            (real_mul
             (real_sub (real_pow (real_inv (real_of_num p)) 2)
             (real_pow (real_inv (real_of_num p)) (SUC n)))
            (real_inv
            (real_sub (real_of_num 1) (real_inv (real_of_num p)))))
            (real_inv
            (real_mul (real_of_num p)
            (real_sub (real_of_num p) (real_of_num 1)))) [140]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [LOG_POS; REAL_OF_NUM_LE]),8,10,125,124,123,129,139;
            real_le
            (real_mul (log (real_of_num p))
            (real_mul
             (real_sub (real_pow (real_inv (real_of_num p)) 2)
             (real_pow (real_inv (real_of_num p)) (SUC n)))
            (real_inv
            (real_sub (real_of_num 1) (real_inv (real_of_num p))))))
            (real_mul (log (real_of_num p))
            (real_inv
            (real_mul (real_of_num p)
            (real_sub (real_of_num p) (real_of_num 1))))) [141]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),8,10,125,124,123,129,140;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div]),8,10,125,124,123,129,141;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),8,10,125,124,123,126,128;
        (1 <= p /\ p <= n) /\ prime p
        ==> real_le
            (real_mul (log (real_of_num p))
            (if n < 2
             then (real_of_num 0)
             else real_mul
                  (real_sub (real_pow (real_inv (real_of_num p)) 2)
                  (real_pow (real_inv (real_of_num p)) (SUC n)))
                  (real_inv
                  (real_sub (real_of_num 1) (real_inv (real_of_num p))))))
            (real_div (log (real_of_num p))
            (real_mul (real_of_num p)
            (real_sub (real_of_num p) (real_of_num 1)))) [142]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),8,10,122;
        (1 <= p /\ p <= n) /\ prime p
        ==> real_le
            (real_mul (log (real_of_num p))
            (if n < 2
             then (real_of_num 0)
             else if real_inv (real_of_num p) = (real_of_num 1)
                  then (real_of_num ((n + 1) - 2))
                  else real_mul
                       (real_sub
                        (real_pow (real_inv (real_of_num p)) 2)
                       (real_pow (real_inv (real_of_num p)) (SUC n)))
                       (real_inv
                       (real_sub (real_of_num 1)
                       (real_inv (real_of_num p))))))
            (real_div (log (real_of_num p))
            (real_mul (real_of_num p)
            (real_sub (real_of_num p) (real_of_num 1)))) [143] by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [REAL_INV_EQ_1;
  REAL_OF_NUM_EQ;
  PRIME_GE_2;
  ARITH_RULE (parse_term "2 <= p ==> ~(p = 1)")]),8,10,142;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; IN_NUMSEG]),8,10,143;
      !x.
          x IN {p | p IN 1..n /\ prime p}
          ==> real_le
              (real_mul (log (real_of_num x))
              (if n < 2
               then (real_of_num 0)
               else if real_inv (real_of_num x) = (real_of_num 1)
                    then (real_of_num ((n + 1) - 2))
                    else real_mul
                         (real_sub
                          (real_pow (real_inv (real_of_num x)) 2)
                         (real_pow (real_inv (real_of_num x)) (SUC n)))
                         (real_inv
                         (real_sub (real_of_num 1)
                         (real_inv (real_of_num x))))))
              (real_div (log (real_of_num x))
              (real_mul (real_of_num x)
              (real_sub (real_of_num x) (real_of_num 1)))) [144]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "p:num")),8,10,121;
      FINITE {p | p IN 1..n /\ prime p} /\
      (!x.
           x IN {p | p IN 1..n /\ prime p}
           ==> real_le
               ((\p.
                     real_mul (log (real_of_num p))
                     (if n < 2
                      then (real_of_num 0)
                      else if real_inv (real_of_num p) =
                              (real_of_num 1)
                           then (real_of_num ((n + 1) - 2))
                           else real_mul
                                (real_sub
                                 (real_pow (real_inv (real_of_num p))
                                 2)
                                (real_pow (real_inv (real_of_num p))
                                (SUC n)))
                                (real_inv
                                (real_sub (real_of_num 1)
                                (real_inv (real_of_num p))))))
               x)
               ((\p.
                     real_div (log (real_of_num p))
                     (real_mul (real_of_num p)
                     (real_sub (real_of_num p) (real_of_num 1))))
               x)) [145]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [FINITE_NUMSEG; FINITE_RESTRICT])),8,10,144;
      real_le
      (sum {p | p IN 1..n /\ prime p}
      (\p.
           real_mul (log (real_of_num p))
           (if n < 2
            then (real_of_num 0)
            else if real_inv (real_of_num p) = (real_of_num 1)
                 then (real_of_num ((n + 1) - 2))
                 else real_mul
                      (real_sub (real_pow (real_inv (real_of_num p)) 2)
                      (real_pow (real_inv (real_of_num p)) (SUC n)))
                      (real_inv
                      (real_sub (real_of_num 1)
                      (real_inv (real_of_num p)))))))
      (sum {p | p IN 1..n /\ prime p}
      (\p.
           real_div (log (real_of_num p))
           (real_mul (real_of_num p)
           (real_sub (real_of_num p) (real_of_num 1))))) [146]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SUM_LE),8,10,145;
      !x.
          ((1 <= x /\ x <= n) /\ prime x) /\ ~(2 <= x /\ x <= n)
          ==> real_le
              (real_div (log (real_of_num x))
              (real_mul (real_of_num x)
              (real_sub (real_of_num x) (real_of_num 1))))
              (real_of_num 0) [147]
        by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [PRIME_GE_2]),8,10;
      !x.
          (2 <= x /\ x <= n) /\ ~((1 <= x /\ x <= n) /\ prime x)
          ==> real_le (real_of_num 0)
              (real_div (log (real_of_num x))
              (real_mul (real_of_num x)
              (real_sub (real_of_num x) (real_of_num 1)))) [148] by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC
  [LOG_POS;
  REAL_OF_NUM_LE;
  ARITH_RULE (parse_term "2 <= p ==> 1 <= p");
  REAL_LE_MUL;
  REAL_POS;
  REAL_SUB_LE;
  REAL_LE_DIV]),8,10;
      (!x.
           ((1 <= x /\ x <= n) /\ prime x) /\ ~(2 <= x /\ x <= n)
           ==> real_le
               (real_div (log (real_of_num x))
               (real_mul (real_of_num x)
               (real_sub (real_of_num x) (real_of_num 1))))
               (real_of_num 0)) /\
      (!x.
           (2 <= x /\ x <= n) /\ ~((1 <= x /\ x <= n) /\ prime x)
           ==> real_le (real_of_num 0)
               (real_div (log (real_of_num x))
               (real_mul (real_of_num x)
               (real_sub (real_of_num x) (real_of_num 1))))) [149]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),8,10,147,148;
      (!x.
           x IN {p | p IN 1..n /\ prime p} DIFF (2..n)
           ==> real_le
               (real_div (log (real_of_num x))
               (real_mul (real_of_num x)
               (real_sub (real_of_num x) (real_of_num 1))))
               (real_of_num 0)) /\
      (!x.
           x IN (2..n) DIFF {p | p IN 1..n /\ prime p}
           ==> real_le (real_of_num 0)
               (real_div (log (real_of_num x))
               (real_mul (real_of_num x)
               (real_sub (real_of_num x) (real_of_num 1))))) [150]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_DIFF; IN_NUMSEG; IN_ELIM_THM]),8,10,149;
      FINITE {p | p IN 1..n /\ prime p} /\
      FINITE (2..n) /\
      (!x.
           x IN {p | p IN 1..n /\ prime p} DIFF (2..n)
           ==> real_le
               ((\p.
                     real_div (log (real_of_num p))
                     (real_mul (real_of_num p)
                     (real_sub (real_of_num p) (real_of_num 1))))
               x)
               (real_of_num 0)) /\
      (!x.
           x IN (2..n) DIFF {p | p IN 1..n /\ prime p}
           ==> real_le (real_of_num 0)
               ((\p.
                     real_div (log (real_of_num p))
                     (real_mul (real_of_num p)
                     (real_sub (real_of_num p) (real_of_num 1))))
               x)) [151]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [FINITE_NUMSEG; FINITE_RESTRICT])),8,10,150;
      real_le
      (sum {p | p IN 1..n /\ prime p}
      (\p.
           real_div (log (real_of_num p))
           (real_mul (real_of_num p)
           (real_sub (real_of_num p) (real_of_num 1)))))
      (sum (2..n)
      (\p.
           real_div (log (real_of_num p))
           (real_mul (real_of_num p)
           (real_sub (real_of_num p) (real_of_num 1))))) [152]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SUM_SUBSET),8,10,151;
      !i.
          i <= n
          ==> 2 <= i
          ==> real_le
              ((\p.
                    real_div (log (real_of_num p))
                    (real_mul (real_of_num p)
                    (real_sub (real_of_num p) (real_of_num 1))))
              i)
              ((\m.
                    real_div (log (real_of_num m))
                    (real_pow
                     (real_sub (real_of_num m) (real_of_num 1))
                    2))
              i) [153]
      proof
        let i be num;
        assume i <= n [154];
        assume 2 <= i [155];
        real_lt (real_of_num 0)
        (real_pow (real_sub (real_of_num i) (real_of_num 1)) 2) /\
        real_le (real_pow (real_sub (real_of_num i) (real_of_num 1)) 2)
        (real_mul (real_of_num i)
        (real_sub (real_of_num i) (real_of_num 1))) [156] by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC
  [REAL_POW_2;
  REAL_LE_RMUL_EQ;
  REAL_LT_MUL;
  REAL_LT_IMP_LE;
  REAL_SUB_LT;
  REAL_OF_NUM_LT;
  ARITH_RULE (parse_term "1 < p <=> 2 <= p");
  REAL_ARITH (parse_term "x - &1 <= x")]),8,10,155,154;
        real_le
        (real_inv
        (real_mul (real_of_num i)
        (real_sub (real_of_num i) (real_of_num 1))))
        (real_inv
        (real_pow (real_sub (real_of_num i) (real_of_num 1)) 2)) [157]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),8,10,155,154,156;
        real_le (real_of_num 0) (log (real_of_num i)) /\
        real_le
        (real_inv
        (real_mul (real_of_num i)
        (real_sub (real_of_num i) (real_of_num 1))))
        (real_inv
        (real_pow (real_sub (real_of_num i) (real_of_num 1)) 2)) [158]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [LOG_POS; REAL_OF_NUM_LE; ARITH_RULE (parse_term "2 <= p ==> 1 <= p")]),8,10,155,154,157;
        real_le
        (real_mul (log (real_of_num i))
        (real_inv
        (real_mul (real_of_num i)
        (real_sub (real_of_num i) (real_of_num 1)))))
        (real_mul (log (real_of_num i))
        (real_inv
        (real_pow (real_sub (real_of_num i) (real_of_num 1)) 2))) [159]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),8,10,155,154,158;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [real_div])),8,10,155,154,159;
      !i.
          2 <= i /\ i <= n
          ==> real_le
              ((\p.
                    real_div (log (real_of_num p))
                    (real_mul (real_of_num p)
                    (real_sub (real_of_num p) (real_of_num 1))))
              i)
              ((\m.
                    real_div (log (real_of_num m))
                    (real_pow
                     (real_sub (real_of_num m) (real_of_num 1))
                    2))
              i) [160]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC)),8,10,153;
      real_le
      (sum (2..n)
      (\p.
           real_div (log (real_of_num p))
           (real_mul (real_of_num p)
           (real_sub (real_of_num p) (real_of_num 1)))))
      (sum (2..n)
      (\m.
           real_div (log (real_of_num m))
           (real_pow (real_sub (real_of_num m) (real_of_num 1)) 2))) [161]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SUM_LE_NUMSEG),8,10,160;
      n < 2
      ==> real_le
          (sum (2..n)
          (\m.
               real_div (log (real_of_num m))
               (real_pow (real_sub (real_of_num m) (real_of_num 1)) 2)))
          (real_of_num 3) [162]
      proof
        assume n < 2 [163];
        2..n = {}
        ==> real_le
            (sum (2..n)
            (\m.
                 real_div (log (real_of_num m))
                 (real_pow (real_sub (real_of_num m) (real_of_num 1))
                 2)))
            (real_of_num 3) [164]
        proof
          assume 2..n = {} [165];
          real_le (real_of_num 0) (real_of_num 3) [166]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC REAL_RAT_REDUCE_CONV),8,10,165;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [SUM_CLAUSES]),8,10,165,166;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [GSYM NUMSEG_EMPTY])),8,10,163,164;
      ~(n < 2)
      ==> real_le
          (sum (2..n)
          (\m.
               real_div (log (real_of_num m))
               (real_pow (real_sub (real_of_num m) (real_of_num 1)) 2)))
          (real_of_num 3) [167]
      proof
        assume ~(n < 2) [168];
        2 <= n
        ==> real_le
            (sum (2..n)
            (\m.
                 real_div (log (real_of_num m))
                 (real_pow (real_sub (real_of_num m) (real_of_num 1))
                 2)))
            (real_of_num 3) [169]
        proof
          assume 2 <= n [170];
          real_le (real_div (real_of_num 1) (real_of_num 2))
          (log (real_of_num 2)) /\
          real_le (log (real_of_num 2)) (real_of_num 1)
          ==> real_le
              (real_div (log (real_of_num 2))
              (real_pow (real_sub (real_of_num 2) (real_of_num 1)) 2))
              (real_of_num 1) [171]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),8,10,170;
          real_le
          (real_div (log (real_of_num 2))
          (real_pow (real_sub (real_of_num 2) (real_of_num 1)) 2))
          (real_of_num 1) [172]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC LOG_2_BOUNDS),8,10,170,171;
          n < 3
          ==> real_le
              (sum (3..n)
              (\m.
                   real_div (log (real_of_num m))
                   (real_pow (real_sub (real_of_num m) (real_of_num 1))
                   2)))
              (real_sub (real_of_num 3) (real_of_num 1)) [173]
          proof
            assume n < 3 [174];
            3..n = {}
            ==> real_le
                (sum (3..n)
                (\m.
                     real_div (log (real_of_num m))
                     (real_pow
                      (real_sub (real_of_num m) (real_of_num 1))
                     2)))
                (real_sub (real_of_num 3) (real_of_num 1)) [175]
            proof
              assume 3..n = {} [176];
              real_le (real_of_num 0)
              (real_sub (real_of_num 3) (real_of_num 1)) [177]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (CONV_TAC REAL_RAT_REDUCE_CONV),8,10,170,176;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [SUM_CLAUSES]),8,10,170,176,177;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [GSYM NUMSEG_EMPTY])),8,10,170,174,175;
          ~(n < 3)
          ==> real_le
              (sum (3..n)
              (\m.
                   real_div (log (real_of_num m))
                   (real_pow (real_sub (real_of_num m) (real_of_num 1))
                   2)))
              (real_sub (real_of_num 3) (real_of_num 1)) [178]
          proof
            assume ~(n < 3) [179];
            3 <= n
            ==> real_le
                (sum (3..n)
                (\m.
                     real_div (log (real_of_num m))
                     (real_pow
                      (real_sub (real_of_num m) (real_of_num 1))
                     2)))
                (real_sub (real_of_num 3) (real_of_num 1)) [180]
            proof
              assume 3 <= n [181];
              !z.
                  Im z = (real_of_num 0) /\
                  (real_le (real_of_num 2) (Re z) /\
                   real_le (Re z) (real_of_num n) \/
                   real_le (real_of_num n) (Re z) /\
                   real_le (Re z) (real_of_num 2))
                  ==> ((\z.
                            vector_sub
                            (vector_sub
                             (clog (vector_sub z (Cx (real_of_num 1))))
                            (clog z))
                            (complex_div (clog z)
                            (vector_sub z (Cx (real_of_num 1))))) has_complex_derivative
                       complex_div (clog z)
                       (complex_pow (vector_sub z (Cx (real_of_num 1)))
                       2))
                      (at z) [182]
              proof
                let z be real^2;
                real_le (Re z) (real_of_num n)
                ==> real_le (real_of_num 2) (Re z)
                ==> Im z = (real_of_num 0)
                ==> ((\z.
                          vector_sub
                          (vector_sub
                           (clog (vector_sub z (Cx (real_of_num 1))))
                          (clog z))
                          (complex_div (clog z)
                          (vector_sub z (Cx (real_of_num 1))))) has_complex_derivative
                     complex_div (clog z)
                     (complex_pow (vector_sub z (Cx (real_of_num 1)))
                     2))
                    (at z) [183]
                proof
                  assume real_le (Re z) (real_of_num n) [184];
                  assume real_le (real_of_num 2) (Re z) [185];
                  assume Im z = (real_of_num 0) [186];
                  z = Cx (real_of_num 0) ==> F [187]
                  proof
                    assume z = Cx (real_of_num 0) [188];
                    ~real_le (real_of_num 2) (real_of_num 0) [189]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),8,10,170,181,186,184,188;
                    real_le (real_of_num 2) (Re z) ==> F [190]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [RE_CX]),8,10,170,181,186,184,188,189;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "&2 <= Re z")),8,10,170,181,186,185,184,188,190;
                  z = Cx (real_of_num 1) ==> F [191]
                  proof
                    assume z = Cx (real_of_num 1) [192];
                    ~real_le (real_of_num 2) (real_of_num 1) [193]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),8,10,170,181,186,184,192;
                    real_le (real_of_num 2) (Re z) ==> F [194]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [RE_CX]),8,10,170,181,186,184,192,193;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "&2 <= Re z")),8,10,170,181,186,185,184,192,194;
                  ~(z = Cx (real_of_num 0)) /\
                  ~(z = Cx (real_of_num 1)) [195]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),8,10,170,181,186,185,184,187,191;
                  ~(z = Cx (real_of_num 0)) /\
                  ~(z = Cx (real_of_num 1))
                  ==> ~(vector_sub z (Cx (real_of_num 1)) =
                        Cx (real_of_num 0)) /\
                      vector_sub
                      (vector_sub
                       (complex_inv
                       (vector_sub z (Cx (real_of_num 1))))
                      (complex_inv z))
                      (complex_div
                       (vector_sub
                        (complex_mul (complex_inv z)
                        (vector_sub z (Cx (real_of_num 1))))
                       (complex_mul (clog z) (Cx (real_of_num 1))))
                      (complex_pow (vector_sub z (Cx (real_of_num 1)))
                      2)) =
                      complex_div (clog z)
                      (complex_pow (vector_sub z (Cx (real_of_num 1)))
                      2) [196]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (CONV_TAC COMPLEX_FIELD),8,10,170,181,186,185,184;
                  ~(vector_sub z (Cx (real_of_num 1)) =
                    Cx (real_of_num 0)) /\
                  vector_sub
                  (vector_sub
                   (complex_inv (vector_sub z (Cx (real_of_num 1))))
                  (complex_inv z))
                  (complex_div
                   (vector_sub
                    (complex_mul (complex_inv z)
                    (vector_sub z (Cx (real_of_num 1))))
                   (complex_mul (clog z) (Cx (real_of_num 1))))
                  (complex_pow (vector_sub z (Cx (real_of_num 1))) 2)) =
                  complex_div (clog z)
                  (complex_pow (vector_sub z (Cx (real_of_num 1))) 2) [197]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(z = Cx(&0)) /\\ ~(z = Cx(&1))") MP_TAC),8,10,170,181,186,185,184,195,196;
                  (((Im (vector_sub z (Cx (real_of_num 1))) =
                     (real_of_num 0)
                     ==> real_lt (real_of_num 1) (Re z)) /\
                    real_lt (real_of_num 0) (Re z)) /\
                   ~(vector_sub z (Cx (real_of_num 1)) =
                     Cx (real_of_num 0))) /\
                  vector_sub
                  (vector_sub
                   (complex_inv (vector_sub z (Cx (real_of_num 1))))
                  (complex_inv z))
                  (complex_div
                   (vector_sub
                    (complex_mul (complex_inv z)
                    (vector_sub z (Cx (real_of_num 1))))
                   (complex_mul (clog z) (Cx (real_of_num 1))))
                  (complex_pow (vector_sub z (Cx (real_of_num 1))) 2)) =
                  complex_div (clog z)
                  (complex_pow (vector_sub z (Cx (real_of_num 1))) 2) [198]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_ARITH (parse_term "&2 <= x ==> &1 < x /\\ &0 < x")]),8,10,170,181,186,185,184,197;
                  (((Im (vector_sub z (Cx (real_of_num 1))) =
                     (real_of_num 0)
                     ==> real_lt (real_of_num 0)
                         (Re (vector_sub z (Cx (real_of_num 1))))) /\
                    (Im z = (real_of_num 0)
                     ==> real_lt (real_of_num 0) (Re z))) /\
                   ~(vector_sub z (Cx (real_of_num 1)) =
                     Cx (real_of_num 0))) /\
                  vector_sub
                  (vector_sub
                   (complex_inv (vector_sub z (Cx (real_of_num 1))))
                  (complex_inv z))
                  (complex_div
                   (vector_sub
                    (complex_mul (complex_inv z)
                    (vector_sub z (Cx (real_of_num 1))))
                   (complex_mul (clog z) (Cx (real_of_num 1))))
                  (complex_pow (vector_sub z (Cx (real_of_num 1))) 2)) =
                  complex_div (clog z)
                  (complex_pow (vector_sub z (Cx (real_of_num 1))) 2) [199]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [RE_SUB; RE_CX; REAL_SUB_LT]),8,10,170,181,186,185,184,198;
                  (((Im (vector_sub z (Cx (real_of_num 1))) =
                     (real_of_num 0)
                     ==> real_lt (real_of_num 0)
                         (Re (vector_sub z (Cx (real_of_num 1))))) /\
                    (Im z = (real_of_num 0)
                     ==> real_lt (real_of_num 0) (Re z))) /\
                   ~(vector_sub z (Cx (real_of_num 1)) =
                     Cx (real_of_num 0))) /\
                  vector_sub
                  (vector_sub
                   (complex_mul
                    (vector_sub (Cx (real_of_num 1))
                    (Cx (real_of_num 0)))
                   (complex_inv (vector_sub z (Cx (real_of_num 1)))))
                  (complex_mul (Cx (real_of_num 1)) (complex_inv z)))
                  (complex_div
                   (vector_sub
                    (complex_mul
                     (complex_mul (Cx (real_of_num 1)) (complex_inv z))
                    (vector_sub z (Cx (real_of_num 1))))
                   (complex_mul (clog z)
                   (vector_sub (Cx (real_of_num 1))
                   (Cx (real_of_num 0)))))
                  (complex_pow (vector_sub z (Cx (real_of_num 1))) 2)) =
                  complex_div (clog z)
                  (complex_pow (vector_sub z (Cx (real_of_num 1))) 2) [200]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [COMPLEX_SUB_RZERO; COMPLEX_MUL_LID]),8,10,170,181,186,185,184,199;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (COMPLEX_DIFF_TAC),8,10,170,181,186,185,184,200;
                real_le (Re z) (real_of_num 2)
                ==> real_le (real_of_num n) (Re z)
                ==> Im z = (real_of_num 0)
                ==> ((\z.
                          vector_sub
                          (vector_sub
                           (clog (vector_sub z (Cx (real_of_num 1))))
                          (clog z))
                          (complex_div (clog z)
                          (vector_sub z (Cx (real_of_num 1))))) has_complex_derivative
                     complex_div (clog z)
                     (complex_pow (vector_sub z (Cx (real_of_num 1)))
                     2))
                    (at z) [201]
                proof
                  assume real_le (Re z) (real_of_num 2) [202];
                  assume real_le (real_of_num n) (Re z) [203];
                  assume Im z = (real_of_num 0) [204];
                  real_le (Re z) (real_of_num 2)
                  ==> real_le (real_of_num n) (Re z)
                  ==> Im z = (real_of_num 0)
                  ==> real_le (real_of_num 3) (real_of_num n)
                  ==> real_le (real_of_num 2) (real_of_num n)
                  ==> ((\z.
                            vector_sub
                            (vector_sub
                             (clog (vector_sub z (Cx (real_of_num 1))))
                            (clog z))
                            (complex_div (clog z)
                            (vector_sub z (Cx (real_of_num 1))))) has_complex_derivative
                       complex_div (clog z)
                       (complex_pow (vector_sub z (Cx (real_of_num 1)))
                       2))
                      (at z) [205]
                  proof
                    assume real_le (Re z) (real_of_num 2) [206];
                    assume real_le (real_of_num n) (Re z) [207];
                    assume Im z = (real_of_num 0) [208];
                    assume real_le (real_of_num 3) (real_of_num n) [209];
                    assume real_le (real_of_num 2) (real_of_num n) [210];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),8,10,210,209,208,207,206;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [GSYM REAL_OF_NUM_LE])),8,10,170,181,204,203,202,205;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (STRIP_TAC),8,10,170,181,183,201;
              !x.
                  Im x = (real_of_num 0) /\
                  (real_le (real_of_num 2) (Re x) /\
                   real_le (Re x) (real_of_num n) \/
                   real_le (real_of_num n) (Re x) /\
                   real_le (Re x) (real_of_num 2))
                  ==> ((\z.
                            vector_sub
                            (vector_sub
                             (clog (vector_sub z (Cx (real_of_num 1))))
                            (clog z))
                            (complex_div (clog z)
                            (vector_sub z (Cx (real_of_num 1))))) has_complex_derivative
                       complex_div (clog x)
                       (complex_pow (vector_sub x (Cx (real_of_num 1)))
                       2))
                      (at x) [211]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:complex")),8,10,170,181,182;
              !x.
                  x IN
                  closed_segment
                  [Cx (real_of_num 2),Cx (real_of_num n)]
                  ==> ((\z.
                            vector_sub
                            (vector_sub
                             (clog (vector_sub z (Cx (real_of_num 1))))
                            (clog z))
                            (complex_div (clog z)
                            (vector_sub z (Cx (real_of_num 1))))) has_complex_derivative
                       complex_div (clog x)
                       (complex_pow (vector_sub x (Cx (real_of_num 1)))
                       2))
                      (at x) [212]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_SEGMENT_CX_GEN]),8,10,170,181,211;
              !y x.
                  real_le (real_of_num 2) x /\
                  real_le x y /\
                  real_le y (real_of_num n)
                  ==> real_le
                      (Re
                      (complex_div (clog (Cx y))
                      (complex_pow
                       (vector_sub (Cx y) (Cx (real_of_num 1)))
                      2)))
                      (Re
                      (complex_div (clog (Cx x))
                      (complex_pow
                       (vector_sub (Cx x) (Cx (real_of_num 1)))
                      2))) [213]
              proof
                let y x be real;
                real_le y (real_of_num n)
                ==> real_le x y
                ==> real_le (real_of_num 2) x
                ==> real_le
                    (Re
                    (complex_div (clog (Cx y))
                    (complex_pow
                     (vector_sub (Cx y) (Cx (real_of_num 1)))
                    2)))
                    (Re
                    (complex_div (clog (Cx x))
                    (complex_pow
                     (vector_sub (Cx x) (Cx (real_of_num 1)))
                    2))) [214]
                proof
                  assume real_le y (real_of_num n) [215];
                  assume real_le x y [216];
                  assume real_le (real_of_num 2) x [217];
                  !z.
                      Im z = (real_of_num 0) /\
                      (real_le x (Re z) /\ real_le (Re z) y \/
                       real_le y (Re z) /\ real_le (Re z) x)
                      ==> ((\z.
                                complex_div (clog z)
                                (complex_pow
                                 (vector_sub z (Cx (real_of_num 1)))
                                2)) has_complex_derivative
                           vector_sub
                           (complex_inv
                           (complex_mul z
                           (complex_pow
                            (vector_sub z (Cx (real_of_num 1)))
                           2)))
                           (complex_mul (Cx (real_of_num 2))
                           (complex_div (clog z)
                           (complex_pow
                            (vector_sub z (Cx (real_of_num 1)))
                           3))))
                          (at z) [218]
                  proof
                    let z be real^2;
                    real_le (Re z) y
                    ==> real_le x (Re z)
                    ==> Im z = (real_of_num 0)
                    ==> ((\z.
                              complex_div (clog z)
                              (complex_pow
                               (vector_sub z (Cx (real_of_num 1)))
                              2)) has_complex_derivative
                         vector_sub
                         (complex_inv
                         (complex_mul z
                         (complex_pow
                          (vector_sub z (Cx (real_of_num 1)))
                         2)))
                         (complex_mul (Cx (real_of_num 2))
                         (complex_div (clog z)
                         (complex_pow
                          (vector_sub z (Cx (real_of_num 1)))
                         3))))
                        (at z) [219]
                    proof
                      assume real_le (Re z) y [220];
                      assume real_le x (Re z) [221];
                      assume Im z = (real_of_num 0) [222];
                      Im z = (real_of_num 0)
                      ==> real_lt (real_of_num 0) (Re z) [223]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),8,10,170,181,217,216,215,222,221,220;
                      real_le (Re (Cx (real_of_num 0))) y
                      ==> real_le x (Re (Cx (real_of_num 0)))
                      ==> Im (Cx (real_of_num 0)) = (real_of_num 0)
                      ==> F [224]
                      proof
                        assume real_le (Re (Cx (real_of_num 0))) y [225];
                        assume real_le x (Re (Cx (real_of_num 0))) [226];
                        assume Im (Cx (real_of_num 0)) =
                               (real_of_num 0) [227];
                        ~(n = 0)
                        ==> s SUBSET 1..n
                        ==> 2 <= n
                        ==> 3 <= n
                        ==> real_le (real_of_num 2) x
                        ==> real_le x y
                        ==> real_le y (real_of_num n)
                        ==> real_le x (real_of_num 0)
                        ==> ~real_le (real_of_num 0) y [228]
                          from REAL_ARITH_TAC;
                        ~(n = 0)
                        ==> s SUBSET 1..n
                        ==> 2 <= n
                        ==> 3 <= n
                        ==> real_le (real_of_num 2) x
                        ==> real_le x y
                        ==> real_le y (real_of_num n)
                        ==> Im (Cx (real_of_num 0)) = (real_of_num 0)
                        ==> real_le x (Re (Cx (real_of_num 0)))
                        ==> real_le (Re (Cx (real_of_num 0))) y
                        ==> F [229]
                          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RE_CX; IM_CX]),228;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),8,10,170,181,217,216,215,227,226,225,229;
                      ~(z = Cx (real_of_num 0)) [230]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),8,10,170,181,217,216,215,222,221,220,224;
                      real_le (Re (Cx (real_of_num 1))) y
                      ==> real_le x (Re (Cx (real_of_num 1)))
                      ==> Im (Cx (real_of_num 1)) = (real_of_num 0)
                      ==> F [231]
                      proof
                        assume real_le (Re (Cx (real_of_num 1))) y [232];
                        assume real_le x (Re (Cx (real_of_num 1))) [233];
                        assume Im (Cx (real_of_num 1)) =
                               (real_of_num 0) [234];
                        ~(n = 0)
                        ==> s SUBSET 1..n
                        ==> 2 <= n
                        ==> 3 <= n
                        ==> real_le (real_of_num 2) x
                        ==> real_le x y
                        ==> real_le y (real_of_num n)
                        ==> real_le x (real_of_num 1)
                        ==> ~real_le (real_of_num 1) y [235]
                          from REAL_ARITH_TAC;
                        ~(n = 0)
                        ==> s SUBSET 1..n
                        ==> 2 <= n
                        ==> 3 <= n
                        ==> real_le (real_of_num 2) x
                        ==> real_le x y
                        ==> real_le y (real_of_num n)
                        ==> Im (Cx (real_of_num 1)) = (real_of_num 0)
                        ==> real_le x (Re (Cx (real_of_num 1)))
                        ==> real_le (Re (Cx (real_of_num 1))) y
                        ==> F [236]
                          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RE_CX; IM_CX]),235;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),8,10,170,181,217,216,215,234,233,232,236;
                      ~(z = Cx (real_of_num 1)) [237]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),8,10,170,181,217,216,215,222,221,220,231;
                      ~(z = Cx (real_of_num 0)) /\
                      ~(z = Cx (real_of_num 1)) [238]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,10,170,181,217,216,215,222,221,220,230,237;
                      ~(z = Cx (real_of_num 0)) /\
                      ~(z = Cx (real_of_num 1))
                      ==> ~(complex_pow
                            (vector_sub z (Cx (real_of_num 1)))
                            2 =
                            Cx (real_of_num 0)) /\
                          complex_div
                          (vector_sub
                           (complex_mul
                            (complex_mul (Cx (real_of_num 1))
                            (complex_inv z))
                           (complex_pow
                            (vector_sub z (Cx (real_of_num 1)))
                           2))
                          (complex_mul (clog z)
                          (complex_mul (Cx (real_of_num 2))
                          (complex_mul
                           (complex_pow
                            (vector_sub z (Cx (real_of_num 1)))
                           1)
                          (vector_sub (Cx (real_of_num 1))
                          (Cx (real_of_num 0)))))))
                          (complex_pow
                           (complex_pow
                            (vector_sub z (Cx (real_of_num 1)))
                           2)
                          2) =
                          vector_sub
                          (complex_inv
                          (complex_mul z
                          (complex_pow
                           (vector_sub z (Cx (real_of_num 1)))
                          2)))
                          (complex_mul (Cx (real_of_num 2))
                          (complex_div (clog z)
                          (complex_pow
                           (vector_sub z (Cx (real_of_num 1)))
                          3))) [239]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC COMPLEX_FIELD),8,10,170,181,217,216,215,222,221,220;
                      ~(complex_pow (vector_sub z (Cx (real_of_num 1)))
                        2 =
                        Cx (real_of_num 0)) /\
                      complex_div
                      (vector_sub
                       (complex_mul
                        (complex_mul (Cx (real_of_num 1))
                        (complex_inv z))
                       (complex_pow (vector_sub z (Cx (real_of_num 1)))
                       2))
                      (complex_mul (clog z)
                      (complex_mul (Cx (real_of_num 2))
                      (complex_mul
                       (complex_pow (vector_sub z (Cx (real_of_num 1)))
                       1)
                      (vector_sub (Cx (real_of_num 1))
                      (Cx (real_of_num 0)))))))
                      (complex_pow
                       (complex_pow (vector_sub z (Cx (real_of_num 1)))
                       2)
                      2) =
                      vector_sub
                      (complex_inv
                      (complex_mul z
                      (complex_pow (vector_sub z (Cx (real_of_num 1)))
                      2)))
                      (complex_mul (Cx (real_of_num 2))
                      (complex_div (clog z)
                      (complex_pow (vector_sub z (Cx (real_of_num 1)))
                      3))) [240]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(z = Cx(&0)) /\\ ~(z = Cx(&1))") MP_TAC),8,10,170,181,217,216,215,222,221,220,238,239;
                      ~(complex_pow (vector_sub z (Cx (real_of_num 1)))
                        2 =
                        Cx (real_of_num 0)) /\
                      complex_div
                      (vector_sub
                       (complex_mul
                        (complex_mul (Cx (real_of_num 1))
                        (complex_inv z))
                       (complex_pow (vector_sub z (Cx (real_of_num 1)))
                       2))
                      (complex_mul (clog z)
                      (complex_mul (Cx (real_of_num 2))
                      (complex_mul
                       (complex_pow (vector_sub z (Cx (real_of_num 1)))
                       (2 - 1))
                      (vector_sub (Cx (real_of_num 1))
                      (Cx (real_of_num 0)))))))
                      (complex_pow
                       (complex_pow (vector_sub z (Cx (real_of_num 1)))
                       2)
                      2) =
                      vector_sub
                      (complex_inv
                      (complex_mul z
                      (complex_pow (vector_sub z (Cx (real_of_num 1)))
                      2)))
                      (complex_mul (Cx (real_of_num 2))
                      (complex_div (clog z)
                      (complex_pow (vector_sub z (Cx (real_of_num 1)))
                      3))) [241]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC NUM_REDUCE_CONV),8,10,170,181,217,216,215,222,221,220,240;
                      (Im z = (real_of_num 0)
                       ==> real_lt (real_of_num 0) (Re z)) /\
                      ~(complex_pow (vector_sub z (Cx (real_of_num 1)))
                        2 =
                        Cx (real_of_num 0)) /\
                      complex_div
                      (vector_sub
                       (complex_mul
                        (complex_mul (Cx (real_of_num 1))
                        (complex_inv z))
                       (complex_pow (vector_sub z (Cx (real_of_num 1)))
                       2))
                      (complex_mul (clog z)
                      (complex_mul (Cx (real_of_num 2))
                      (complex_mul
                       (complex_pow (vector_sub z (Cx (real_of_num 1)))
                       (2 - 1))
                      (vector_sub (Cx (real_of_num 1))
                      (Cx (real_of_num 0)))))))
                      (complex_pow
                       (complex_pow (vector_sub z (Cx (real_of_num 1)))
                       2)
                      2) =
                      vector_sub
                      (complex_inv
                      (complex_mul z
                      (complex_pow (vector_sub z (Cx (real_of_num 1)))
                      2)))
                      (complex_mul (Cx (real_of_num 2))
                      (complex_div (clog z)
                      (complex_pow (vector_sub z (Cx (real_of_num 1)))
                      3))) [242]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,10,170,181,217,216,215,222,221,220,223,241;
                      ((Im z = (real_of_num 0)
                        ==> real_lt (real_of_num 0) (Re z)) /\
                       ~(complex_pow
                         (vector_sub z (Cx (real_of_num 1)))
                         2 =
                         Cx (real_of_num 0))) /\
                      complex_div
                      (vector_sub
                       (complex_mul
                        (complex_mul (Cx (real_of_num 1))
                        (complex_inv z))
                       (complex_pow (vector_sub z (Cx (real_of_num 1)))
                       2))
                      (complex_mul (clog z)
                      (complex_mul (Cx (real_of_num 2))
                      (complex_mul
                       (complex_pow (vector_sub z (Cx (real_of_num 1)))
                       (2 - 1))
                      (vector_sub (Cx (real_of_num 1))
                      (Cx (real_of_num 0)))))))
                      (complex_pow
                       (complex_pow (vector_sub z (Cx (real_of_num 1)))
                       2)
                      2) =
                      vector_sub
                      (complex_inv
                      (complex_mul z
                      (complex_pow (vector_sub z (Cx (real_of_num 1)))
                      2)))
                      (complex_mul (Cx (real_of_num 2))
                      (complex_div (clog z)
                      (complex_pow (vector_sub z (Cx (real_of_num 1)))
                      3))) [243]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM CONJ_ASSOC]),8,10,170,181,217,216,215,222,221,220,242;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (COMPLEX_DIFF_TAC),8,10,170,181,217,216,215,222,221,220,243;
                    real_le (Re z) x
                    ==> real_le y (Re z)
                    ==> real_lt y x
                    ==> Im z = (real_of_num 0)
                    ==> ((\z.
                              complex_div (clog z)
                              (complex_pow
                               (vector_sub z (Cx (real_of_num 1)))
                              2)) has_complex_derivative
                         vector_sub
                         (complex_inv
                         (complex_mul z
                         (complex_pow
                          (vector_sub z (Cx (real_of_num 1)))
                         2)))
                         (complex_mul (Cx (real_of_num 2))
                         (complex_div (clog z)
                         (complex_pow
                          (vector_sub z (Cx (real_of_num 1)))
                         3))))
                        (at z) [244]
                    proof
                      assume real_le (Re z) x [245];
                      assume real_le y (Re z) [246];
                      assume real_lt y x [247];
                      assume Im z = (real_of_num 0) [248];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),8,10,170,181,217,216,215,248,247,246,245;
                    Im z = (real_of_num 0) /\
                    (real_le x (Re z) /\ real_le (Re z) y \/
                     real_lt y x /\
                     real_le y (Re z) /\
                     real_le (Re z) x)
                    ==> ((\z.
                              complex_div (clog z)
                              (complex_pow
                               (vector_sub z (Cx (real_of_num 1)))
                              2)) has_complex_derivative
                         vector_sub
                         (complex_inv
                         (complex_mul z
                         (complex_pow
                          (vector_sub z (Cx (real_of_num 1)))
                         2)))
                         (complex_mul (Cx (real_of_num 2))
                         (complex_div (clog z)
                         (complex_pow
                          (vector_sub z (Cx (real_of_num 1)))
                         3))))
                        (at z) [249]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),8,10,170,181,217,216,215,219,244;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "a <= x /\\ x <= b \\/ b <= x /\\ x <= a <=>\n                         a <= x /\\ x <= b \\/ b < a /\\ b <= x /\\ x <= a")]),8,10,170,181,217,216,215,249;
                  !u.
                      Im u = (real_of_num 0) /\
                      (real_le x (Re u) /\ real_le (Re u) y \/
                       real_le y (Re u) /\ real_le (Re u) x)
                      ==> ((\z.
                                complex_div (clog z)
                                (complex_pow
                                 (vector_sub z (Cx (real_of_num 1)))
                                2)) has_complex_derivative
                           vector_sub
                           (complex_inv
                           (complex_mul u
                           (complex_pow
                            (vector_sub u (Cx (real_of_num 1)))
                           2)))
                           (complex_mul (Cx (real_of_num 2))
                           (complex_div (clog u)
                           (complex_pow
                            (vector_sub u (Cx (real_of_num 1)))
                           3))))
                          (at u) [250]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:complex")),8,10,170,181,217,216,215,218;
                  !u.
                      u IN closed_segment [Cx x,Cx y]
                      ==> ((\z.
                                complex_div (clog z)
                                (complex_pow
                                 (vector_sub z (Cx (real_of_num 1)))
                                2)) has_complex_derivative
                           vector_sub
                           (complex_inv
                           (complex_mul u
                           (complex_pow
                            (vector_sub u (Cx (real_of_num 1)))
                           2)))
                           (complex_mul (Cx (real_of_num 2))
                           (complex_div (clog u)
                           (complex_pow
                            (vector_sub u (Cx (real_of_num 1)))
                           3))))
                          (at u) [251]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_SEGMENT_CX_GEN]),8,10,170,181,217,216,215,250;
                  !w.
                      w IN closed_segment [Cx x,Cx y]
                      ==> real_le
                          (Re
                          (complex_mul
                           (vector_sub
                            (complex_inv
                            (complex_mul w
                            (complex_pow
                             (vector_sub w (Cx (real_of_num 1)))
                            2)))
                           (complex_mul (Cx (real_of_num 2))
                           (complex_div (clog w)
                           (complex_pow
                            (vector_sub w (Cx (real_of_num 1)))
                           3))))
                          (vector_sub (Cx y) (Cx x))))
                          (real_of_num 0) [252]
                  proof
                    let w be real^2;
                    assume (w IN closed_segment [Cx x,Cx y]) [253];
                    real w [254]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_SEGMENT; REAL_CX]),8,10,170,181,217,216,215,253;
                    real w
                    ==> real_le
                        (Re
                        (complex_inv
                        (complex_mul w
                        (complex_pow
                         (vector_sub w (Cx (real_of_num 1)))
                        2))))
                        (Re
                        (complex_mul (Cx (real_of_num 2))
                        (complex_div (clog w)
                        (complex_pow
                         (vector_sub w (Cx (real_of_num 1)))
                        3)))) [255]
                    proof
                      assume real w [256];
                      Cx (Re w) IN closed_segment [Cx x,Cx y]
                      ==> real_le
                          (Re
                          (complex_inv
                          (complex_mul (Cx (Re w))
                          (complex_pow
                           (vector_sub (Cx (Re w))
                           (Cx (real_of_num 1)))
                          2))))
                          (Re
                          (complex_mul (Cx (real_of_num 2))
                          (complex_div (clog (Cx (Re w)))
                          (complex_pow
                           (vector_sub (Cx (Re w))
                           (Cx (real_of_num 1)))
                          3)))) [257]
                      proof
                        assume (Cx (Re w) IN closed_segment [Cx x,Cx y]) [258];
                        !u.
                            Re w = u
                            ==> Cx u IN closed_segment [Cx x,Cx y]
                            ==> real_le
                                (Re
                                (complex_inv
                                (complex_mul (Cx u)
                                (complex_pow
                                 (vector_sub (Cx u)
                                 (Cx (real_of_num 1)))
                                2))))
                                (Re
                                (complex_mul (Cx (real_of_num 2))
                                (complex_div (clog (Cx u))
                                (complex_pow
                                 (vector_sub (Cx u)
                                 (Cx (real_of_num 1)))
                                3)))) [259]
                        proof
                          let u be real;
                          assume Re w = u [260];
                          assume (Cx u IN closed_segment [Cx x,Cx y]) [261];
                          real_le u y
                          ==> real_le x u
                          ==> real_le
                              (Re
                              (complex_inv
                              (complex_mul (Cx u)
                              (complex_pow
                               (vector_sub (Cx u) (Cx (real_of_num 1)))
                              2))))
                              (Re
                              (complex_mul (Cx (real_of_num 2))
                              (complex_div (clog (Cx u))
                              (complex_pow
                               (vector_sub (Cx u) (Cx (real_of_num 1)))
                              3)))) [262]
                          proof
                            assume real_le u y [263];
                            assume real_le x u [264];
                            real_lt (real_of_num 0) u /\
                            real_lt (real_of_num 1) u /\
                            real_le (real_of_num 2) u [265]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),8,10,170,181,217,216,215,260,264,263;
                            real_le (real_of_num 2) u
                            ==> real_lt (real_of_num 1) u
                            ==> real_lt (real_of_num 0) u
                            ==> real_le
                                (Re
                                (complex_inv
                                (complex_mul (Cx u)
                                (complex_pow
                                 (vector_sub (Cx u)
                                 (Cx (real_of_num 1)))
                                2))))
                                (Re
                                (complex_mul (Cx (real_of_num 2))
                                (complex_div (clog (Cx u))
                                (complex_pow
                                 (vector_sub (Cx u)
                                 (Cx (real_of_num 1)))
                                3)))) [266]
                            proof
                              assume real_le (real_of_num 2) u [267];
                              assume real_lt (real_of_num 1) u [268];
                              assume real_lt (real_of_num 0) u [269];
                              real_le (real_sub u (real_of_num 1))
                              (real_mul (real_of_num 1) u) [270]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),8,10,170,181,217,216,215,260,264,263,269,268,267;
                              real_lt (real_of_num 0) (real_of_num 2) /\
                              real_le (real_of_num 2) u [271]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),8,10,170,181,217,216,215,260,264,263,269,268,267;
                              real_le (log (real_of_num 2)) (log u) [272]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LOG_MONO_LE_IMP),8,10,170,181,217,216,215,260,264,263,269,268,267,271;
                              real_le
                              (real_div (real_of_num 1)
                              (real_of_num 2))
                              (log (real_of_num 2)) /\
                              real_le (log (real_of_num 2)) (log u) [273]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LOG_2_BOUNDS]),8,10,170,181,217,216,215,260,264,263,269,268,267,272;
                              ?y.
                                  real_le
                                  (real_div (real_of_num 1)
                                  (real_of_num 2))
                                  y /\
                                  real_le y (log u) [274]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "log(&2)")),8,10,170,181,217,216,215,260,264,263,269,268,267,273;
                              real_le
                              (real_div (real_of_num 1)
                              (real_of_num 2))
                              (log u) [275]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),8,10,170,181,217,216,215,260,264,263,269,268,267,274;
                              real_le (real_sub u (real_of_num 1))
                              (real_mul (real_of_num 1) u) /\
                              real_le
                              (real_div (real_of_num 1)
                              (real_of_num 2))
                              (log u) [276]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,10,170,181,217,216,215,260,264,263,269,268,267,270,275;
                              real_le
                              (real_mul (real_sub u (real_of_num 1))
                              (real_inv u))
                              (real_of_num 1) /\
                              real_le
                              (real_div (real_of_num 1)
                              (real_of_num 2))
                              (log u) [277]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM real_div; REAL_LE_LDIV_EQ]),8,10,170,181,217,216,215,260,264,263,269,268,267,276;
                              real_le
                              (real_mul (real_inv u)
                              (real_sub u (real_of_num 1)))
                              (real_mul (real_of_num 2) (log u)) [278]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "a * b <= &1 /\\ &1 / &2 <= c ==> b * a <= &2 * c"))),8,10,170,181,217,216,215,260,264,263,269,268,267,277;
                              real_le (real_inv u)
                              (real_mul
                               (real_mul (real_of_num 2) (log u))
                              (real_inv (real_sub u (real_of_num 1)))) [279]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM real_div; REAL_LE_RDIV_EQ; REAL_SUB_LT]),8,10,170,181,217,216,215,260,264,263,269,268,267,278;
                              real_le
                              (real_mul
                               (real_mul (real_inv u)
                               (real_inv (real_sub u (real_of_num 1))))
                              (real_inv (real_sub u (real_of_num 1))))
                              (real_mul
                               (real_mul
                                (real_mul
                                 (real_mul (real_of_num 2) (log u))
                                (real_inv (real_sub u (real_of_num 1))))
                               (real_inv (real_sub u (real_of_num 1))))
                              (real_inv (real_sub u (real_of_num 1)))) [280]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_RMUL_EQ; REAL_LT_INV_EQ; REAL_SUB_LT]),8,10,170,181,217,216,215,260,264,263,269,268,267,279;
                              real_le
                              (real_inv
                              (real_mul u
                              (real_pow (real_sub u (real_of_num 1)) 2)))
                              (real_mul (real_of_num 2)
                              (real_div (log u)
                              (real_pow (real_sub u (real_of_num 1)) 3))) [281]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_POW_2;
  real_div;
  REAL_INV_MUL;
  REAL_MUL_ASSOC;
  REAL_RING (parse_term "(x:real) pow 3 = x * x pow 2")]),8,10,170,181,217,216,215,260,264,263,269,268,267,280;
                            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [GSYM CX_LOG;
  GSYM CX_SUB;
  GSYM CX_POW;
  GSYM CX_DIV;
  GSYM CX_MUL;
  GSYM CX_INV;
  RE_CX]),8,10,170,181,217,216,215,260,264,263,269,268,267,281;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&0 < u /\\ &1 < u /\\ &2 <= u") STRIP_ASSUME_TAC),8,10,170,181,217,216,215,260,264,263,265,266;
                          real_le x u /\ real_le u y
                          ==> real_le
                              (Re
                              (complex_inv
                              (complex_mul (Cx u)
                              (complex_pow
                               (vector_sub (Cx u) (Cx (real_of_num 1)))
                              2))))
                              (Re
                              (complex_mul (Cx (real_of_num 2))
                              (complex_div (clog (Cx u))
                              (complex_pow
                               (vector_sub (Cx u) (Cx (real_of_num 1)))
                              3)))) [282]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),8,10,170,181,217,216,215,260,262;
                          real_le x u /\ real_le u y \/
                          real_le y u /\ real_le u x
                          ==> real_le
                              (Re
                              (complex_inv
                              (complex_mul (Cx u)
                              (complex_pow
                               (vector_sub (Cx u) (Cx (real_of_num 1)))
                              2))))
                              (Re
                              (complex_mul (Cx (real_of_num 2))
                              (complex_div (clog (Cx u))
                              (complex_pow
                               (vector_sub (Cx u) (Cx (real_of_num 1)))
                              3)))) [283]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_ARITH
     (parse_term
        "x <= y\n      ==> (x <= u /\\ u <= y \\/ y <= u /\\ u <= x <=> x <= u /\\ u <= y)")]),8,10,170,181,217,216,215,260,282;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [IN_SEGMENT_CX]))),8,10,170,181,217,216,215,261,260,283;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "u = Re w")),8,10,170,181,217,216,215,258,259;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) ((o) SUBST_ALL_TAC SYM) (GEN_REWRITE_RULE I [REAL]))),8,10,170,181,217,216,215,253,256,257;
                    real_le
                    (Re
                    (complex_inv
                    (complex_mul w
                    (complex_pow (vector_sub w (Cx (real_of_num 1))) 2))))
                    (Re
                    (complex_mul (Cx (real_of_num 2))
                    (complex_div (clog w)
                    (complex_pow (vector_sub w (Cx (real_of_num 1))) 3)))) [284]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "real w") ASSUME_TAC),8,10,170,181,217,216,215,253,254,255;
                    real_le (real_of_num 0)
                    (real_neg
                    (Re
                    (vector_sub
                     (complex_inv
                     (complex_mul w
                     (complex_pow (vector_sub w (Cx (real_of_num 1)))
                     2)))
                    (complex_mul (Cx (real_of_num 2))
                    (complex_div (clog w)
                    (complex_pow (vector_sub w (Cx (real_of_num 1))) 3)))))) [285]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RE_SUB; REAL_NEG_SUB; REAL_SUB_LE]),8,10,170,181,217,216,215,253,284;
                    real_le (real_of_num 0)
                    (real_neg
                    (Re
                    (vector_sub
                     (complex_inv
                     (complex_mul w
                     (complex_pow (vector_sub w (Cx (real_of_num 1)))
                     2)))
                    (complex_mul (Cx (real_of_num 2))
                    (complex_div (clog w)
                    (complex_pow (vector_sub w (Cx (real_of_num 1))) 3)))))) /\
                    real_le (real_of_num 0) (real_sub y x) [286]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_SUB_LE]),8,10,170,181,217,216,215,253,285;
                    real_le (real_of_num 0)
                    (real_mul
                     (real_neg
                     (Re
                     (vector_sub
                      (complex_inv
                      (complex_mul w
                      (complex_pow (vector_sub w (Cx (real_of_num 1)))
                      2)))
                     (complex_mul (Cx (real_of_num 2))
                     (complex_div (clog w)
                     (complex_pow (vector_sub w (Cx (real_of_num 1)))
                     3))))))
                    (real_sub y x)) [287]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL),8,10,170,181,217,216,215,253,286;
                    real_le
                    (real_mul
                     (Re
                     (vector_sub
                      (complex_inv
                      (complex_mul w
                      (complex_pow (vector_sub w (Cx (real_of_num 1)))
                      2)))
                     (complex_mul (Cx (real_of_num 2))
                     (complex_div (clog w)
                     (complex_pow (vector_sub w (Cx (real_of_num 1)))
                     3)))))
                    (real_sub y x))
                    (real_of_num 0) [288]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH (parse_term "a * (y - x) <= &0 <=> &0 <= --a * (y - x)")]),8,10,170,181,217,216,215,253,287;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM CX_SUB; RE_MUL_CX]),8,10,170,181,217,216,215,253,288;
                  (?u.
                       u IN closed_segment [Cx x,Cx y] /\
                       real_sub
                       (Re
                       (complex_div (clog (Cx y))
                       (complex_pow
                        (vector_sub (Cx y) (Cx (real_of_num 1)))
                       2)))
                       (Re
                       (complex_div (clog (Cx x))
                       (complex_pow
                        (vector_sub (Cx x) (Cx (real_of_num 1)))
                       2))) =
                       Re
                       (complex_mul
                        (vector_sub
                         (complex_inv
                         (complex_mul u
                         (complex_pow
                          (vector_sub u (Cx (real_of_num 1)))
                         2)))
                        (complex_mul (Cx (real_of_num 2))
                        (complex_div (clog u)
                        (complex_pow
                         (vector_sub u (Cx (real_of_num 1)))
                        3))))
                       (vector_sub (Cx y) (Cx x))))
                  ==> real_le
                      (real_sub
                       (Re
                       (complex_div (clog (Cx y))
                       (complex_pow
                        (vector_sub (Cx y) (Cx (real_of_num 1)))
                       2)))
                      (Re
                      (complex_div (clog (Cx x))
                      (complex_pow
                       (vector_sub (Cx x) (Cx (real_of_num 1)))
                      2))))
                      (real_of_num 0) [289]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "w:complex")
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))),8,10,170,181,217,216,215,252;
                  (?u.
                       u IN closed_segment [Cx x,Cx y] /\
                       real_sub
                       (Re
                       (complex_div (clog (Cx y))
                       (complex_pow
                        (vector_sub (Cx y) (Cx (real_of_num 1)))
                       2)))
                       (Re
                       (complex_div (clog (Cx x))
                       (complex_pow
                        (vector_sub (Cx x) (Cx (real_of_num 1)))
                       2))) =
                       Re
                       (complex_mul
                        (vector_sub
                         (complex_inv
                         (complex_mul u
                         (complex_pow
                          (vector_sub u (Cx (real_of_num 1)))
                         2)))
                        (complex_mul (Cx (real_of_num 2))
                        (complex_div (clog u)
                        (complex_pow
                         (vector_sub u (Cx (real_of_num 1)))
                        3))))
                       (vector_sub (Cx y) (Cx x))))
                  ==> real_le
                      (Re
                      (complex_div (clog (Cx y))
                      (complex_pow
                       (vector_sub (Cx y) (Cx (real_of_num 1)))
                      2)))
                      (Re
                      (complex_div (clog (Cx x))
                      (complex_pow
                       (vector_sub (Cx x) (Cx (real_of_num 1)))
                      2))) [290]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [REAL_ARITH (parse_term "x <= y <=> x - y <= &0")]),8,10,170,181,217,216,215,289;
                  ((!u.
                        u IN closed_segment [Cx x,Cx y]
                        ==> ((\z.
                                  complex_div (clog z)
                                  (complex_pow
                                   (vector_sub z (Cx (real_of_num 1)))
                                  2)) has_complex_derivative
                             vector_sub
                             (complex_inv
                             (complex_mul u
                             (complex_pow
                              (vector_sub u (Cx (real_of_num 1)))
                             2)))
                             (complex_mul (Cx (real_of_num 2))
                             (complex_div (clog u)
                             (complex_pow
                              (vector_sub u (Cx (real_of_num 1)))
                             3))))
                            (at u))
                   ==> (?u.
                            u IN closed_segment [Cx x,Cx y] /\
                            real_sub
                            (Re
                            (complex_div (clog (Cx y))
                            (complex_pow
                             (vector_sub (Cx y) (Cx (real_of_num 1)))
                            2)))
                            (Re
                            (complex_div (clog (Cx x))
                            (complex_pow
                             (vector_sub (Cx x) (Cx (real_of_num 1)))
                            2))) =
                            Re
                            (complex_mul
                             (vector_sub
                              (complex_inv
                              (complex_mul u
                              (complex_pow
                               (vector_sub u (Cx (real_of_num 1)))
                              2)))
                             (complex_mul (Cx (real_of_num 2))
                             (complex_div (clog u)
                             (complex_pow
                              (vector_sub u (Cx (real_of_num 1)))
                             3))))
                            (vector_sub (Cx y) (Cx x)))))
                  ==> real_le
                      (Re
                      (complex_div (clog (Cx y))
                      (complex_pow
                       (vector_sub (Cx y) (Cx (real_of_num 1)))
                      2)))
                      (Re
                      (complex_div (clog (Cx x))
                      (complex_pow
                       (vector_sub (Cx x) (Cx (real_of_num 1)))
                      2))) [291]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),8,10,170,181,217,216,215,251,290;
                  ((!u.
                        u IN closed_segment [Cx x,Cx y]
                        ==> ((\z.
                                  complex_div (clog z)
                                  (complex_pow
                                   (vector_sub z (Cx (real_of_num 1)))
                                  2)) has_complex_derivative
                             (\z.
                                  vector_sub
                                  (complex_inv
                                  (complex_mul z
                                  (complex_pow
                                   (vector_sub z (Cx (real_of_num 1)))
                                  2)))
                                  (complex_mul (Cx (real_of_num 2))
                                  (complex_div (clog z)
                                  (complex_pow
                                   (vector_sub z (Cx (real_of_num 1)))
                                  3))))
                             u)
                            (at u))
                   ==> (?u.
                            u IN closed_segment [Cx x,Cx y] /\
                            real_sub
                            (Re
                            ((\z.
                                  complex_div (clog z)
                                  (complex_pow
                                   (vector_sub z (Cx (real_of_num 1)))
                                  2))
                            (Cx y)))
                            (Re
                            ((\z.
                                  complex_div (clog z)
                                  (complex_pow
                                   (vector_sub z (Cx (real_of_num 1)))
                                  2))
                            (Cx x))) =
                            Re
                            (complex_mul
                             ((\z.
                                   vector_sub
                                   (complex_inv
                                   (complex_mul z
                                   (complex_pow
                                    (vector_sub z (Cx (real_of_num 1)))
                                   2)))
                                   (complex_mul (Cx (real_of_num 2))
                                   (complex_div (clog z)
                                   (complex_pow
                                    (vector_sub z (Cx (real_of_num 1)))
                                   3))))
                             u)
                            (vector_sub (Cx y) (Cx x)))))
                  ==> real_le
                      (Re
                      (complex_div (clog (Cx y))
                      (complex_pow
                       (vector_sub (Cx y) (Cx (real_of_num 1)))
                      2)))
                      (Re
                      (complex_div (clog (Cx x))
                      (complex_pow
                       (vector_sub (Cx x) (Cx (real_of_num 1)))
                      2))) [292]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),8,10,170,181,217,216,215,291;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "\\z. clog(z) / (z - Cx(&1)) pow 2";
     parse_term
       "\\z. inv(z * (z - Cx(&1)) pow 2) -\n                       Cx(&2) * clog(z) / (z - Cx(&1)) pow 3";
     parse_term "Cx(x)";
     parse_term "Cx(y)"] COMPLEX_MVT_LINE)),8,10,170,181,217,216,215,292;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),8,10,170,181,214;
              !x y.
                  real_le (real_of_num 2) x /\
                  real_le x y /\
                  real_le y (real_of_num n)
                  ==> real_le
                      (Re
                      (complex_div (clog (Cx y))
                      (complex_pow
                       (vector_sub (Cx y) (Cx (real_of_num 1)))
                      2)))
                      (Re
                      (complex_div (clog (Cx x))
                      (complex_pow
                       (vector_sub (Cx x) (Cx (real_of_num 1)))
                      2))) [293]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:real"; parse_term "y:real"]),8,10,170,181,213;
              (!x.
                   x IN
                   closed_segment
                   [Cx (real_of_num 2),Cx (real_of_num n)]
                   ==> ((\z.
                             vector_sub
                             (vector_sub
                              (clog
                              (vector_sub z (Cx (real_of_num 1))))
                             (clog z))
                             (complex_div (clog z)
                             (vector_sub z (Cx (real_of_num 1))))) has_complex_derivative
                        complex_div (clog x)
                        (complex_pow
                         (vector_sub x (Cx (real_of_num 1)))
                        2))
                       (at x)) /\
              (!x y.
                   real_le (real_of_num 2) x /\
                   real_le x y /\
                   real_le y (real_of_num n)
                   ==> real_le
                       (Re
                       (complex_div (clog (Cx y))
                       (complex_pow
                        (vector_sub (Cx y) (Cx (real_of_num 1)))
                       2)))
                       (Re
                       (complex_div (clog (Cx x))
                       (complex_pow
                        (vector_sub (Cx x) (Cx (real_of_num 1)))
                       2)))) [294]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),8,10,170,181,212,293;
              !i.
                  3 <= i /\ i <= n
                  ==> (\k.
                           Re
                           (complex_div (clog (Cx (real_of_num k)))
                           (complex_pow
                            (vector_sub (Cx (real_of_num k))
                            (Cx (real_of_num 1)))
                           2)))
                      i =
                      (\m.
                           real_div (log (real_of_num m))
                           (real_pow
                            (real_sub (real_of_num m) (real_of_num 1))
                           2))
                      i [295] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC
  [GSYM CX_SUB;
  GSYM CX_LOG;
  GSYM CX_DIV;
  REAL_SUB_LT;
  ARITH;
  RE_CX;
  REAL_OF_NUM_LT;
  ARITH_RULE (parse_term "3 <= n ==> 0 < n /\\ 1 < n");
  GSYM CX_POW])),8,10,170,181;
              sum (3..n)
              (\k.
                   Re
                   (complex_div (clog (Cx (real_of_num k)))
                   (complex_pow
                    (vector_sub (Cx (real_of_num k))
                    (Cx (real_of_num 1)))
                   2))) =
              sum (3..n)
              (\m.
                   real_div (log (real_of_num m))
                   (real_pow (real_sub (real_of_num m) (real_of_num 1))
                   2)) [296]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_EQ_NUMSEG),8,10,170,181,295;
              real_le (log (real_sub (real_of_num n) (real_of_num 1)))
              (log (real_of_num n)) /\
              real_le (real_of_num 0)
              (real_div (log (real_of_num n))
              (real_sub (real_of_num n) (real_of_num 1))) [297] by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC
  [REAL_LE_DIV;
  REAL_SUB_LE;
  LOG_POS;
  REAL_OF_NUM_LE;
  REAL_OF_NUM_LT;
  LOG_MONO_LE_IMP;
  REAL_ARITH (parse_term "x - &1 <= x");
  REAL_SUB_LT;
  LE_0;
  ARITH_RULE (parse_term "3 <= n ==> 1 <= n /\\ 1 < n")]),8,10,170,181;
              real_le (log (real_sub (real_of_num n) (real_of_num 1)))
              (log (real_of_num n)) /\
              real_le
              (real_neg
              (real_div (log (real_of_num n))
              (real_sub (real_of_num n) (real_of_num 1))))
              (real_sub (real_of_num 2) (real_of_num 2)) [298]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_SUB_REFL; REAL_ARITH (parse_term "--x <= &0 <=> &0 <= x")]),8,10,170,181,297;
              real_le
              (real_sub
               (real_sub
                (log (real_sub (real_of_num n) (real_of_num 1)))
               (log (real_of_num n)))
              (real_div (log (real_of_num n))
              (real_sub (real_of_num n) (real_of_num 1))))
              (real_sub (real_of_num 2) (real_of_num 2)) [299]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "a <= b /\\ --c <= e ==> a - b - c <= e"))),8,10,170,181,298;
              real_le
              (real_sub
               (real_sub
                (log (real_sub (real_of_num n) (real_of_num 1)))
               (log (real_of_num n)))
              (real_div (log (real_of_num n))
              (real_sub (real_of_num n) (real_of_num 1))))
              (real_sub (real_of_num 2) (real_of_num 2)) /\
              real_le (log (real_of_num 2)) (real_of_num 1) [300]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LOG_2_BOUNDS]),8,10,170,181,299;
              real_le
              (real_add
               (real_sub
                (real_sub
                 (log (real_sub (real_of_num n) (real_of_num 1)))
                (log (real_of_num n)))
               (real_div (log (real_of_num n))
               (real_sub (real_of_num n) (real_of_num 1))))
              (real_mul (real_of_num 2) (log (real_of_num 2))))
              (real_of_num 2) [301]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "a <= e - &2 /\\ x <= &1 ==> a + &2 * x <= e"))),8,10,170,181,300;
              real_le
              (real_sub
               (real_sub
                (real_sub
                 (log (real_sub (real_of_num n) (real_of_num 1)))
                (log (real_of_num n)))
               (real_div (log (real_of_num n))
               (real_sub (real_of_num n) (real_of_num 1))))
              (real_sub
               (real_sub (log (real_of_num 1)) (log (real_of_num 2)))
              (real_div (log (real_of_num 2)) (real_of_num 1))))
              (real_of_num 2) [302]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [LOG_1; REAL_ARITH (parse_term "a - (&0 - x - x / &1) = a + &2 * x")]),8,10,170,181,301;
              real_le
              (real_sub
               (real_sub
                (real_sub
                 (log (real_sub (real_of_num n) (real_of_num 1)))
                (log (real_of_num n)))
               (real_div (log (real_of_num n))
               (real_sub (real_of_num n) (real_of_num 1))))
              (real_sub
               (real_sub
                (log (real_sub (real_of_num 2) (real_of_num 1)))
               (log (real_of_num 2)))
              (real_div (log (real_of_num 2))
              (real_sub (real_of_num 2) (real_of_num 1)))))
              (real_of_num 2) [303]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),8,10,170,181,302;
              real_le
              (Re
              (vector_sub
               (vector_sub
                (vector_sub
                 (clog
                 (vector_sub (Cx (real_of_num n)) (Cx (real_of_num 1))))
                (clog (Cx (real_of_num n))))
               (complex_div (clog (Cx (real_of_num n)))
               (vector_sub (Cx (real_of_num n)) (Cx (real_of_num 1)))))
              (vector_sub
               (vector_sub
                (clog
                (vector_sub (Cx (real_of_num 2)) (Cx (real_of_num 1))))
               (clog (Cx (real_of_num 2))))
              (complex_div (clog (Cx (real_of_num 2)))
              (vector_sub (Cx (real_of_num 2)) (Cx (real_of_num 1)))))))
              (real_of_num 2) [304] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [GSYM CX_SUB;
  GSYM CX_LOG;
  GSYM CX_DIV;
  REAL_SUB_LT;
  ARITH;
  RE_CX;
  REAL_OF_NUM_LT;
  ARITH_RULE (parse_term "3 <= n ==> 0 < n /\\ 1 < n");
  GSYM CX_POW]),8,10,170,181,303;
              sum (3..n)
              (\k.
                   Re
                   (complex_div (clog (Cx (real_of_num k)))
                   (complex_pow
                    (vector_sub (Cx (real_of_num k))
                    (Cx (real_of_num 1)))
                   2))) =
              sum (3..n)
              (\m.
                   real_div (log (real_of_num m))
                   (real_pow (real_sub (real_of_num m) (real_of_num 1))
                   2)) /\
              real_le
              (Re
              (vector_sub
               (vector_sub
                (vector_sub
                 (clog
                 (vector_sub (Cx (real_of_num n)) (Cx (real_of_num 1))))
                (clog (Cx (real_of_num n))))
               (complex_div (clog (Cx (real_of_num n)))
               (vector_sub (Cx (real_of_num n)) (Cx (real_of_num 1)))))
              (vector_sub
               (vector_sub
                (clog
                (vector_sub (Cx (real_of_num 2)) (Cx (real_of_num 1))))
               (clog (Cx (real_of_num 2))))
              (complex_div (clog (Cx (real_of_num 2)))
              (vector_sub (Cx (real_of_num 2)) (Cx (real_of_num 1)))))))
              (real_of_num 2) [305]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),8,10,170,181,296,304;
              real_le
              (sum (3..n)
              (\k.
                   Re
                   (complex_div (clog (Cx (real_of_num k)))
                   (complex_pow
                    (vector_sub (Cx (real_of_num k))
                    (Cx (real_of_num 1)))
                   2))))
              (Re
              (vector_sub
               (vector_sub
                (vector_sub
                 (clog
                 (vector_sub (Cx (real_of_num n)) (Cx (real_of_num 1))))
                (clog (Cx (real_of_num n))))
               (complex_div (clog (Cx (real_of_num n)))
               (vector_sub (Cx (real_of_num n)) (Cx (real_of_num 1)))))
              (vector_sub
               (vector_sub
                (clog
                (vector_sub (Cx (real_of_num 2)) (Cx (real_of_num 1))))
               (clog (Cx (real_of_num 2))))
              (complex_div (clog (Cx (real_of_num 2)))
              (vector_sub (Cx (real_of_num 2)) (Cx (real_of_num 1)))))))
              ==> real_le
                  (sum (3..n)
                  (\m.
                       real_div (log (real_of_num m))
                       (real_pow
                        (real_sub (real_of_num m) (real_of_num 1))
                       2)))
                  (real_of_num 2) [306]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "x = y /\\ a <= b ==> x <= a ==> y <= b"))),8,10,170,181,305;
              ((!x.
                    x IN
                    closed_segment
                    [Cx (real_of_num 2),Cx (real_of_num n)]
                    ==> ((\z.
                              vector_sub
                              (vector_sub
                               (clog
                               (vector_sub z (Cx (real_of_num 1))))
                              (clog z))
                              (complex_div (clog z)
                              (vector_sub z (Cx (real_of_num 1))))) has_complex_derivative
                         complex_div (clog x)
                         (complex_pow
                          (vector_sub x (Cx (real_of_num 1)))
                         2))
                        (at x)) /\
               (!x y.
                    real_le (real_of_num 2) x /\
                    real_le x y /\
                    real_le y (real_of_num n)
                    ==> real_le
                        (Re
                        (complex_div (clog (Cx y))
                        (complex_pow
                         (vector_sub (Cx y) (Cx (real_of_num 1)))
                        2)))
                        (Re
                        (complex_div (clog (Cx x))
                        (complex_pow
                         (vector_sub (Cx x) (Cx (real_of_num 1)))
                        2))))
               ==> real_le
                   (sum (3..n)
                   (\k.
                        Re
                        (complex_div (clog (Cx (real_of_num k)))
                        (complex_pow
                         (vector_sub (Cx (real_of_num k))
                         (Cx (real_of_num 1)))
                        2))))
                   (Re
                   (vector_sub
                    (vector_sub
                     (vector_sub
                      (clog
                      (vector_sub (Cx (real_of_num n))
                      (Cx (real_of_num 1))))
                     (clog (Cx (real_of_num n))))
                    (complex_div (clog (Cx (real_of_num n)))
                    (vector_sub (Cx (real_of_num n))
                    (Cx (real_of_num 1)))))
                   (vector_sub
                    (vector_sub
                     (clog
                     (vector_sub (Cx (real_of_num 2))
                     (Cx (real_of_num 1))))
                    (clog (Cx (real_of_num 2))))
                   (complex_div (clog (Cx (real_of_num 2)))
                   (vector_sub (Cx (real_of_num 2))
                   (Cx (real_of_num 1))))))))
              ==> real_le
                  (sum (3..n)
                  (\m.
                       real_div (log (real_of_num m))
                       (real_pow
                        (real_sub (real_of_num m) (real_of_num 1))
                       2)))
                  (real_of_num 2) [307]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ANTS_TAC),8,10,170,181,294,306;
              ((!x.
                    x IN
                    closed_segment
                    [Cx (real_sub (real_of_num 3) (real_of_num 1)),
                     Cx (real_of_num n)]
                    ==> ((\z.
                              vector_sub
                              (vector_sub
                               (clog
                               (vector_sub z (Cx (real_of_num 1))))
                              (clog z))
                              (complex_div (clog z)
                              (vector_sub z (Cx (real_of_num 1))))) has_complex_derivative
                         complex_div (clog x)
                         (complex_pow
                          (vector_sub x (Cx (real_of_num 1)))
                         2))
                        (at x)) /\
               (!x y.
                    real_le (real_sub (real_of_num 3) (real_of_num 1))
                    x /\
                    real_le x y /\
                    real_le y (real_of_num n)
                    ==> real_le
                        (Re
                        (complex_div (clog (Cx y))
                        (complex_pow
                         (vector_sub (Cx y) (Cx (real_of_num 1)))
                        2)))
                        (Re
                        (complex_div (clog (Cx x))
                        (complex_pow
                         (vector_sub (Cx x) (Cx (real_of_num 1)))
                        2))))
               ==> real_le
                   (sum (3..n)
                   (\k.
                        Re
                        (complex_div (clog (Cx (real_of_num k)))
                        (complex_pow
                         (vector_sub (Cx (real_of_num k))
                         (Cx (real_of_num 1)))
                        2))))
                   (Re
                   (vector_sub
                    (vector_sub
                     (vector_sub
                      (clog
                      (vector_sub (Cx (real_of_num n))
                      (Cx (real_of_num 1))))
                     (clog (Cx (real_of_num n))))
                    (complex_div (clog (Cx (real_of_num n)))
                    (vector_sub (Cx (real_of_num n))
                    (Cx (real_of_num 1)))))
                   (vector_sub
                    (vector_sub
                     (clog
                     (vector_sub
                      (Cx (real_sub (real_of_num 3) (real_of_num 1)))
                     (Cx (real_of_num 1))))
                    (clog
                    (Cx (real_sub (real_of_num 3) (real_of_num 1)))))
                   (complex_div
                    (clog
                    (Cx (real_sub (real_of_num 3) (real_of_num 1))))
                   (vector_sub
                    (Cx (real_sub (real_of_num 3) (real_of_num 1)))
                   (Cx (real_of_num 1))))))))
              ==> real_le
                  (sum (3..n)
                  (\m.
                       real_div (log (real_of_num m))
                       (real_pow
                        (real_sub (real_of_num m) (real_of_num 1))
                       2)))
                  (real_of_num 2) [308]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),8,10,170,181,307;
              (3 <= n /\
               (!x.
                    x IN
                    closed_segment
                    [Cx (real_sub (real_of_num 3) (real_of_num 1)),
                     Cx (real_of_num n)]
                    ==> ((\z.
                              vector_sub
                              (vector_sub
                               (clog
                               (vector_sub z (Cx (real_of_num 1))))
                              (clog z))
                              (complex_div (clog z)
                              (vector_sub z (Cx (real_of_num 1))))) has_complex_derivative
                         (\z.
                              complex_div (clog z)
                              (complex_pow
                               (vector_sub z (Cx (real_of_num 1)))
                              2))
                         x)
                        (at x)) /\
               (!x y.
                    real_le (real_sub (real_of_num 3) (real_of_num 1))
                    x /\
                    real_le x y /\
                    real_le y (real_of_num n)
                    ==> real_le
                        (Re
                        ((\z.
                              complex_div (clog z)
                              (complex_pow
                               (vector_sub z (Cx (real_of_num 1)))
                              2))
                        (Cx y)))
                        (Re
                        ((\z.
                              complex_div (clog z)
                              (complex_pow
                               (vector_sub z (Cx (real_of_num 1)))
                              2))
                        (Cx x))))
               ==> real_le
                   (sum (3..n)
                   (\k.
                        Re
                        ((\z.
                              complex_div (clog z)
                              (complex_pow
                               (vector_sub z (Cx (real_of_num 1)))
                              2))
                        (Cx (real_of_num k)))))
                   (Re
                   (vector_sub
                    ((\z.
                          vector_sub
                          (vector_sub
                           (clog (vector_sub z (Cx (real_of_num 1))))
                          (clog z))
                          (complex_div (clog z)
                          (vector_sub z (Cx (real_of_num 1)))))
                    (Cx (real_of_num n)))
                   ((\z.
                         vector_sub
                         (vector_sub
                          (clog (vector_sub z (Cx (real_of_num 1))))
                         (clog z))
                         (complex_div (clog z)
                         (vector_sub z (Cx (real_of_num 1)))))
                   (Cx (real_sub (real_of_num 3) (real_of_num 1)))))))
              ==> real_le
                  (sum (3..n)
                  (\m.
                       real_div (log (real_of_num m))
                       (real_pow
                        (real_sub (real_of_num m) (real_of_num 1))
                       2)))
                  (real_of_num 2) [309]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),8,10,170,181,308;
              real_le
              (sum (3..n)
              (\m.
                   real_div (log (real_of_num m))
                   (real_pow (real_sub (real_of_num m) (real_of_num 1))
                   2)))
              (real_of_num 2) [310]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "\\z. clog(z) / (z - Cx(&1)) pow 2";
     parse_term "\\z. clog(z - Cx(&1)) - clog(z) - clog(z) / (z - Cx(&1))";
     parse_term "3";
     parse_term "n:num"] SUM_INTEGRAL_UBOUND_DECREASING)),8,10,170,181,309;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),8,10,170,181,310;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [NOT_LT])),8,10,170,179,180;
          real_le
          (sum (3..n)
          (\m.
               real_div (log (real_of_num m))
               (real_pow (real_sub (real_of_num m) (real_of_num 1)) 2)))
          (real_sub (real_of_num 3) (real_of_num 1)) [311]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n < 3")),8,10,170,173,178;
          real_le
          (real_div (log (real_of_num 2))
          (real_pow (real_sub (real_of_num 2) (real_of_num 1)) 2))
          (real_of_num 1) /\
          real_le
          (sum (3..n)
          (\m.
               real_div (log (real_of_num m))
               (real_pow (real_sub (real_of_num m) (real_of_num 1)) 2)))
          (real_sub (real_of_num 3) (real_of_num 1)) [312]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),8,10,170,172,311;
          real_le
          (real_add
           (real_div (log (real_of_num 2))
           (real_pow (real_sub (real_of_num 2) (real_of_num 1)) 2))
          (sum (3..n)
          (\m.
               real_div (log (real_of_num m))
               (real_pow (real_sub (real_of_num m) (real_of_num 1)) 2))))
          (real_of_num 3) [313]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "x <= &1 /\\ y <= e - &1 ==> x + y <= e"))),8,10,170,312;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [SUM_CLAUSES_LEFT; ARITH]),8,10,170,313;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [NOT_LT])),8,10,168,169;
      real_le
      (sum (2..n)
      (\m.
           real_div (log (real_of_num m))
           (real_pow (real_sub (real_of_num m) (real_of_num 1)) 2)))
      (real_of_num 3) [314]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "n < 2")),8,10,162,167;
      real_le
      (sum (2..n)
      (\p.
           real_div (log (real_of_num p))
           (real_mul (real_of_num p)
           (real_sub (real_of_num p) (real_of_num 1)))))
      (sum (2..n)
      (\m.
           real_div (log (real_of_num m))
           (real_pow (real_sub (real_of_num m) (real_of_num 1)) 2))) /\
      real_le
      (sum (2..n)
      (\m.
           real_div (log (real_of_num m))
           (real_pow (real_sub (real_of_num m) (real_of_num 1)) 2)))
      (real_of_num 3) [315]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),8,10,161,314;
      ?y.
          real_le
          (sum (2..n)
          (\p.
               real_div (log (real_of_num p))
               (real_mul (real_of_num p)
               (real_sub (real_of_num p) (real_of_num 1)))))
          y /\
          real_le y (real_of_num 3) [316]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "sum (2..n) (\\m. log(&m) / (&m - &1) pow 2)")),8,10,315;
      real_le
      (sum (2..n)
      (\p.
           real_div (log (real_of_num p))
           (real_mul (real_of_num p)
           (real_sub (real_of_num p) (real_of_num 1)))))
      (real_of_num 3) [317]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),8,10,316;
      real_le
      (sum {p | p IN 1..n /\ prime p}
      (\p.
           real_div (log (real_of_num p))
           (real_mul (real_of_num p)
           (real_sub (real_of_num p) (real_of_num 1)))))
      (sum (2..n)
      (\p.
           real_div (log (real_of_num p))
           (real_mul (real_of_num p)
           (real_sub (real_of_num p) (real_of_num 1))))) /\
      real_le
      (sum (2..n)
      (\p.
           real_div (log (real_of_num p))
           (real_mul (real_of_num p)
           (real_sub (real_of_num p) (real_of_num 1)))))
      (real_of_num 3) [318]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),8,10,152,317;
      ?y.
          real_le
          (sum {p | p IN 1..n /\ prime p}
          (\p.
               real_div (log (real_of_num p))
               (real_mul (real_of_num p)
               (real_sub (real_of_num p) (real_of_num 1)))))
          y /\
          real_le y (real_of_num 3) [319]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "sum (2..n)  (\\p. log(&p) / (&p * (&p - &1)))")),8,10,318;
      real_le
      (sum {p | p IN 1..n /\ prime p}
      (\p.
           real_div (log (real_of_num p))
           (real_mul (real_of_num p)
           (real_sub (real_of_num p) (real_of_num 1)))))
      (real_of_num 3) [320]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),8,10,319;
      real_le
      (sum {p | p IN 1..n /\ prime p}
      (\p.
           real_mul (log (real_of_num p))
           (if n < 2
            then (real_of_num 0)
            else if real_inv (real_of_num p) = (real_of_num 1)
                 then (real_of_num ((n + 1) - 2))
                 else real_mul
                      (real_sub (real_pow (real_inv (real_of_num p)) 2)
                      (real_pow (real_inv (real_of_num p)) (SUC n)))
                      (real_inv
                      (real_sub (real_of_num 1)
                      (real_inv (real_of_num p)))))))
      (sum {p | p IN 1..n /\ prime p}
      (\p.
           real_div (log (real_of_num p))
           (real_mul (real_of_num p)
           (real_sub (real_of_num p) (real_of_num 1))))) /\
      real_le
      (sum {p | p IN 1..n /\ prime p}
      (\p.
           real_div (log (real_of_num p))
           (real_mul (real_of_num p)
           (real_sub (real_of_num p) (real_of_num 1)))))
      (real_of_num 3) [321]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),8,10,146,320;
      ?y.
          real_le
          (sum {p | p IN 1..n /\ prime p}
          (\p.
               real_mul (log (real_of_num p))
               (if n < 2
                then (real_of_num 0)
                else if real_inv (real_of_num p) = (real_of_num 1)
                     then (real_of_num ((n + 1) - 2))
                     else real_mul
                          (real_sub
                           (real_pow (real_inv (real_of_num p)) 2)
                          (real_pow (real_inv (real_of_num p)) (SUC n)))
                          (real_inv
                          (real_sub (real_of_num 1)
                          (real_inv (real_of_num p)))))))
          y /\
          real_le y (real_of_num 3) [322]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "sum {p | p IN 1..n /\\ prime p}\n                  (\\p. log(&p) / (&p * (&p - &1)))")),8,10,321;
      real_le
      (sum {p | p IN 1..n /\ prime p}
      (\p.
           real_mul (log (real_of_num p))
           (if n < 2
            then (real_of_num 0)
            else if real_inv (real_of_num p) = (real_of_num 1)
                 then (real_of_num ((n + 1) - 2))
                 else real_mul
                      (real_sub (real_pow (real_inv (real_of_num p)) 2)
                      (real_pow (real_inv (real_of_num p)) (SUC n)))
                      (real_inv
                      (real_sub (real_of_num 1)
                      (real_inv (real_of_num p)))))))
      (real_of_num 3) [323]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),8,10,322;
      real_le
      (sum {p | p IN 1..n /\ prime p}
      (\p.
           sum (2..n)
           (\k.
                real_div (log (real_of_num p))
                (real_pow (real_of_num p) k))))
      (real_of_num 3) [324]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [real_div; SUM_LMUL; GSYM REAL_POW_INV; SUM_GP]),8,10,323;
      real_le
      (sum {p EXP k | prime p /\ p EXP k <= n /\ k >= 2}
      (\d. real_div (mangoldt d) (real_of_num d)))
      (sum {p | p IN 1..n /\ prime p}
      (\p.
           sum (2..n)
           (\k.
                real_div (log (real_of_num p))
                (real_pow (real_of_num p) k)))) /\
      real_le
      (sum {p | p IN 1..n /\ prime p}
      (\p.
           sum (2..n)
           (\k.
                real_div (log (real_of_num p))
                (real_pow (real_of_num p) k))))
      (real_of_num 3) [325]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),8,10,120,324;
      ?y.
          real_le
          (sum {p EXP k | prime p /\ p EXP k <= n /\ k >= 2}
          (\d. real_div (mangoldt d) (real_of_num d)))
          y /\
          real_le y (real_of_num 3) [326]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "sum {p | p IN 1..n /\\ prime p}\n        (\\p. sum (2..n) (\\k. log(&p) / &p pow k))")),8,10,325;
      real_le
      (sum {p EXP k | prime p /\ p EXP k <= n /\ k >= 2}
      (\d. real_div (mangoldt d) (real_of_num d)))
      (real_of_num 3) [327]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),8,10,326;
      real_le (real_of_num 0)
      (sum {p EXP k | prime p /\ p EXP k <= n /\ k >= 2}
      (\d. real_div (mangoldt d) (real_of_num d))) /\
      real_le
      (sum {p EXP k | prime p /\ p EXP k <= n /\ k >= 2}
      (\d. real_div (mangoldt d) (real_of_num d)))
      (real_of_num 3) [328]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),8,10,86,327;
      real_le
      (real_abs
      (sum {p EXP k | prime p /\ p EXP k <= n /\ k >= 2}
      (\d. real_div (mangoldt d) (real_of_num d))))
      (real_of_num 3) [329]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "&0 <= x /\\ x <= y ==> abs(x) <= y"))),8,10,328;
      real_le
      (real_abs
      (real_sub
       (sum (1..n) (\d. real_div (mangoldt d) (real_of_num d)))
      (sum {p | prime p /\ p <= n}
      (\p. real_div (log (real_of_num p)) (real_of_num p)))))
      (real_of_num 3) [330] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "sum(1..n) (\\d. mangoldt d / &d) -\n    sum {p | prime p /\\ p <= n} (\\p. log (&p) / &p) =\n    sum {p EXP k | prime p /\\ p EXP k <= n /\\ k >= 2} (\\d. mangoldt d / &d)")
  SUBST1_TAC),8,10,84,329;
      real_le
      (real_abs
      (real_sub
       (sum (1..n) (\d. real_div (mangoldt d) (real_of_num d)))
      (sum {p | prime p /\ p IN 1..n}
      (\p. real_div (log (real_of_num p)) (real_of_num p)))))
      (real_of_num 3) [331] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term "{p | prime p /\\ p IN 1..n} = {p | prime p /\\ p <= n}")
  SUBST1_TAC),8,10,41,330;
      real_le
      (real_abs
      (real_sub (sum s (\d. real_div (mangoldt d) (real_of_num d)))
      (sum {p | prime p /\ p IN s}
      (\p. real_div (log (real_of_num p)) (real_of_num p)))))
      (real_abs
      (real_sub
       (sum (1..n) (\d. real_div (mangoldt d) (real_of_num d)))
      (sum {p | prime p /\ p IN 1..n}
      (\p. real_div (log (real_of_num p)) (real_of_num p))))) /\
      real_le
      (real_abs
      (real_sub
       (sum (1..n) (\d. real_div (mangoldt d) (real_of_num d)))
      (sum {p | prime p /\ p IN 1..n}
      (\p. real_div (log (real_of_num p)) (real_of_num p)))))
      (real_of_num 3) [332]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),8,10,39,331;
      ?y.
          real_le
          (real_abs
          (real_sub (sum s (\d. real_div (mangoldt d) (real_of_num d)))
          (sum {p | prime p /\ p IN s}
          (\p. real_div (log (real_of_num p)) (real_of_num p)))))
          y /\
          real_le y (real_of_num 3) [333]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "abs(sum (1..n) (\\d. mangoldt d / &d) -\n                  sum {p | prime p /\\ p IN 1..n} (\\p. log (&p) / &p))")),8,10,332;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),8,10,333;
  qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),8,9;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,7;
|miz}));;

let MERTENS = Miz3_inline.prove
 (`!n. ~(n = 0)
       ==> abs(sum {p | prime p /\ p <= n}
                   (\p. log(&p) / &p) - log(&n)) <= &24`,
  ("@binding:Examples/mangoldt.ml:657:4:MERTENS:0", {miz|!n. (~(n = 0)
==> abs (sum {p | prime p /\ p <= n} (\p. log (&p) / &p) - log (&n)) <=
    &24)
proof
  let n be num;
  assume ~(n = 0) [hyp];
  abs (sum (1..n) (\d. mangoldt d / &d) - log (&n)) <= &21 [fact] by MATCH_MP MERTENS_LEMMA, hyp;
  {p | prime p /\ p <= n} = {p | prime p /\ p IN 1..n} [first] by (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN MESON_TAC [ARITH_RULE `2 <= p ==> 1 <= p`; PRIME_GE_2]), hyp;
  abs
  (sum (1..n) (\d. mangoldt d / &d) -
   sum {p | prime p /\ p IN 1..n} (\p. log (&p) / &p)) <=
  &3 [second]
  proof
    exists n'. 1..n SUBSET 1..n' [sufficient4]
    proof
      take n;
    qed by ASM_REWRITE_TAC [SUBSET_REFL];
  qed by MATCH_MP_TAC MERTENS_MANGOLDT_VERSUS_LOG, sufficient4;
  abs
  (sum (1..n) (\d. mangoldt d / &d) -
   sum {p | prime p /\ p <= n} (\p. log (&p) / &p)) <=
  &3 [sufficient3] by SUBGOAL_THEN
    `{p | prime p /\ p <= n} = {p | prime p /\ p IN 1..n}`
    SUBST1_TAC, hyp, first, second;
  abs
  (sum (1..n) (\d. mangoldt d / &d) -
   sum {p | prime p /\ p <= n} (\p. log (&p) / &p)) <=
  &24 - &21 [sufficient2] by CONV_TAC REAL_RAT_REDUCE_CONV, hyp, sufficient3;
  abs (sum (1..n) (\d. mangoldt d / &d) - log (&n)) <= &21
  ==> abs (sum {p | prime p /\ p <= n} (\p. log (&p) / &p) - log (&n)) <=
      &24 [sufficient] by MATCH_MP_TAC
    (REAL_ARITH
       `abs(s1 - s2) <= k - e ==> abs(s1 - l) <= e ==> abs(s2 - l) <= k`), sufficient2;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

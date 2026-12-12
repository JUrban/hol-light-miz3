(* ========================================================================= *)
(* Calculation with real numbers (Boehm-style but by inference).             *)
(* ========================================================================= *)

needs "Library/transc.ml";;

let REAL_SUB_SUM0 = Miz3_inline.prove
 (`!x y m. sum(0,m) x - sum(0,m) y = sum(0,m) (\i. x i - y i)`,
  ("@binding:Library/calc_real.ml:7:4:REAL_SUB_SUM0:0", {miz|forall x y m. sum (0,m) x - sum (0,m) y = sum (0,m) (\i. x i - y i)
proof
  forall x y m. sum (0,m) (\i. x i - y i) = sum (0,m) x - sum (0,m) y [sufficient]
  proof
    let x be num->real;
    let y be num->real;
    sum (0,0) (\i. x i - y i) = sum (0,0) x - sum (0,0) y [base]
    proof
      &0 = &0 - &0 [sufficient2] by REAL_ARITH_TAC;
    qed by ASM_REWRITE_TAC [sum], sufficient2;
    now [step]
      let m be num;
      assume sum (0,m) (\i. x i - y i) = sum (0,m) x - sum (0,m) y [hyp];
      thus sum (0,SUC m) (\i. x i - y i) = sum (0,SUC m) x - sum (0,SUC m) y by (ASM_REWRITE_TAC [sum] THEN REAL_ARITH_TAC), hyp;
    end;
  qed by INDUCT_TAC, base, step;
qed by CONV_TAC (ONCE_DEPTH_CONV SYM_CONV), sufficient;
|miz}));;

let REAL_MUL_RSUM0 = Miz3_inline.prove
 (`!m c x. c * sum(0,m) x = sum(0,m) (\i. c * x(i))`,
  ("@binding:Library/calc_real.ml:14:4:REAL_MUL_RSUM0:0", {miz|forall m c x. c * sum (0,m) x = sum (0,m) (\i. c * x i)
proof
  forall c x. c * sum (0,0) x = sum (0,0) (\i. c * x i) [base] by ASM_REWRITE_TAC [sum; REAL_MUL_RZERO; REAL_ADD_LDISTRIB];
  now [step]
    let m be num;
    assume forall c x. c * sum (0,m) x = sum (0,m) (\i. c * x i) [hyp];
    thus forall c x. c * sum (0,SUC m) x = sum (0,SUC m) (\i. c * x i) by ASM_REWRITE_TAC [sum; REAL_MUL_RZERO; REAL_ADD_LDISTRIB], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let REAL_ABS_LEMMA = Miz3_inline.prove
 (`!a b n. (&a pow n) * abs b = abs((&a pow n) * b)`,
  ("@binding:Library/calc_real.ml:19:4:REAL_ABS_LEMMA:0", {miz|forall a b n. &a pow n * abs b = abs (&a pow n * b) by REWRITE_TAC [REAL_ABS_MUL; REAL_ABS_POW; REAL_ABS_NUM];
|miz}));;

let REAL_ABS_LEMMA1 = Miz3_inline.prove
 (`!a b. &a * abs b = abs(&a * b)`,
  ("@binding:Library/calc_real.ml:23:4:REAL_ABS_LEMMA1:0", {miz|forall a b. &a * abs b = abs (&a * b) by REWRITE_TAC [REAL_ABS_MUL; REAL_ABS_NUM];
|miz}));;

let REAL_ABS_TRIANGLE_LEMMA = Miz3_inline.prove
 (`!u x y z. abs(x - y) + abs(z - x) < u ==> abs(z - y) < u`,
  ("@binding:Library/calc_real.ml:27:4:REAL_ABS_TRIANGLE_LEMMA:0", {miz|forall u x y z. abs (x - y) + abs (z - x) < u ==> abs (z - y) < u by REAL_ARITH_TAC;
|miz}));;
let REAL_MONO_POW2 = Miz3_inline.prove
 (`!m n. m <= n ==> &2 pow m <= &2 pow n`,
  ("@binding:Library/calc_real.ml:30:4:REAL_MONO_POW2:0", {miz|forall m n. m <= n ==> &2 pow m <= &2 pow n
proof
  let m n be num;
  now [sufficient2]
    let d be num;
    thus &2 pow m <= &2 pow (m + d)
    proof
      &2 pow m <= &2 pow (m + 0) [base] by REWRITE_TAC [ADD_CLAUSES; real_pow; REAL_LE_REFL];
      now [step]
        let d be num;
        assume &2 pow m <= &2 pow (m + d) [hyp];
        thus &2 pow m <= &2 pow (m + SUC d)
        proof
          &2 pow m <= &2 pow (m + d) ==> &2 pow m <= &2 * &2 pow (m + d) [sufficient5] by (MP_TAC (SPEC `m:num` REAL_LT_POW2) THEN REAL_ARITH_TAC);
          &2 pow m <= &2 * &2 pow (m + d) [sufficient4] by MATCH_MP_TAC, sufficient5, hyp;
        qed by REWRITE_TAC [ADD_CLAUSES; real_pow; REAL_LE_REFL], sufficient4;
      end;
      forall d. &2 pow m <= &2 pow (m + d) [sufficient3] by INDUCT_TAC, base, step;
    qed by SPEC_TAC (`d:num`, `d:num`), sufficient3;
  end;
  (exists d. n = m + d) ==> &2 pow m <= &2 pow n [sufficient] by DISCH_THEN (X_CHOOSE_THEN `d:num` SUBST1_TAC), sufficient2;
qed by REWRITE_TAC [LE_EXISTS], sufficient;
|miz}));;

let REAL_LE_SUC_POW2 = Miz3_inline.prove
 (`!m. &2 pow m + &1 <= &2 pow (SUC m)`,
  ("@binding:Library/calc_real.ml:39:4:REAL_LE_SUC_POW2:0", {miz|forall m. &2 pow m + &1 <= &2 pow SUC m
proof
  let m be num;
qed by REWRITE_TAC [real_pow; REAL_MUL_2; REAL_LE_LADD; REAL_LE_POW2];
|miz}));;

let REAL_OPPSIGN_LEMMA = Miz3_inline.prove
 (`!x y. (x * y < &0) <=> (x < &0 /\ &0 < y) \/ (&0 < x /\ y < &0)`,
  ("@binding:Library/calc_real.ml:43:4:REAL_OPPSIGN_LEMMA:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool)
    ((real_mul:real->real->real) (x:real) (y:real))
    ((real_of_num:num->real)0) =
    ((real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
     (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
     (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
     (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [1]
proof
  let x y be real;
  (x:real) = (real_of_num:num->real)0
  ==> (real_lt:real->real->bool)
      ((real_mul:real->real->real) (x:real) (y:real))
      ((real_of_num:num->real)0) =
      ((real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
       (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [2]
  proof
    assume (x:real) = (real_of_num:num->real)0 [3];
    (y:real) = (real_of_num:num->real)0
    ==> (real_lt:real->real->bool)
        ((real_mul:real->real->real) (x:real) (y:real))
        ((real_of_num:num->real)0) =
        ((real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
         (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [4]
    proof
      assume (y:real) = (real_of_num:num->real)0 [5];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_LT_REFL]),3,5;
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real)
    ==> (real_lt:real->real->bool)
        ((real_mul:real->real->real) (x:real) (y:real))
        ((real_of_num:num->real)0) =
        ((real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
         (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [6]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (y:real) [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_LT_REFL]),3,7;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_neg:real->real) (y:real))
    ==> (real_lt:real->real->bool)
        ((real_mul:real->real->real) (x:real) (y:real))
        ((real_of_num:num->real)0) =
        ((real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
         (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [8]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((real_neg:real->real) (y:real)) [9];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_LT_REFL]),3,9;
  qed by MIZ3_HOL_BRANCHES [""] 3 (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
  (SPEC (parse_term "y:real") REAL_LT_NEGTOTAL)),3,4,6,8;
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
  ==> (real_lt:real->real->bool)
      ((real_mul:real->real->real) (x:real) (y:real))
      ((real_of_num:num->real)0) =
      ((real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
       (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [10]
  proof
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [11];
    (y:real) = (real_of_num:num->real)0
    ==> (real_lt:real->real->bool)
        ((real_mul:real->real->real) (x:real) (y:real))
        ((real_of_num:num->real)0) =
        ((real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
         (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [12]
    proof
      assume (y:real) = (real_of_num:num->real)0 [13];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_LT_REFL]),11,13;
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real)
    ==> (real_lt:real->real->bool)
        ((real_mul:real->real->real) (x:real) (y:real))
        ((real_of_num:num->real)0) =
        ((real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
         (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [14]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (y:real) [15];
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real) (y:real) (x:real))
      ==> (real_lt:real->real->bool)
          ((real_mul:real->real->real) (x:real) (y:real))
          ((real_of_num:num->real)0) =
          ((real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)0) \/
           (real_lt:real->real->bool) (y:real)
           ((real_of_num:num->real)0)) [16] from REAL_ARITH_TAC;
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (real_lt:real->real->bool)
          ((real_mul:real->real->real) (x:real) (y:real))
          ((real_of_num:num->real)0) =
          ((real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)0) \/
           (real_lt:real->real->bool) (y:real)
           ((real_of_num:num->real)0)) [17]
        by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> then_ (MP_TAC (MATCH_MP REAL_LT_MUL th)) (MP_TAC th))),16;
      (real_lt:real->real->bool)
      ((real_mul:real->real->real) (x:real) (y:real))
      ((real_of_num:num->real)0) =
      ((real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) \/
       (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [18]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),11,15,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_LT_REFL]),11,15,18;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_neg:real->real) (y:real))
    ==> (real_lt:real->real->bool)
        ((real_mul:real->real->real) (x:real) (y:real))
        ((real_of_num:num->real)0) =
        ((real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
         (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [19]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((real_neg:real->real) (y:real)) [20];
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real) (y:real)) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_neg:real->real)
          ((real_mul:real->real->real) (y:real) (x:real)))
      ==> (real_lt:real->real->bool)
          ((real_mul:real->real->real) (x:real) (y:real))
          ((real_of_num:num->real)0) =
          ((real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)0) /\
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (y:real) \/
           (real_lt:real->real->bool) (y:real)
           ((real_of_num:num->real)0)) [21] from REAL_ARITH_TAC;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real) (y:real)) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real) ((real_neg:real->real) (y:real))
          (x:real))
      ==> (real_lt:real->real->bool)
          ((real_mul:real->real->real) (x:real) (y:real))
          ((real_of_num:num->real)0) =
          ((real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)0) /\
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (y:real) \/
           (real_lt:real->real->bool) (y:real)
           ((real_of_num:num->real)0)) [22]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG]),21;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real) (y:real)) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
      ==> (real_lt:real->real->bool)
          ((real_mul:real->real->real) (x:real) (y:real))
          ((real_of_num:num->real)0) =
          ((real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)0) /\
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (y:real) \/
           (real_lt:real->real->bool) (y:real)
           ((real_of_num:num->real)0)) [23]
        by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> then_ (MP_TAC (MATCH_MP REAL_LT_MUL th)) (MP_TAC th))),22;
      (real_lt:real->real->bool)
      ((real_mul:real->real->real) (x:real) (y:real))
      ((real_of_num:num->real)0) =
      ((real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
       (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [24]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),11,20,23;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_LT_REFL]),11,20,24;
  qed by MIZ3_HOL_BRANCHES [""] 3 (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
  (SPEC (parse_term "y:real") REAL_LT_NEGTOTAL)),11,12,14,19;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_neg:real->real) (x:real))
  ==> (real_lt:real->real->bool)
      ((real_mul:real->real->real) (x:real) (y:real))
      ((real_of_num:num->real)0) =
      ((real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
       (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [25]
  proof
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((real_neg:real->real) (x:real)) [26];
    (y:real) = (real_of_num:num->real)0
    ==> (real_lt:real->real->bool)
        ((real_mul:real->real->real) (x:real) (y:real))
        ((real_of_num:num->real)0) =
        ((real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
         (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [27]
    proof
      assume (y:real) = (real_of_num:num->real)0 [28];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_LT_REFL]),26,28;
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real)
    ==> (real_lt:real->real->bool)
        ((real_mul:real->real->real) (x:real) (y:real))
        ((real_of_num:num->real)0) =
        ((real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
         (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [29]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (y:real) [30];
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real) (x:real))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_neg:real->real)
          ((real_mul:real->real->real) (y:real) (x:real)))
      ==> (real_lt:real->real->bool)
          ((real_mul:real->real->real) (x:real) (y:real))
          ((real_of_num:num->real)0) =
          ((real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)0) \/
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) /\
           (real_lt:real->real->bool) (y:real)
           ((real_of_num:num->real)0)) [31] from REAL_ARITH_TAC;
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real) (x:real))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real) (y:real)
          ((real_neg:real->real) (x:real)))
      ==> (real_lt:real->real->bool)
          ((real_mul:real->real->real) (x:real) (y:real))
          ((real_of_num:num->real)0) =
          ((real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)0) \/
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) /\
           (real_lt:real->real->bool) (y:real)
           ((real_of_num:num->real)0)) [32]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG]),31;
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real) (x:real))
      ==> (real_lt:real->real->bool)
          ((real_mul:real->real->real) (x:real) (y:real))
          ((real_of_num:num->real)0) =
          ((real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)0) \/
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) /\
           (real_lt:real->real->bool) (y:real)
           ((real_of_num:num->real)0)) [33]
        by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> then_ (MP_TAC (MATCH_MP REAL_LT_MUL th)) (MP_TAC th))),32;
      (real_lt:real->real->bool)
      ((real_mul:real->real->real) (x:real) (y:real))
      ((real_of_num:num->real)0) =
      ((real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) \/
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
       (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [34]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),26,30,33;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_LT_REFL]),26,30,34;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_neg:real->real) (y:real))
    ==> (real_lt:real->real->bool)
        ((real_mul:real->real->real) (x:real) (y:real))
        ((real_of_num:num->real)0) =
        ((real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
         (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [35]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((real_neg:real->real) (y:real)) [36];
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real) (y:real)) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real) (x:real))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real) (y:real) (x:real))
      ==> (real_lt:real->real->bool)
          ((real_mul:real->real->real) (x:real) (y:real))
          ((real_of_num:num->real)0) =
          ((real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)0) /\
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (y:real) \/
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) /\
           (real_lt:real->real->bool) (y:real)
           ((real_of_num:num->real)0)) [37] from REAL_ARITH_TAC;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real) (y:real)) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real) (x:real))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real) ((real_neg:real->real) (y:real))
          ((real_neg:real->real) (x:real)))
      ==> (real_lt:real->real->bool)
          ((real_mul:real->real->real) (x:real) (y:real))
          ((real_of_num:num->real)0) =
          ((real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)0) /\
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (y:real) \/
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) /\
           (real_lt:real->real->bool) (y:real)
           ((real_of_num:num->real)0)) [38]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG]),37;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real) (y:real)) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real) (x:real))
      ==> (real_lt:real->real->bool)
          ((real_mul:real->real->real) (x:real) (y:real))
          ((real_of_num:num->real)0) =
          ((real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)0) /\
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (y:real) \/
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) /\
           (real_lt:real->real->bool) (y:real)
           ((real_of_num:num->real)0)) [39]
        by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> then_ (MP_TAC (MATCH_MP REAL_LT_MUL th)) (MP_TAC th))),38;
      (real_lt:real->real->bool)
      ((real_mul:real->real->real) (x:real) (y:real))
      ((real_of_num:num->real)0) =
      ((real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
       (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [40]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),26,36,39;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_LT_REFL]),26,36,40;
  qed by MIZ3_HOL_BRANCHES [""] 3 (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
  (SPEC (parse_term "y:real") REAL_LT_NEGTOTAL)),26,27,29,35;
qed by MIZ3_HOL_BRANCHES [] 3 (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
  (SPEC (parse_term "x:real") REAL_LT_NEGTOTAL)),2,10,25;
|miz}));;

let REAL_OPPSIGN = Miz3_inline.prove
 (`(&0 < x ==> &0 <= y) /\ (x < &0 ==> y <= &0) <=> &0 <= x * y`,
  ("@binding:Library/calc_real.ml:54:4:REAL_OPPSIGN:0", {miz|parameter x y be real;
(&0 < x ==> &0 <= y) /\ (x < &0 ==> y <= &0) <=> &0 <= x * y by (REWRITE_TAC [GSYM REAL_NOT_LT; REAL_OPPSIGN_LEMMA] THEN REAL_ARITH_TAC);
|miz}));;

let REAL_NDIV_LEMMA1a = Miz3_inline.prove
 (`!a m n. &2 * abs(&2 pow m * &a - &2 pow (m + n)) <= &2 pow m
           ==> (&a = &2 pow n)`,
  ("@binding:Library/calc_real.ml:59:4:REAL_NDIV_LEMMA1a:0", {miz|!(a:num) (m:num) (n:num).
    (real_le:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (m:num))
     ((real_of_num:num->real)(a:num)))
    ((real_pow:real->num->real) ((real_of_num:num->real)2)
    ((m:num) + (n:num))))))
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (m:num))
    ==> (real_of_num:num->real)(a:num) =
        (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) [1]
proof
  !(m:num) (a:num) (n:num).
      (real_le:real->real->bool)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)2) (m:num))
       ((real_of_num:num->real)(a:num)))
      ((real_pow:real->num->real) ((real_of_num:num->real)2)
      ((m:num) + (n:num))))))
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (m:num))
      ==> (real_of_num:num->real)(a:num) =
          (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) [2]
  proof
    let m a n be num;
    (a:num) < 2 EXP (n:num)
    ==> (real_le:real->real->bool)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_mul:real->real->real)
         ((real_of_num:num->real)(2 EXP (m:num)))
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((real_of_num:num->real)(a:num))
        ((real_of_num:num->real)(2 EXP (n:num)))))))
        ((real_of_num:num->real)(2 EXP (m:num)))
    ==> (real_of_num:num->real)(a:num) =
        (real_of_num:num->real)(2 EXP (n:num)) [3]
    proof
      assume (a:num) < 2 EXP (n:num) [4];
      !(d:num).
          ~(real_le:real->real->bool)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)(2 EXP (m:num)))
           ((real_abs:real->real)
           ((real_sub:real->real->real)
            ((real_of_num:num->real)(a:num))
           ((real_of_num:num->real)((a:num) + (SUC:num->num) (d:num)))))))
           ((real_of_num:num->real)(2 EXP (m:num))) [5]
      proof
        let d be num;
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_pow:real->num->real) ((real_of_num:num->real)2) (m:num)) [6]
          from REWRITE_TAC [REAL_LT_POW2];
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_pow:real->num->real) ((real_of_num:num->real)2) (m:num)) [7]
          by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC REAL_LT_IMP_LE),6;
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_pow:real->num->real) ((real_of_num:num->real)2) (m:num)) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_of_num:num->real)(d:num)) [8]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_POS]),7;
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (m:num))
        ((real_of_num:num->real)(d:num))) [9]
          by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC REAL_LE_MUL),8;
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_of_num:num->real)2) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (m:num))
        ((real_of_num:num->real)(d:num))) [10]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_POS]),9;
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (m:num))
        ((real_of_num:num->real)(d:num)))) [11]
          by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC REAL_LE_MUL),10;
        (real_le:real->real->bool)
        ((real_pow:real->num->real) ((real_of_num:num->real)2) (m:num))
        ((real_add:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (m:num))
        ((real_add:real->real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (m:num))
         ((real_of_num:num->real)(d:num)))
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (m:num))
        ((real_of_num:num->real)(d:num))))) [12]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_MUL_2; REAL_LE_ADDR]),11;
        (real_le:real->real->bool)
        ((real_pow:real->num->real) ((real_of_num:num->real)2) (m:num))
        ((real_add:real->real->real)
         ((real_add:real->real->real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (m:num))
          ((real_of_num:num->real)(d:num)))
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (m:num)))
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (m:num))
        ((real_of_num:num->real)(d:num)))) [13]
          by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [AC REAL_ADD_AC (parse_term "(a + b) + c = b + (a + c)")]),12;
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_of_num:num->real)(2 EXP (m:num))) /\
        (real_le:real->real->bool)
        ((real_of_num:num->real)(2 EXP (m:num)))
        ((real_add:real->real->real)
         ((real_add:real->real->real)
          ((real_mul:real->real->real)
           ((real_of_num:num->real)(2 EXP (m:num)))
          ((real_of_num:num->real)(d:num)))
         ((real_of_num:num->real)(2 EXP (m:num))))
        ((real_mul:real->real->real)
         ((real_of_num:num->real)(2 EXP (m:num)))
        ((real_of_num:num->real)(d:num)))) [14]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_LT_POW2; GSYM REAL_OF_NUM_POW]),13;
        ?(y:real).
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (y:real) /\
            (real_le:real->real->bool) (y:real)
            ((real_add:real->real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real)
               ((real_of_num:num->real)(2 EXP (m:num)))
              ((real_of_num:num->real)(d:num)))
             ((real_of_num:num->real)(2 EXP (m:num))))
            ((real_mul:real->real->real)
             ((real_of_num:num->real)(2 EXP (m:num)))
            ((real_of_num:num->real)(d:num)))) [15]
          by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "&(2 EXP m)")),14;
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_add:real->real->real)
         ((real_add:real->real->real)
          ((real_mul:real->real->real)
           ((real_of_num:num->real)(2 EXP (m:num)))
          ((real_of_num:num->real)(d:num)))
         ((real_of_num:num->real)(2 EXP (m:num))))
        ((real_mul:real->real->real)
         ((real_of_num:num->real)(2 EXP (m:num)))
        ((real_of_num:num->real)(d:num)))) [16]
          by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC REAL_LTE_TRANS),15;
        (real_lt:real->real->bool)
        ((real_of_num:num->real)(2 EXP (m:num)))
        ((real_add:real->real->real)
         ((real_add:real->real->real)
          ((real_mul:real->real->real)
           ((real_of_num:num->real)(2 EXP (m:num)))
          ((real_of_num:num->real)(d:num)))
         ((real_mul:real->real->real)
          ((real_of_num:num->real)(2 EXP (m:num)))
         ((real_of_num:num->real)1)))
        ((real_add:real->real->real)
         ((real_mul:real->real->real)
          ((real_of_num:num->real)(2 EXP (m:num)))
         ((real_of_num:num->real)(d:num)))
        ((real_mul:real->real->real)
         ((real_of_num:num->real)(2 EXP (m:num)))
        ((real_of_num:num->real)1)))) [17]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_MUL_RID; REAL_ADD_ASSOC; REAL_LT_ADDL]),16;
        (real_lt:real->real->bool)
        ((real_of_num:num->real)(2 EXP (m:num)))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_mul:real->real->real)
         ((real_of_num:num->real)(2 EXP (m:num)))
        ((real_add:real->real->real) ((real_of_num:num->real)(d:num))
        ((real_of_num:num->real)1)))) [18]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_MUL_2; REAL_ADD_LDISTRIB; REAL_ADD_RDISTRIB]),17;
        (real_lt:real->real->bool)
        ((real_of_num:num->real)(2 EXP (m:num)))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_mul:real->real->real)
         ((real_of_num:num->real)(2 EXP (m:num)))
        ((real_of_num:num->real)((SUC:num->num) (d:num))))) [19]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ADD1; GSYM REAL_OF_NUM_ADD]),18;
        ~(real_le:real->real->bool)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((real_mul:real->real->real)
          ((real_of_num:num->real)(2 EXP (m:num)))
         ((real_abs:real->real)
         ((real_neg:real->real)
         ((real_of_num:num->real)((SUC:num->num) (d:num)))))))
         ((real_of_num:num->real)(2 EXP (m:num))) [20]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_ABS_NEG; REAL_NOT_LE; REAL_ABS_NUM]),19;
        ~(real_le:real->real->bool)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((real_mul:real->real->real)
          ((real_of_num:num->real)(2 EXP (m:num)))
         ((real_abs:real->real)
         ((real_sub:real->real->real) ((real_of_num:num->real)(a:num))
         ((real_add:real->real->real) ((real_of_num:num->real)(a:num))
         ((real_of_num:num->real)((SUC:num->num) (d:num))))))))
         ((real_of_num:num->real)(2 EXP (m:num))) [21]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [REAL_ARITH (parse_term "((a + b) - a = b) /\\ (a - (a + b) = --b)")]),20;
      qed
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_ADD]),21;
      ~(real_le:real->real->bool)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((real_mul:real->real->real)
        ((real_of_num:num->real)(2 EXP (m:num)))
       ((real_abs:real->real)
       ((real_sub:real->real->real) ((real_of_num:num->real)(a:num))
       ((real_of_num:num->real)(2 EXP (n:num)))))))
       ((real_of_num:num->real)(2 EXP (m:num))) [22] by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)
     (REWRITE_RULE [LT_EXISTS]))),4,5;
      ~((real_of_num:num->real)(a:num) =
        (real_of_num:num->real)(2 EXP (n:num)))
      ==> ~(real_le:real->real->bool)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)(2 EXP (m:num)))
           ((real_abs:real->real)
           ((real_sub:real->real->real)
            ((real_of_num:num->real)(a:num))
           ((real_of_num:num->real)(2 EXP (n:num)))))))
           ((real_of_num:num->real)(2 EXP (m:num))) [23]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (K ALL_TAC)),4,22;
      (real_le:real->real->bool)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_mul:real->real->real)
       ((real_of_num:num->real)(2 EXP (m:num)))
      ((real_abs:real->real)
      ((real_sub:real->real->real) ((real_of_num:num->real)(a:num))
      ((real_of_num:num->real)(2 EXP (n:num)))))))
      ((real_of_num:num->real)(2 EXP (m:num)))
      ==> (real_of_num:num->real)(a:num) =
          (real_of_num:num->real)(2 EXP (n:num)) [24]
        by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC CONTRAPOS_CONV),4,23;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,24;
    2 EXP (n:num) < (a:num)
    ==> (real_le:real->real->bool)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_mul:real->real->real)
         ((real_of_num:num->real)(2 EXP (m:num)))
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((real_of_num:num->real)(a:num))
        ((real_of_num:num->real)(2 EXP (n:num)))))))
        ((real_of_num:num->real)(2 EXP (m:num)))
    ==> (real_of_num:num->real)(a:num) =
        (real_of_num:num->real)(2 EXP (n:num)) [25]
    proof
      assume 2 EXP (n:num) < (a:num) [26];
      !(d:num).
          ~(real_le:real->real->bool)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)(2 EXP (m:num)))
           ((real_abs:real->real)
           ((real_sub:real->real->real)
            ((real_of_num:num->real)(2 EXP (n:num) +
                                     (SUC:num->num) (d:num)))
           ((real_of_num:num->real)(2 EXP (n:num)))))))
           ((real_of_num:num->real)(2 EXP (m:num))) [27]
      proof
        let d be num;
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_pow:real->num->real) ((real_of_num:num->real)2) (m:num)) [28]
          from REWRITE_TAC [REAL_LT_POW2];
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_pow:real->num->real) ((real_of_num:num->real)2) (m:num)) [29]
          by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC REAL_LT_IMP_LE),28;
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_pow:real->num->real) ((real_of_num:num->real)2) (m:num)) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_of_num:num->real)(d:num)) [30]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_POS]),29;
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (m:num))
        ((real_of_num:num->real)(d:num))) [31]
          by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC REAL_LE_MUL),30;
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_of_num:num->real)2) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (m:num))
        ((real_of_num:num->real)(d:num))) [32]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_POS]),31;
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (m:num))
        ((real_of_num:num->real)(d:num)))) [33]
          by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC REAL_LE_MUL),32;
        (real_le:real->real->bool)
        ((real_pow:real->num->real) ((real_of_num:num->real)2) (m:num))
        ((real_add:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (m:num))
        ((real_add:real->real->real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (m:num))
         ((real_of_num:num->real)(d:num)))
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (m:num))
        ((real_of_num:num->real)(d:num))))) [34]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_MUL_2; REAL_LE_ADDR]),33;
        (real_le:real->real->bool)
        ((real_pow:real->num->real) ((real_of_num:num->real)2) (m:num))
        ((real_add:real->real->real)
         ((real_add:real->real->real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (m:num))
          ((real_of_num:num->real)(d:num)))
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (m:num)))
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (m:num))
        ((real_of_num:num->real)(d:num)))) [35]
          by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [AC REAL_ADD_AC (parse_term "(a + b) + c = b + (a + c)")]),34;
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_of_num:num->real)(2 EXP (m:num))) /\
        (real_le:real->real->bool)
        ((real_of_num:num->real)(2 EXP (m:num)))
        ((real_add:real->real->real)
         ((real_add:real->real->real)
          ((real_mul:real->real->real)
           ((real_of_num:num->real)(2 EXP (m:num)))
          ((real_of_num:num->real)(d:num)))
         ((real_of_num:num->real)(2 EXP (m:num))))
        ((real_mul:real->real->real)
         ((real_of_num:num->real)(2 EXP (m:num)))
        ((real_of_num:num->real)(d:num)))) [36]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_LT_POW2; GSYM REAL_OF_NUM_POW]),35;
        ?(y:real).
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (y:real) /\
            (real_le:real->real->bool) (y:real)
            ((real_add:real->real->real)
             ((real_add:real->real->real)
              ((real_mul:real->real->real)
               ((real_of_num:num->real)(2 EXP (m:num)))
              ((real_of_num:num->real)(d:num)))
             ((real_of_num:num->real)(2 EXP (m:num))))
            ((real_mul:real->real->real)
             ((real_of_num:num->real)(2 EXP (m:num)))
            ((real_of_num:num->real)(d:num)))) [37]
          by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "&(2 EXP m)")),36;
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_add:real->real->real)
         ((real_add:real->real->real)
          ((real_mul:real->real->real)
           ((real_of_num:num->real)(2 EXP (m:num)))
          ((real_of_num:num->real)(d:num)))
         ((real_of_num:num->real)(2 EXP (m:num))))
        ((real_mul:real->real->real)
         ((real_of_num:num->real)(2 EXP (m:num)))
        ((real_of_num:num->real)(d:num)))) [38]
          by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC REAL_LTE_TRANS),37;
        (real_lt:real->real->bool)
        ((real_of_num:num->real)(2 EXP (m:num)))
        ((real_add:real->real->real)
         ((real_add:real->real->real)
          ((real_mul:real->real->real)
           ((real_of_num:num->real)(2 EXP (m:num)))
          ((real_of_num:num->real)(d:num)))
         ((real_mul:real->real->real)
          ((real_of_num:num->real)(2 EXP (m:num)))
         ((real_of_num:num->real)1)))
        ((real_add:real->real->real)
         ((real_mul:real->real->real)
          ((real_of_num:num->real)(2 EXP (m:num)))
         ((real_of_num:num->real)(d:num)))
        ((real_mul:real->real->real)
         ((real_of_num:num->real)(2 EXP (m:num)))
        ((real_of_num:num->real)1)))) [39]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_MUL_RID; REAL_ADD_ASSOC; REAL_LT_ADDL]),38;
        (real_lt:real->real->bool)
        ((real_of_num:num->real)(2 EXP (m:num)))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_mul:real->real->real)
         ((real_of_num:num->real)(2 EXP (m:num)))
        ((real_add:real->real->real) ((real_of_num:num->real)(d:num))
        ((real_of_num:num->real)1)))) [40]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_MUL_2; REAL_ADD_LDISTRIB; REAL_ADD_RDISTRIB]),39;
        (real_lt:real->real->bool)
        ((real_of_num:num->real)(2 EXP (m:num)))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_mul:real->real->real)
         ((real_of_num:num->real)(2 EXP (m:num)))
        ((real_of_num:num->real)((SUC:num->num) (d:num))))) [41]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ADD1; GSYM REAL_OF_NUM_ADD]),40;
        ~(real_le:real->real->bool)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((real_mul:real->real->real)
          ((real_of_num:num->real)(2 EXP (m:num)))
         ((real_abs:real->real)
         ((real_of_num:num->real)((SUC:num->num) (d:num))))))
         ((real_of_num:num->real)(2 EXP (m:num))) [42]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_ABS_NEG; REAL_NOT_LE; REAL_ABS_NUM]),41;
        ~(real_le:real->real->bool)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((real_mul:real->real->real)
          ((real_of_num:num->real)(2 EXP (m:num)))
         ((real_abs:real->real)
         ((real_sub:real->real->real)
          ((real_add:real->real->real)
           ((real_of_num:num->real)(2 EXP (n:num)))
          ((real_of_num:num->real)((SUC:num->num) (d:num))))
         ((real_of_num:num->real)(2 EXP (n:num)))))))
         ((real_of_num:num->real)(2 EXP (m:num))) [43]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [REAL_ARITH (parse_term "((a + b) - a = b) /\\ (a - (a + b) = --b)")]),42;
      qed
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_ADD]),43;
      ~(real_le:real->real->bool)
       ((real_mul:real->real->real) ((real_of_num:num->real)2)
       ((real_mul:real->real->real)
        ((real_of_num:num->real)(2 EXP (m:num)))
       ((real_abs:real->real)
       ((real_sub:real->real->real) ((real_of_num:num->real)(a:num))
       ((real_of_num:num->real)(2 EXP (n:num)))))))
       ((real_of_num:num->real)(2 EXP (m:num))) [44] by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)
     (REWRITE_RULE [LT_EXISTS]))),26,27;
      ~((real_of_num:num->real)(a:num) =
        (real_of_num:num->real)(2 EXP (n:num)))
      ==> ~(real_le:real->real->bool)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)(2 EXP (m:num)))
           ((real_abs:real->real)
           ((real_sub:real->real->real)
            ((real_of_num:num->real)(a:num))
           ((real_of_num:num->real)(2 EXP (n:num)))))))
           ((real_of_num:num->real)(2 EXP (m:num))) [45]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (K ALL_TAC)),26,44;
      (real_le:real->real->bool)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_mul:real->real->real)
       ((real_of_num:num->real)(2 EXP (m:num)))
      ((real_abs:real->real)
      ((real_sub:real->real->real) ((real_of_num:num->real)(a:num))
      ((real_of_num:num->real)(2 EXP (n:num)))))))
      ((real_of_num:num->real)(2 EXP (m:num)))
      ==> (real_of_num:num->real)(a:num) =
          (real_of_num:num->real)(2 EXP (n:num)) [46]
        by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC CONTRAPOS_CONV),26,45;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),26,46;
    (a:num) = 2 EXP (n:num)
    ==> (real_le:real->real->bool)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_mul:real->real->real)
         ((real_of_num:num->real)(2 EXP (m:num)))
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((real_of_num:num->real)(a:num))
        ((real_of_num:num->real)(2 EXP (n:num)))))))
        ((real_of_num:num->real)(2 EXP (m:num)))
    ==> (real_of_num:num->real)(a:num) =
        (real_of_num:num->real)(2 EXP (n:num)) [47]
    proof
      assume (a:num) = 2 EXP (n:num) [48];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),48;
    (real_le:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_mul:real->real->real)
     ((real_of_num:num->real)(2 EXP (m:num)))
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)(a:num))
    ((real_of_num:num->real)(2 EXP (n:num)))))))
    ((real_of_num:num->real)(2 EXP (m:num)))
    ==> (real_of_num:num->real)(a:num) =
        (real_of_num:num->real)(2 EXP (n:num)) [49] by MIZ3_HOL_BRANCHES [] 3 (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
  (SPECL [parse_term "a:num"; parse_term "2 EXP n"] LT_CASES)),3,25,47;
    (real_le:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (m:num))
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)(a:num))
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))))))
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (m:num))
    ==> (real_of_num:num->real)(a:num) =
        (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) [50]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_OF_NUM_POW]),49;
    (real_le:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_abs:real->real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (m:num))
    ((real_sub:real->real->real) ((real_of_num:num->real)(a:num))
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))))))
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (m:num))
    ==> (real_of_num:num->real)(a:num) =
        (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) [51]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_ABS_MUL; REAL_ABS_POW; REAL_ABS_NUM]),50;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_POW_ADD; GSYM REAL_SUB_LDISTRIB]),51;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let REAL_NDIV_LEMMA1b = Miz3_inline.prove
 (`!a m n. ~(&2 * abs(-- (&2 pow m * &a) - &2 pow (m + n)) <= &2 pow m)`,
  ("@binding:Library/calc_real.ml:84:4:REAL_NDIV_LEMMA1b:0", {miz|forall a m n.
    ~(&2 * abs (--(&2 pow m * &a) - &2 pow (m + n)) <= &2 pow m)
proof
  let a m n be num;
  &0 <= &a + &2 pow n [fact]
  proof
    &0 <= &2 [sufficient15] by REWRITE_TAC [REAL_POS];
    &0 <= &2 pow n [sufficient14] by MATCH_MP_TAC REAL_POW_LE, sufficient15;
    &0 <= &a /\ &0 <= &2 pow n [sufficient13] by REWRITE_TAC [REAL_POS], sufficient14;
  qed by MATCH_MP_TAC REAL_LE_ADD, sufficient13;
  exists y. &2 pow m < y /\ y <= &2 * &2 pow m * (&a + &2 pow n) [sufficient6]
  proof
    take (&2 * &2 pow m) * &1;
    thus &2 pow m < (&2 * &2 pow m) * &1 by REWRITE_TAC [REAL_MUL_RID; REAL_MUL_2; REAL_LT_ADDR; REAL_LT_POW2];
    thus (&2 * &2 pow m) * &1 <= &2 * &2 pow m * (&a + &2 pow n)
    proof
      &0 <= &2 * &2 pow m /\ &1 <= &a + &2 pow n [sufficient8]
      proof
        thus &0 <= &2 * &2 pow m
        proof
          &0 <= &2 [sufficient12] by REWRITE_TAC [REAL_POS];
          &0 <= &2 pow m [sufficient11] by MATCH_MP_TAC REAL_POW_LE, sufficient12;
          &0 <= &2 /\ &0 <= &2 pow m [sufficient10] by REWRITE_TAC [REAL_POS], sufficient11;
        qed by MATCH_MP_TAC REAL_LE_MUL, sufficient10;
        thus &1 <= &a + &2 pow n
        proof
          exists y. &1 <= y /\ y <= &a + &2 pow n [sufficient9]
          proof
            take &2 pow n;
          qed by REWRITE_TAC [REAL_LE_POW2; REAL_LE_ADDL; REAL_POS];
        qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient9;
      end;
      (&2 * &2 pow m) * &1 <= (&2 * &2 pow m) * (&a + &2 pow n) [sufficient7] by MATCH_MP_TAC REAL_LE_LMUL, sufficient8;
    qed by REWRITE_TAC [REAL_MUL_ASSOC], sufficient7;
  end;
  &2 pow m < &2 * &2 pow m * (&a + &2 pow n) [sufficient5] by MATCH_MP_TAC REAL_LTE_TRANS, sufficient6;
  ~(&2 * &2 pow m * abs (&a + &2 pow n) <= &2 pow m) [sufficient4] by ASM_REWRITE_TAC [real_abs; REAL_NOT_LE], fact, sufficient5;
  ~(&2 * abs (&2 pow m) * abs (&a + &2 pow n) <= &2 pow m) [sufficient3] by REWRITE_TAC [REAL_ABS_POW; REAL_ABS_NUM], sufficient4;
  ~(&2 * abs (&2 pow m * &a + &2 pow m * &2 pow n) <= &2 pow m) [sufficient2] by REWRITE_TAC [REAL_ABS_MUL; GSYM REAL_ADD_LDISTRIB], sufficient3;
  ~(&2 * abs (--(&2 pow m * &a + &2 pow (m + n))) <= &2 pow m) [sufficient] by REWRITE_TAC [REAL_ABS_NEG; REAL_POW_ADD], sufficient2;
qed by REWRITE_TAC [real_sub; GSYM REAL_NEG_ADD], sufficient;
|miz}));;

let REAL_NDIV_LEMMA2 = Miz3_inline.prove
 (`!a b m n. (?k. (b = &k) \/ (b = --(&k))) /\
             (abs(a) = &2 pow m) /\
             &2 * abs(a * b - &2 pow (m + n)) <= abs(a)
             ==> (a * b = &2 pow (m + n))`,
  ("@binding:Library/calc_real.ml:105:4:REAL_NDIV_LEMMA2:0", {miz|forall a b m n.
    (exists k. b = &k \/ b = -- &k) /\
    abs a = &2 pow m /\
    &2 * abs (a * b - &2 pow (m + n)) <= abs a
    ==> a * b = &2 pow (m + n)
proof
  let a b be real;
  let m n be num;
  now [first]
    let k be num;
    assume b = &k [hyp];
    thus abs a = &2 pow m /\ &2 * abs (a * b - &2 pow (m + n)) <= abs a
    ==> a * b = &2 pow (m + n)
    proof
      now [sufficient]
        assume abs a = &2 pow m [hyp2];
        thus &2 * abs (a * b - &2 pow (m + n)) <= abs a ==> a * b = &2 pow (m + n)
        proof
          &2 * abs (abs a * b - &2 pow (m + n)) <= abs (abs a)
          ==> abs a * b = &2 pow (m + n) [first2]
          proof
            &2 * abs (&2 pow m * &k - &2 pow (m + n)) <= &2 pow m
            ==> &2 pow m * &k = &2 pow (m + n) [sufficient3] by (DISCH_THEN ((o) SUBST1_TAC (MATCH_MP REAL_NDIV_LEMMA1a)) THEN REWRITE_TAC [REAL_POW_ADD]), hyp, hyp2;
            &2 * abs (&2 pow m * &k - &2 pow (m + n)) <= abs (&2 pow m)
            ==> &2 pow m * &k = &2 pow (m + n) [sufficient2] by REWRITE_TAC [REAL_ABS_NEG; REAL_ABS_POW; REAL_ABS_NUM; REAL_NEG_NEG], sufficient3;
          qed by ASM_REWRITE_TAC [REAL_MUL_LNEG; REAL_MUL_RNEG], hyp, hyp2, sufficient2;
          &2 * abs (--abs a * b - &2 pow (m + n)) <= abs (--abs a)
          ==> --abs a * b = &2 pow (m + n) [second]
          proof
            &2 * abs (--(&2 pow m * &k) - &2 pow (m + n)) <= abs (--(&2 pow m))
            ==> --(&2 pow m * &k) = &2 pow (m + n) [sufficient4] by REWRITE_TAC [REAL_ABS_NEG; REAL_ABS_POW; REAL_ABS_NUM; REAL_NEG_NEG; REAL_NDIV_LEMMA1b];
          qed by ASM_REWRITE_TAC [REAL_MUL_LNEG; REAL_MUL_RNEG], hyp, hyp2, sufficient4;
        qed by DISJ_CASES_THEN SUBST1_TAC
          (REAL_ARITH `(a = abs a) \/ (a = --(abs a))`), hyp, hyp2, first2, second;
      end;
    qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), hyp, sufficient;
  end;
  now [second2]
    let k be num;
    assume b = -- &k [hyp3];
    thus abs a = &2 pow m /\ &2 * abs (a * b - &2 pow (m + n)) <= abs a
    ==> a * b = &2 pow (m + n)
    proof
      now [sufficient5]
        assume abs a = &2 pow m [hyp4];
        thus &2 * abs (a * b - &2 pow (m + n)) <= abs a ==> a * b = &2 pow (m + n)
        proof
          &2 * abs (abs a * b - &2 pow (m + n)) <= abs (abs a)
          ==> abs a * b = &2 pow (m + n) [first3]
          proof
            &2 * abs (--(&2 pow m * &k) - &2 pow (m + n)) <= abs (&2 pow m)
            ==> --(&2 pow m * &k) = &2 pow (m + n) [sufficient6] by REWRITE_TAC [REAL_ABS_NEG; REAL_ABS_POW; REAL_ABS_NUM; REAL_NEG_NEG; REAL_NDIV_LEMMA1b];
          qed by ASM_REWRITE_TAC [REAL_MUL_LNEG; REAL_MUL_RNEG], hyp3, hyp4, sufficient6;
          &2 * abs (--abs a * b - &2 pow (m + n)) <= abs (--abs a)
          ==> --abs a * b = &2 pow (m + n) [second3]
          proof
            &2 * abs (&2 pow m * &k - &2 pow (m + n)) <= &2 pow m
            ==> &2 pow m * &k = &2 pow (m + n) [sufficient8] by (DISCH_THEN ((o) SUBST1_TAC (MATCH_MP REAL_NDIV_LEMMA1a)) THEN REWRITE_TAC [REAL_POW_ADD]), hyp3, hyp4;
            &2 * abs (-- --(&2 pow m * &k) - &2 pow (m + n)) <= abs (--(&2 pow m))
            ==> -- --(&2 pow m * &k) = &2 pow (m + n) [sufficient7] by REWRITE_TAC [REAL_ABS_NEG; REAL_ABS_POW; REAL_ABS_NUM; REAL_NEG_NEG], sufficient8;
          qed by ASM_REWRITE_TAC [REAL_MUL_LNEG; REAL_MUL_RNEG], hyp3, hyp4, sufficient7;
        qed by DISJ_CASES_THEN SUBST1_TAC
          (REAL_ARITH `(a = abs a) \/ (a = --(abs a))`), hyp3, hyp4, first3, second3;
      end;
    qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), hyp3, sufficient5;
  end;
qed by DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC), first, second2;
|miz}));;

let REAL_NDIV_LEMMA3 = Miz3_inline.prove
 (`!a b m n. m <= n /\
             (?k. (b = &k) \/ (b = --(&k))) /\
             (abs(a) = &2 pow m) /\
             &2 * abs(a * b - &2 pow n) <= abs(a)
             ==> (a * b = &2 pow n)`,
  ("@binding:Library/calc_real.ml:120:4:REAL_NDIV_LEMMA3:0", {miz|!(a:real) (b:real) (m:num) (n:num).
    (m:num) <= (n:num) /\
    (?(k:num).
         (b:real) = (real_of_num:num->real)(k:num) \/
         (b:real) =
         (real_neg:real->real) ((real_of_num:num->real)(k:num))) /\
    (real_abs:real->real) (a:real) =
    (real_pow:real->num->real) ((real_of_num:num->real)2) (m:num) /\
    (real_le:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) (a:real) (b:real))
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)))))
    ((real_abs:real->real) (a:real))
    ==> (real_mul:real->real->real) (a:real) (b:real) =
        (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) [1]
proof
  !(m:num) (n:num) (a:real) (b:real).
      (m:num) <= (n:num) /\
      (?(k:num).
           (b:real) = (real_of_num:num->real)(k:num) \/
           (b:real) =
           (real_neg:real->real) ((real_of_num:num->real)(k:num))) /\
      (real_abs:real->real) (a:real) =
      (real_pow:real->num->real) ((real_of_num:num->real)2) (m:num) /\
      (real_le:real->real->bool)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) (a:real) (b:real))
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)))))
      ((real_abs:real->real) (a:real))
      ==> (real_mul:real->real->real) (a:real) (b:real) =
          (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) [2]
  proof
    let m n be num;
    let a b be real;
    (m:num) <= (n:num)
    ==> (?(k:num).
             (b:real) = (real_of_num:num->real)(k:num) \/
             (b:real) =
             (real_neg:real->real) ((real_of_num:num->real)(k:num))) /\
        (real_abs:real->real) (a:real) =
        (real_pow:real->num->real) ((real_of_num:num->real)2) (m:num) /\
        (real_le:real->real->bool)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_abs:real->real)
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) (a:real) (b:real))
        ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)))))
        ((real_abs:real->real) (a:real))
    ==> (real_mul:real->real->real) (a:real) (b:real) =
        (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) [3]
    proof
      assume (m:num) <= (n:num) [4];
      !(d:num).
          (?(k:num).
               (b:real) = (real_of_num:num->real)(k:num) \/
               (b:real) =
               (real_neg:real->real) ((real_of_num:num->real)(k:num))) /\
          (real_abs:real->real) (a:real) =
          (real_pow:real->num->real) ((real_of_num:num->real)2) (m:num) /\
          (real_le:real->real->bool)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) (a:real) (b:real))
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          ((m:num) + (d:num))))))
          ((real_abs:real->real) (a:real))
          ==> (real_mul:real->real->real) (a:real) (b:real) =
              (real_pow:real->num->real) ((real_of_num:num->real)2)
              ((m:num) + (d:num)) [5]
      proof
        let d be num;
      qed from REWRITE_TAC [REAL_NDIV_LEMMA2];
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) (CHOOSE_THEN SUBST1_TAC) (REWRITE_RULE [LE_EXISTS]))),4,5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Surely there is already an efficient way to do this...                    *)
(* ------------------------------------------------------------------------- *)

let log2 =                              (*** least p >= 0 with x <= 2^p ***)
  let rec log2 x y =
    if x </ num 1 then y
    else log2 (quo_num x (num 2)) (y +/ num 1) in
  fun x -> log2 (x -/ num 1) (num 0);;

(* ------------------------------------------------------------------------- *)
(* Theorems justifying the steps.                                            *)
(* ------------------------------------------------------------------------- *)

let REALCALC_DOWNGRADE = Miz3_inline.prove
 (`(SUC d0 = d) ==>
   (n + d = n0) ==>
   abs(a - &2 pow n0 * x) < &1 ==>
   abs((&2 pow d) * b - a) <= &2 pow d0 ==>
   abs(b - &2 pow n * x) < &1`,
  ("@binding:Library/calc_real.ml:145:4:REALCALC_DOWNGRADE:0", {miz|parameter n0 d d0 n be num;
parameter a b x be real;
SUC d0 = d
==> n + d = n0
==> abs (a - &2 pow n0 * x) < &1
==> abs (&2 pow d * b - a) <= &2 pow d0
==> abs (b - &2 pow n * x) < &1
proof
  abs (a - &2 pow (n + SUC d0) * x) < &1
  ==> abs (&2 pow SUC d0 * b - a) <= &2 pow d0
  ==> abs (b - &2 pow n * x) < &1 [sufficient2]
  proof
    assume abs (a - &2 pow (n + SUC d0) * x) < &1 [hyp];
    assume abs (&2 pow SUC d0 * b - a) <= &2 pow d0 [hyp2];
    exists x'. &0 < x' /\ x' * abs (b - &2 pow n * x) < x' * &1 [sufficient3]
    proof
      take &2 pow SUC d0;
      thus &0 < &2 pow SUC d0
      proof
        &0 < &2 [sufficient18] by REAL_ARITH_TAC, hyp, hyp2;
      qed by MATCH_MP_TAC REAL_POW_LT, sufficient18;
      thus &2 pow SUC d0 * abs (b - &2 pow n * x) < &2 pow SUC d0 * &1
      proof
        exists y.
            abs (&2 pow SUC d0 * b - &2 pow SUC d0 * &2 pow n * x) < y /\
            y <= &2 pow SUC d0 [sufficient5]
        proof
          take &2 pow d0 + &2 pow d0;
          thus abs (&2 pow SUC d0 * b - &2 pow SUC d0 * &2 pow n * x) <
          &2 pow d0 + &2 pow d0
          proof
            exists x'.
                abs (x' - &2 pow SUC d0 * &2 pow n * x) +
                abs (&2 pow SUC d0 * b - x') <
                &2 pow d0 + &2 pow d0 [sufficient6]
            proof
              take a;
              exists y. abs (a - &2 pow SUC d0 * &2 pow n * x) < y /\ y <= &2 pow d0 [sufficient9]
              proof
                take &1;
                &1 <= &2 pow 0 [base] by REWRITE_TAC [real_pow; REAL_LE_REFL];
                now [step]
                  let d0' be num;
                  assume &1 <= &2 pow d0' [hyp3];
                  thus &1 <= &2 pow SUC d0'
                  proof
                    exists y. &1 <= y /\ y <= &2 * &2 pow d0' [sufficient15]
                    proof
                      take &1 + &1;
                      &1 <= &1 + &1 /\ &1 + &1 <= &2 pow d0' + &2 pow d0' [sufficient16]
                      proof
                        thus &1 <= &1 + &1 by REAL_ARITH_TAC, hyp, hyp2, hyp3;
                        thus &1 + &1 <= &2 pow d0' + &2 pow d0'
                        proof
                          &1 <= &2 pow d0' /\ &1 <= &2 pow d0' [sufficient17] by ASM_REWRITE_TAC [], hyp3;
                        qed by MATCH_MP_TAC REAL_LE_ADD2, sufficient17;
                      end;
                    qed by REWRITE_TAC [REAL_MUL_2], sufficient16;
                    &1 <= &2 * &2 pow d0' [sufficient14] by MATCH_MP_TAC REAL_LE_TRANS, sufficient15;
                  qed by REWRITE_TAC [real_pow; REAL_LE_REFL], sufficient14;
                end;
                forall d0. &1 <= &2 pow d0 [sufficient13] by INDUCT_TAC, base, step;
                &1 <= &2 pow d0 [sufficient12] by SPEC_TAC (`d0:num`, `d0:num`), hyp, hyp2, sufficient13;
                abs (a - &2 pow (n + SUC d0) * x) < &1 /\ &1 <= &2 pow d0 [sufficient11] by ASM_REWRITE_TAC [], hyp, hyp2, sufficient12;
                abs (a - &2 pow (SUC d0 + n) * x) < &1 /\ &1 <= &2 pow d0 [sufficient10] by ONCE_REWRITE_TAC [ADD_SYM], sufficient11;
              qed by REWRITE_TAC [REAL_MUL_ASSOC; GSYM REAL_POW_ADD], sufficient10;
              abs (a - &2 pow SUC d0 * &2 pow n * x) < &2 pow d0 [sufficient8] by MATCH_MP_TAC REAL_LTE_TRANS, sufficient9;
              abs (a - &2 pow SUC d0 * &2 pow n * x) < &2 pow d0 /\
              abs (&2 pow SUC d0 * b - a) <= &2 pow d0 [sufficient7] by ASM_REWRITE_TAC [], hyp, hyp2, sufficient8;
            qed by MATCH_MP_TAC REAL_LTE_ADD2, sufficient7;
          qed by MATCH_MP_TAC REAL_ABS_TRIANGLE_LEMMA, sufficient6;
          thus &2 pow d0 + &2 pow d0 <= &2 pow SUC d0 by REWRITE_TAC [real_pow; GSYM REAL_MUL_2; REAL_LE_REFL];
        end;
        abs (&2 pow SUC d0 * b - &2 pow SUC d0 * &2 pow n * x) < &2 pow SUC d0 [sufficient4] by MATCH_MP_TAC REAL_LTE_TRANS, sufficient5;
      qed by REWRITE_TAC [REAL_ABS_LEMMA; REAL_MUL_RID; REAL_SUB_LDISTRIB], sufficient4;
    end;
  qed by MATCH_MP_TAC REAL_LT_LCANCEL_IMP, sufficient3;
  n + SUC d0 = n0
  ==> abs (a - &2 pow n0 * x) < &1
  ==> abs (&2 pow SUC d0 * b - a) <= &2 pow d0
  ==> abs (b - &2 pow n * x) < &1 [sufficient] by DISCH_THEN ((o) SUBST1_TAC SYM), sufficient2;
qed by DISCH_THEN ((o) SUBST1_TAC SYM), sufficient;
|miz}));;

let REALCALC_INT = Miz3_inline.prove
 (`abs((&2 pow n) * a - (&2 pow n) * a) < &1`,
  ("@binding:Library/calc_real.ml:173:4:REALCALC_INT:0", {miz|parameter n be num;
parameter a be real;
abs (&2 pow n * a - &2 pow n * a) < &1 by REWRITE_TAC [REAL_SUB_REFL; REAL_ABS_0; REAL_LT_01];
|miz}));;

let REALCALC_NEG = Miz3_inline.prove
 (`abs(a - (&2 pow n) * x) < &1
   ==> abs(--a - (&2 pow n) * --x) < &1`,
  ("@binding:Library/calc_real.ml:177:4:REALCALC_NEG:0", {miz|parameter a x be real;
parameter n be num;
abs (a - &2 pow n * x) < &1 ==> abs (--a - &2 pow n * --x) < &1 by REWRITE_TAC [real_sub; GSYM REAL_NEG_ADD; REAL_ABS_NEG; REAL_MUL_RNEG];
|miz}));;

let REALCALC_ABS = Miz3_inline.prove
 (`abs(a - &2 pow n * x) < &1
   ==> abs(abs(a) - &2 pow n * abs(x)) < &1`,
  ("@binding:Library/calc_real.ml:183:4:REALCALC_ABS:0", {miz|parameter a x be real;
parameter n be num;
abs (a - &2 pow n * x) < &1 ==> abs (abs a - &2 pow n * abs x) < &1
proof
  assume abs (a - &2 pow n * x) < &1 [hyp];
  exists y. abs (abs a - abs (&2 pow n * x)) <= y /\ y < &1 [sufficient2]
  proof
    take abs (a - &2 pow n * x);
  qed by ASM_REWRITE_TAC [REAL_ABS_SUB_ABS], hyp;
  abs (abs a - abs (&2 pow n * x)) < &1 [sufficient] by MATCH_MP_TAC REAL_LET_TRANS, sufficient2;
qed by REWRITE_TAC [REAL_ABS_LEMMA], sufficient;
|miz}));;

let REALCALC_INV_LEMMA = Miz3_inline.prove
 (`(?m. (b = &m) \/ (b = --(&m))) /\
   (?m. (a = &m) \/ (a = --(&m))) /\
   SUC(n + k) <= (2 * e) /\
   &2 pow e <= abs(a) /\
   abs(a - &2 pow k * x) < &1 /\
   &2 * abs(a * b - &2 pow (n + k)) <= abs(a)
   ==> abs(b - &2 pow n * inv(x)) < &1`,
  ("@binding:Library/calc_real.ml:191:4:REALCALC_INV_LEMMA:0", {miz|parameter e k n be num;
parameter a b x be real;
(?(m:num).
     (b:real) = (real_of_num:num->real)(m:num) \/
     (b:real) = (real_neg:real->real) ((real_of_num:num->real)(m:num))) /\
(?(m:num).
     (a:real) = (real_of_num:num->real)(m:num) \/
     (a:real) = (real_neg:real->real) ((real_of_num:num->real)(m:num))) /\
(SUC:num->num) ((n:num) + (k:num)) <= 2 * (e:num) /\
(real_le:real->real->bool)
((real_pow:real->num->real) ((real_of_num:num->real)2) (e:num))
((real_abs:real->real) (a:real)) /\
(real_lt:real->real->bool)
((real_abs:real->real)
((real_sub:real->real->real) (a:real)
((real_mul:real->real->real)
 ((real_pow:real->num->real) ((real_of_num:num->real)2) (k:num))
(x:real))))
((real_of_num:num->real)1) /\
(real_le:real->real->bool)
((real_mul:real->real->real) ((real_of_num:num->real)2)
((real_abs:real->real)
((real_sub:real->real->real)
 ((real_mul:real->real->real) (a:real) (b:real))
((real_pow:real->num->real) ((real_of_num:num->real)2)
((n:num) + (k:num))))))
((real_abs:real->real) (a:real))
==> (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (b:real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_inv:real->real) (x:real)))))
    ((real_of_num:num->real)1) [1]
proof
  (real_le:real->real->bool)
  ((real_mul:real->real->real) ((real_of_num:num->real)2)
  ((real_abs:real->real)
  ((real_sub:real->real->real)
   ((real_mul:real->real->real) (a:real) (b:real))
  ((real_pow:real->num->real) ((real_of_num:num->real)2)
  ((n:num) + (k:num))))))
  ((real_abs:real->real) (a:real))
  ==> (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (a:real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (k:num))
      (x:real))))
      ((real_of_num:num->real)1)
  ==> (real_le:real->real->bool)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (e:num))
      ((real_abs:real->real) (a:real))
  ==> (SUC:num->num) ((n:num) + (k:num)) <= 2 * (e:num)
  ==> (?(m:num).
           (a:real) = (real_of_num:num->real)(m:num) \/
           (a:real) =
           (real_neg:real->real) ((real_of_num:num->real)(m:num)))
  ==> (?(m:num).
           (b:real) = (real_of_num:num->real)(m:num) \/
           (b:real) =
           (real_neg:real->real) ((real_of_num:num->real)(m:num)))
  ==> (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (b:real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((real_inv:real->real) (x:real)))))
      ((real_of_num:num->real)1) [2]
  proof
    assume (real_le:real->real->bool)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_abs:real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) (a:real) (b:real))
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           ((n:num) + (k:num))))))
           ((real_abs:real->real) (a:real)) [3];
    assume (real_lt:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (a:real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (k:num))
           (x:real))))
           ((real_of_num:num->real)1) [4];
    assume (real_le:real->real->bool)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (e:num))
           ((real_abs:real->real) (a:real)) [5];
    assume (SUC:num->num) ((n:num) + (k:num)) <= 2 * (e:num) [6];
    assume ?(m:num).
               (a:real) = (real_of_num:num->real)(m:num) \/
               (a:real) =
               (real_neg:real->real) ((real_of_num:num->real)(m:num)) [7];
    assume ?(m:num).
               (b:real) = (real_of_num:num->real)(m:num) \/
               (b:real) =
               (real_neg:real->real) ((real_of_num:num->real)(m:num)) [8];
    (real_le:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)0) (b:real))
    ((real_pow:real->num->real) ((real_of_num:num->real)2)
    ((n:num) + (k:num))))))
    ((real_abs:real->real) ((real_of_num:num->real)0))
    ==> (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((real_of_num:num->real)0)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (k:num))
        (x:real))))
        ((real_of_num:num->real)1)
    ==> (real_le:real->real->bool)
        ((real_pow:real->num->real) ((real_of_num:num->real)2) (e:num))
        ((real_abs:real->real) ((real_of_num:num->real)0))
    ==> (SUC:num->num) ((n:num) + (k:num)) <= 2 * (e:num)
    ==> (?(m:num).
             (real_of_num:num->real)0 = (real_of_num:num->real)(m:num) \/
             (real_of_num:num->real)0 =
             (real_neg:real->real) ((real_of_num:num->real)(m:num)))
    ==> (F:bool) [9]
    proof
      assume (real_le:real->real->bool)
             ((real_mul:real->real->real) ((real_of_num:num->real)2)
             ((real_abs:real->real)
             ((real_sub:real->real->real)
              ((real_mul:real->real->real) ((real_of_num:num->real)0)
              (b:real))
             ((real_pow:real->num->real) ((real_of_num:num->real)2)
             ((n:num) + (k:num))))))
             ((real_abs:real->real) ((real_of_num:num->real)0)) [10];
      assume (real_lt:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)0)
             ((real_mul:real->real->real)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (k:num))
             (x:real))))
             ((real_of_num:num->real)1) [11];
      assume (real_le:real->real->bool)
             ((real_pow:real->num->real) ((real_of_num:num->real)2)
             (e:num))
             ((real_abs:real->real) ((real_of_num:num->real)0)) [12];
      assume (SUC:num->num) ((n:num) + (k:num)) <= 2 * (e:num) [13];
      assume ?(m:num).
                 (real_of_num:num->real)0 =
                 (real_of_num:num->real)(m:num) \/
                 (real_of_num:num->real)0 =
                 (real_neg:real->real) ((real_of_num:num->real)(m:num)) [14];
      (real_le:real->real->bool)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (e:num))
      ((real_abs:real->real) ((real_of_num:num->real)0))
      ==> (F:bool) [15]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [REAL_ABS_0; GSYM REAL_NOT_LT; REAL_LT_POW2]),8,14,13,11,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "&2 pow e <= abs(&0)")),8,14,13,12,11,10,15;
    ~((a:real) = (real_of_num:num->real)0) [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),8,7,6,5,4,3,9;
    ~((a:real) = (real_of_num:num->real)0)
    ==> (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (b:real)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (n:num))
        ((real_inv:real->real) (x:real)))))
        ((real_of_num:num->real)1) [17]
    proof
      assume ~((a:real) = (real_of_num:num->real)0) [18];
      ~((a:real) = (real_of_num:num->real)0)
      ==> (real_le:real->real->bool)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) (a:real) (b:real))
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          ((n:num) + (k:num))))))
          ((real_abs:real->real) (a:real))
      ==> (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (a:real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (k:num))
          ((real_of_num:num->real)0))))
          ((real_of_num:num->real)1)
      ==> (F:bool) [19]
      proof
        assume ~((a:real) = (real_of_num:num->real)0) [20];
        assume (real_le:real->real->bool)
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_abs:real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real) (a:real) (b:real))
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               ((n:num) + (k:num))))))
               ((real_abs:real->real) (a:real)) [21];
        assume (real_lt:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (a:real)
               ((real_mul:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (k:num))
               ((real_of_num:num->real)0))))
               ((real_of_num:num->real)1) [22];
        (real_le:real->real->bool) ((real_of_num:num->real)1)
        ((real_pow:real->num->real) ((real_of_num:num->real)2) (e:num)) /\
        (real_le:real->real->bool)
        ((real_pow:real->num->real) ((real_of_num:num->real)2) (e:num))
        ((real_abs:real->real) (a:real)) [23]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_LE_POW2]),8,7,6,5,21,20;
        ?(y:real).
            (real_le:real->real->bool) ((real_of_num:num->real)1)
            (y:real) /\
            (real_le:real->real->bool) (y:real)
            ((real_abs:real->real) (a:real)) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&2 pow e")),8,7,6,5,21,20,23;
        (real_le:real->real->bool) ((real_of_num:num->real)1)
        ((real_abs:real->real) (a:real)) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),8,7,6,5,21,20,24;
        (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (a:real)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (k:num))
        ((real_of_num:num->real)0))))
        ((real_of_num:num->real)1)
        ==> (F:bool) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_RZERO; REAL_SUB_RZERO; REAL_NOT_LT]),8,7,6,5,21,20,25;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "abs(a - &2 pow k * &0) < &1")),8,7,6,5,22,21,20,26;
      ~((x:real) = (real_of_num:num->real)0) [27]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),8,7,6,5,4,3,18,19;
      ~((x:real) = (real_of_num:num->real)0)
      ==> (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (b:real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num))
          ((real_inv:real->real) (x:real)))))
          ((real_of_num:num->real)1) [28]
      proof
        assume ~((x:real) = (real_of_num:num->real)0) [29];
        !(m:num).
            ~((x:real) = (real_of_num:num->real)0)
            ==> ~((real_of_num:num->real)(m:num) =
                  (real_of_num:num->real)0)
            ==> (real_le:real->real->bool)
                ((real_mul:real->real->real) ((real_of_num:num->real)2)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(m:num))
                 (b:real))
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                ((n:num) + (k:num))))))
                ((real_abs:real->real)
                ((real_of_num:num->real)(m:num)))
            ==> (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((real_of_num:num->real)(m:num))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (k:num))
                (x:real))))
                ((real_of_num:num->real)1)
            ==> (real_le:real->real->bool)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (e:num))
                ((real_abs:real->real)
                ((real_of_num:num->real)(m:num)))
            ==> (SUC:num->num) ((n:num) + (k:num)) <= 2 * (e:num)
            ==> (?(m':num).
                     (real_of_num:num->real)(m:num) =
                     (real_of_num:num->real)(m':num) \/
                     (real_of_num:num->real)(m:num) =
                     (real_neg:real->real)
                     ((real_of_num:num->real)(m':num)))
            ==> (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((real_of_num:num->real)(2 EXP (e:num)))
                ((real_of_num:num->real)1))
                ((real_abs:real->real)
                ((real_of_num:num->real)(m:num))) \/
                (real_of_num:num->real)(2 EXP (e:num)) =
                (real_abs:real->real) ((real_of_num:num->real)(m:num)) [30]
        proof
          let m be num;
          assume ~((x:real) = (real_of_num:num->real)0) [31];
          assume ~((real_of_num:num->real)(m:num) =
                   (real_of_num:num->real)0) [32];
          assume (real_le:real->real->bool)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)2)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)(m:num))
                  (b:real))
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 ((n:num) + (k:num))))))
                 ((real_abs:real->real)
                 ((real_of_num:num->real)(m:num))) [33];
          assume (real_lt:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)(m:num))
                 ((real_mul:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)2)
                  (k:num))
                 (x:real))))
                 ((real_of_num:num->real)1) [34];
          assume (real_le:real->real->bool)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (e:num))
                 ((real_abs:real->real)
                 ((real_of_num:num->real)(m:num))) [35];
          assume (SUC:num->num) ((n:num) + (k:num)) <= 2 * (e:num) [36];
          assume ?(m':num).
                     (real_of_num:num->real)(m:num) =
                     (real_of_num:num->real)(m':num) \/
                     (real_of_num:num->real)(m:num) =
                     (real_neg:real->real)
                     ((real_of_num:num->real)(m':num)) [37];
          ~((x:real) = (real_of_num:num->real)0)
          ==> ~((real_of_num:num->real)(m:num) =
                (real_of_num:num->real)0)
          ==> (real_le:real->real->bool)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_abs:real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real)
                ((real_of_num:num->real)(m:num))
               (b:real))
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              ((n:num) + (k:num))))))
              ((real_of_num:num->real)(m:num))
          ==> (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real)
               ((real_of_num:num->real)(m:num))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (k:num))
              (x:real))))
              ((real_of_num:num->real)1)
          ==> (real_le:real->real->bool)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (e:num))
              ((real_of_num:num->real)(m:num))
          ==> (real_le:real->real->bool)
              ((real_add:real->real->real)
               ((real_of_num:num->real)(2 EXP (e:num)))
              ((real_of_num:num->real)1))
              ((real_of_num:num->real)(m:num)) \/
              (real_of_num:num->real)(2 EXP (e:num)) =
              (real_of_num:num->real)(m:num) [38]
          proof
            assume ~((x:real) = (real_of_num:num->real)0) [39];
            assume ~((real_of_num:num->real)(m:num) =
                     (real_of_num:num->real)0) [40];
            assume (real_le:real->real->bool)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)(m:num))
                    (b:real))
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)2)
                   ((n:num) + (k:num))))))
                   ((real_of_num:num->real)(m:num)) [41];
            assume (real_lt:real->real->bool)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real)
                    ((real_of_num:num->real)(m:num))
                   ((real_mul:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    (k:num))
                   (x:real))))
                   ((real_of_num:num->real)1) [42];
            assume (real_le:real->real->bool)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)2)
                   (e:num))
                   ((real_of_num:num->real)(m:num)) [43];
            2 EXP (e:num) <= (m:num) [44]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_POW]),8,37,36,43,42,41,40,39;
            2 EXP (e:num) + 1 <= (m:num) \/ 2 EXP (e:num) = (m:num) [45]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ADD1; LE_SUC_LT; GSYM LE_LT]),8,37,36,43,42,41,40,39,44;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_LE; REAL_OF_NUM_EQ]),8,37,36,43,42,41,40,39,45;
          (real_le:real->real->bool)
          ((real_add:real->real->real)
           ((real_of_num:num->real)(2 EXP (e:num)))
          ((real_of_num:num->real)1))
          ((real_of_num:num->real)(m:num)) \/
          (real_of_num:num->real)(2 EXP (e:num)) =
          (real_of_num:num->real)(m:num) [46]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [REAL_ABS_NEG; REAL_ABS_NUM])),8,37,36,35,34,33,32,31,38;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_NEG; REAL_ABS_NUM]),8,37,36,35,34,33,32,31,46;
        !(m:num).
            ~((x:real) = (real_of_num:num->real)0)
            ==> ~((real_neg:real->real)
                  ((real_of_num:num->real)(m:num)) =
                  (real_of_num:num->real)0)
            ==> (real_le:real->real->bool)
                ((real_mul:real->real->real) ((real_of_num:num->real)2)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_neg:real->real)
                  ((real_of_num:num->real)(m:num)))
                 (b:real))
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                ((n:num) + (k:num))))))
                ((real_abs:real->real)
                ((real_neg:real->real)
                ((real_of_num:num->real)(m:num))))
            ==> (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(m:num)))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (k:num))
                (x:real))))
                ((real_of_num:num->real)1)
            ==> (real_le:real->real->bool)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (e:num))
                ((real_abs:real->real)
                ((real_neg:real->real)
                ((real_of_num:num->real)(m:num))))
            ==> (SUC:num->num) ((n:num) + (k:num)) <= 2 * (e:num)
            ==> (?(m':num).
                     (real_neg:real->real)
                     ((real_of_num:num->real)(m:num)) =
                     (real_of_num:num->real)(m':num) \/
                     (real_neg:real->real)
                     ((real_of_num:num->real)(m:num)) =
                     (real_neg:real->real)
                     ((real_of_num:num->real)(m':num)))
            ==> (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((real_of_num:num->real)(2 EXP (e:num)))
                ((real_of_num:num->real)1))
                ((real_abs:real->real)
                ((real_neg:real->real)
                ((real_of_num:num->real)(m:num)))) \/
                (real_of_num:num->real)(2 EXP (e:num)) =
                (real_abs:real->real)
                ((real_neg:real->real)
                ((real_of_num:num->real)(m:num))) [47]
        proof
          let m be num;
          assume ~((x:real) = (real_of_num:num->real)0) [48];
          assume ~((real_neg:real->real)
                   ((real_of_num:num->real)(m:num)) =
                   (real_of_num:num->real)0) [49];
          assume (real_le:real->real->bool)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)2)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_neg:real->real)
                   ((real_of_num:num->real)(m:num)))
                  (b:real))
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 ((n:num) + (k:num))))))
                 ((real_abs:real->real)
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(m:num)))) [50];
          assume (real_lt:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real)
                  ((real_neg:real->real)
                  ((real_of_num:num->real)(m:num)))
                 ((real_mul:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)2)
                  (k:num))
                 (x:real))))
                 ((real_of_num:num->real)1) [51];
          assume (real_le:real->real->bool)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (e:num))
                 ((real_abs:real->real)
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(m:num)))) [52];
          assume (SUC:num->num) ((n:num) + (k:num)) <= 2 * (e:num) [53];
          assume ?(m':num).
                     (real_neg:real->real)
                     ((real_of_num:num->real)(m:num)) =
                     (real_of_num:num->real)(m':num) \/
                     (real_neg:real->real)
                     ((real_of_num:num->real)(m:num)) =
                     (real_neg:real->real)
                     ((real_of_num:num->real)(m':num)) [54];
          ~((x:real) = (real_of_num:num->real)0)
          ==> ~((real_neg:real->real) ((real_of_num:num->real)(m:num)) =
                (real_of_num:num->real)0)
          ==> (real_le:real->real->bool)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_abs:real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real)
                ((real_neg:real->real)
                ((real_of_num:num->real)(m:num)))
               (b:real))
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              ((n:num) + (k:num))))))
              ((real_of_num:num->real)(m:num))
          ==> (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real)
               ((real_neg:real->real) ((real_of_num:num->real)(m:num)))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (k:num))
              (x:real))))
              ((real_of_num:num->real)1)
          ==> (real_le:real->real->bool)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (e:num))
              ((real_of_num:num->real)(m:num))
          ==> (real_le:real->real->bool)
              ((real_add:real->real->real)
               ((real_of_num:num->real)(2 EXP (e:num)))
              ((real_of_num:num->real)1))
              ((real_of_num:num->real)(m:num)) \/
              (real_of_num:num->real)(2 EXP (e:num)) =
              (real_of_num:num->real)(m:num) [55]
          proof
            assume ~((x:real) = (real_of_num:num->real)0) [56];
            assume ~((real_neg:real->real)
                     ((real_of_num:num->real)(m:num)) =
                     (real_of_num:num->real)0) [57];
            assume (real_le:real->real->bool)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_neg:real->real)
                     ((real_of_num:num->real)(m:num)))
                    (b:real))
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)2)
                   ((n:num) + (k:num))))))
                   ((real_of_num:num->real)(m:num)) [58];
            assume (real_lt:real->real->bool)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real)
                    ((real_neg:real->real)
                    ((real_of_num:num->real)(m:num)))
                   ((real_mul:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    (k:num))
                   (x:real))))
                   ((real_of_num:num->real)1) [59];
            assume (real_le:real->real->bool)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)2)
                   (e:num))
                   ((real_of_num:num->real)(m:num)) [60];
            2 EXP (e:num) <= (m:num) [61]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_POW]),8,54,53,60,59,58,57,56;
            2 EXP (e:num) + 1 <= (m:num) \/ 2 EXP (e:num) = (m:num) [62]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ADD1; LE_SUC_LT; GSYM LE_LT]),8,54,53,60,59,58,57,56,61;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_LE; REAL_OF_NUM_EQ]),8,54,53,60,59,58,57,56,62;
          (real_le:real->real->bool)
          ((real_add:real->real->real)
           ((real_of_num:num->real)(2 EXP (e:num)))
          ((real_of_num:num->real)1))
          ((real_of_num:num->real)(m:num)) \/
          (real_of_num:num->real)(2 EXP (e:num)) =
          (real_of_num:num->real)(m:num) [63]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [REAL_ABS_NEG; REAL_ABS_NUM])),8,54,53,52,51,50,49,48,55;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_NEG; REAL_ABS_NUM]),8,54,53,52,51,50,49,48,63;
        (real_le:real->real->bool)
        ((real_add:real->real->real)
         ((real_of_num:num->real)(2 EXP (e:num)))
        ((real_of_num:num->real)1))
        ((real_abs:real->real) (a:real)) \/
        (real_of_num:num->real)(2 EXP (e:num)) =
        (real_abs:real->real) (a:real) [64]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (FIRST_ASSUM (CHOOSE_THEN (DISJ_CASES_THEN SUBST_ALL_TAC))),8,7,6,5,4,3,18,29,30,47;
        (real_le:real->real->bool)
        ((real_add:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (e:num))
        ((real_of_num:num->real)1))
        ((real_abs:real->real) (a:real)) \/
        (real_pow:real->num->real) ((real_of_num:num->real)2) (e:num) =
        (real_abs:real->real) (a:real) [65]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_POW]),8,7,6,5,4,3,18,29,64;
        (real_le:real->real->bool)
        ((real_add:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (e:num))
        ((real_of_num:num->real)1))
        ((real_abs:real->real) (a:real))
        ==> (real_lt:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real) (b:real)
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)2)
             (n:num))
            ((real_inv:real->real) (x:real)))))
            ((real_of_num:num->real)1) [66]
        proof
          assume (real_le:real->real->bool)
                 ((real_add:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)2)
                  (e:num))
                 ((real_of_num:num->real)1))
                 ((real_abs:real->real) (a:real)) [67];
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)2) [68]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),8,7,6,4,3,18,29,67;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)2) /\
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_abs:real->real) (a:real)) [69]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM REAL_ABS_NZ]),8,7,6,4,3,18,29,67,68;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_abs:real->real) (a:real))) [70]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_MUL),8,7,6,4,3,18,29,67,69;
          ~((F:bool) /\ ~((n:num) = 0)) [71]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC []),8,7,6,4,3,18,29,67;
          ~((real_of_num:num->real)2 = (real_of_num:num->real)0 /\
            ~((n:num) = 0)) [72]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (RAND_CONV (LAND_CONV REAL_INT_EQ_CONV))),8,7,6,4,3,18,29,67,71;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_abs:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))) [73]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_ABS_NZ; REAL_POW_EQ_0]),8,7,6,4,3,18,29,67,72;
          (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)1)
           (a:real))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (k:num))
          (x:real))))
          ((real_of_num:num->real)1) [74]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_MUL_LID]),8,7,6,4,3,18,29,67;
          (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real)
            ((real_mul:real->real->real) (x:real)
            ((real_inv:real->real) (x:real)))
           (a:real))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (k:num))
          (x:real))))
          ((real_of_num:num->real)1) [75]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP REAL_MUL_RINV th])),8,7,6,4,3,18,29,67,74;
          (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) (x:real)
           ((real_mul:real->real->real)
            ((real_inv:real->real) (x:real))
           (a:real)))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (k:num))
          (x:real))))
          ((real_of_num:num->real)1) [76]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_ASSOC]),8,7,6,4,3,18,29,67,75;
          (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real)
            ((real_mul:real->real->real)
             ((real_inv:real->real) (x:real))
            (a:real))
           (x:real))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (k:num))
          (x:real))))
          ((real_of_num:num->real)1) [77]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) ((o) LAND_CONV RAND_CONV) LAND_CONV) [REAL_MUL_SYM]),8,7,6,4,3,18,29,67,76;
          (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (k:num))
           (x:real))
          ((real_mul:real->real->real)
           ((real_mul:real->real->real)
            ((real_inv:real->real) (x:real))
           (a:real))
          (x:real))))
          ((real_of_num:num->real)1) [78]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ABS_SUB]),8,7,6,4,3,18,29,67,77;
          (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (k:num))
           ((real_mul:real->real->real)
            ((real_inv:real->real) (x:real))
           (a:real)))
          (x:real)))
          ((real_of_num:num->real)1) [79]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_SUB_RDISTRIB]),8,7,6,4,3,18,29,67,78;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_abs:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))) /\
          (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (k:num))
           ((real_mul:real->real->real)
            ((real_inv:real->real) (x:real))
           (a:real)))
          (x:real)))
          ((real_of_num:num->real)1) [80]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,7,6,4,3,18,29,67,73,79;
          (real_lt:real->real->bool)
          ((real_mul:real->real->real)
           ((real_abs:real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num)))
          ((real_abs:real->real)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (k:num))
           ((real_mul:real->real->real)
            ((real_inv:real->real) (x:real))
           (a:real)))
          (x:real))))
          ((real_mul:real->real->real)
           ((real_abs:real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num)))
          ((real_of_num:num->real)1)) [81]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_LMUL),8,7,6,4,3,18,29,67,80;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)2) /\
          (real_lt:real->real->bool)
          ((real_mul:real->real->real)
           ((real_abs:real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num)))
          ((real_abs:real->real)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (k:num))
           ((real_mul:real->real->real)
            ((real_inv:real->real) (x:real))
           (a:real)))
          (x:real))))
          ((real_mul:real->real->real)
           ((real_abs:real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num)))
          ((real_of_num:num->real)1)) [82]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,7,6,4,3,18,29,67,68,81;
          (real_lt:real->real->bool)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_mul:real->real->real)
           ((real_abs:real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num)))
          ((real_abs:real->real)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (k:num))
           ((real_mul:real->real->real)
            ((real_inv:real->real) (x:real))
           (a:real)))
          (x:real)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_mul:real->real->real)
           ((real_abs:real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num)))
          ((real_of_num:num->real)1))) [83]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_LMUL),8,7,6,4,3,18,29,67,82;
          (SUC:num->num) ((n:num) + (k:num)) <= (e:num) + (e:num) [84]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [GSYM MULT_2]),8,7,6,4,3,18,29,67;
          (real_le:real->real->bool)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          ((SUC:num->num) ((n:num) + (k:num))))
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          ((e:num) + (e:num))) [85]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_MONO_POW2),8,7,6,4,3,18,29,67,84;
          (real_le:real->real->bool)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num))
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (k:num))))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (e:num))
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (e:num))) [86]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_POW_ADD; GSYM (CONJUNCT2 real_pow)]),8,7,6,4,3,18,29,67,85;
          (real_le:real->real->bool)
          ((real_mul:real->real->real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (k:num))
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num)))
          ((real_of_num:num->real)2))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (e:num))
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (e:num))) [87]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [AC REAL_MUL_AC (parse_term "(a * b) * c = c * b * a")]),8,7,6,4,3,18,29,67,86;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (e:num)) [88]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [REAL_LT_POW2]),8,7,6,4,3,18,29,67;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (e:num)) [89]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_IMP_LE),8,7,6,4,3,18,29,67,88;
          (real_le:real->real->bool)
          ((real_add:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (e:num))
          ((real_of_num:num->real)1))
          ((real_abs:real->real) (a:real)) /\
          (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (a:real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (k:num))
          (x:real))))
          ((real_of_num:num->real)1) [90]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,4,3,18,29,67;
          ?(z:real).
              (real_le:real->real->bool)
              ((real_add:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (e:num))
              ((real_of_num:num->real)1))
              ((real_abs:real->real) (z:real)) /\
              (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (z:real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (k:num))
              (x:real))))
              ((real_of_num:num->real)1) [91]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "a:real")),8,7,6,4,3,18,29,67,90;
          (real_le:real->real->bool)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (e:num))
          ((real_abs:real->real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (k:num))
          (x:real))) [92]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma2 =\n  REAL_ARITH\n    (parse_term\n       \"!x y z. x + &1 <= abs(z) /\\\\ abs(z - y) < &1 ==> x <= abs(y)\") in\nMATCH_MP_TAC lemma2"),8,7,6,4,3,18,29,67,91;
          (real_le:real->real->bool)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (e:num))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (k:num))
          ((real_abs:real->real) (x:real))) [93]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_LEMMA]),8,7,6,4,3,18,29,67,92;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (e:num)) /\
          (real_le:real->real->bool)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (e:num))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (k:num))
          ((real_abs:real->real) (x:real))) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (e:num)) /\
          (real_le:real->real->bool)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (e:num))
          ((real_abs:real->real) (a:real)) [94]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 4 (REPEAT CONJ_TAC),8,7,6,4,3,18,29,67,89,93,89,5;
          (real_le:real->real->bool)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (e:num))
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (e:num)))
          ((real_mul:real->real->real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (k:num))
           ((real_abs:real->real) (x:real)))
          ((real_abs:real->real) (a:real))) [95]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL2),8,7,6,4,3,18,29,67,94;
          (real_le:real->real->bool)
          ((real_mul:real->real->real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (k:num))
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num)))
          ((real_of_num:num->real)2))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (e:num))
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (e:num))) /\
          (real_le:real->real->bool)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (e:num))
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (e:num)))
          ((real_mul:real->real->real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (k:num))
           ((real_abs:real->real) (x:real)))
          ((real_abs:real->real) (a:real))) [96]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,7,6,4,3,18,29,67,87,95;
          ?(y:real).
              (real_le:real->real->bool)
              ((real_mul:real->real->real)
               ((real_mul:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (k:num))
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num)))
              ((real_of_num:num->real)2))
              (y:real) /\
              (real_le:real->real->bool) (y:real)
              ((real_mul:real->real->real)
               ((real_mul:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (k:num))
               ((real_abs:real->real) (x:real)))
              ((real_abs:real->real) (a:real))) [97]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&2 pow e * &2 pow e")),8,7,6,4,3,18,29,67,96;
          (real_le:real->real->bool)
          ((real_mul:real->real->real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (k:num))
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num)))
          ((real_of_num:num->real)2))
          ((real_mul:real->real->real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (k:num))
           ((real_abs:real->real) (x:real)))
          ((real_abs:real->real) (a:real))) [98]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),8,7,6,4,3,18,29,67,97;
          (real_le:real->real->bool)
          ((real_mul:real->real->real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (k:num))
           ((real_abs:real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num))))
          ((real_of_num:num->real)2))
          ((real_abs:real->real)
          ((real_mul:real->real->real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (k:num))
           (x:real))
          (a:real))) [99]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_MUL; REAL_ABS_POW; REAL_ABS_NUM]),8,7,6,4,3,18,29,67,98;
          (real_le:real->real->bool)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (k:num))
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_abs:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num)))))
          ((real_abs:real->real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (k:num))
          ((real_mul:real->real->real) (a:real) (x:real)))) [100]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [AC REAL_MUL_AC (parse_term "a * b * c = (a * c) * b")]),8,7,6,4,3,18,29,67,99;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (k:num)) /\
          (real_le:real->real->bool)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (k:num))
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_mul:real->real->real)
           ((real_abs:real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num)))
          ((real_of_num:num->real)1))))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (k:num))
          ((real_abs:real->real)
          ((real_mul:real->real->real) (a:real) (x:real)))) [101]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_LT_POW2; REAL_MUL_RID; REAL_ABS_LEMMA]),8,7,6,4,3,18,29,67,100;
          ?(x':real).
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (x':real) /\
              (real_le:real->real->bool)
              ((real_mul:real->real->real) (x':real)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_mul:real->real->real)
               ((real_abs:real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num)))
              ((real_of_num:num->real)1))))
              ((real_mul:real->real->real) (x':real)
              ((real_abs:real->real)
              ((real_mul:real->real->real) (a:real) (x:real)))) [102]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&2 pow k")),8,7,6,4,3,18,29,67,101;
          (real_le:real->real->bool)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_mul:real->real->real)
           ((real_abs:real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num)))
          ((real_of_num:num->real)1)))
          ((real_abs:real->real)
          ((real_mul:real->real->real) (a:real) (x:real))) [103]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LCANCEL_IMP),8,7,6,4,3,18,29,67,102;
          (real_lt:real->real->bool)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_mul:real->real->real)
           ((real_abs:real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num)))
          ((real_abs:real->real)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (k:num))
           ((real_mul:real->real->real)
            ((real_inv:real->real) (x:real))
           (a:real)))
          (x:real)))))
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_mul:real->real->real)
           ((real_abs:real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num)))
          ((real_of_num:num->real)1))) /\
          (real_le:real->real->bool)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_mul:real->real->real)
           ((real_abs:real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num)))
          ((real_of_num:num->real)1)))
          ((real_abs:real->real)
          ((real_mul:real->real->real) (a:real) (x:real))) [104]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,7,6,4,3,18,29,67,83,103;
          ?(y:real).
              (real_lt:real->real->bool)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_mul:real->real->real)
               ((real_abs:real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num)))
              ((real_abs:real->real)
              ((real_mul:real->real->real)
               ((real_sub:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (k:num))
               ((real_mul:real->real->real)
                ((real_inv:real->real) (x:real))
               (a:real)))
              (x:real)))))
              (y:real) /\
              (real_le:real->real->bool) (y:real)
              ((real_abs:real->real)
              ((real_mul:real->real->real) (a:real) (x:real))) [105]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&2 * abs(&2 pow n) * &1")),8,7,6,4,3,18,29,67,104;
          (real_lt:real->real->bool)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_mul:real->real->real)
           ((real_abs:real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num)))
          ((real_abs:real->real)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (k:num))
           ((real_mul:real->real->real)
            ((real_inv:real->real) (x:real))
           (a:real)))
          (x:real)))))
          ((real_abs:real->real)
          ((real_mul:real->real->real) (a:real) (x:real))) [106]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LTE_TRANS),8,7,6,4,3,18,29,67,105;
          (real_lt:real->real->bool)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_mul:real->real->real)
           ((real_abs:real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num)))
          ((real_mul:real->real->real)
           ((real_abs:real->real)
           ((real_sub:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (k:num))
           ((real_mul:real->real->real)
            ((real_inv:real->real) (x:real))
           (a:real))))
          ((real_abs:real->real) (x:real)))))
          ((real_mul:real->real->real) ((real_abs:real->real) (a:real))
          ((real_abs:real->real) (x:real))) [107]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM REAL_ABS_MUL]),8,7,6,4,3,18,29,67,106;
          (real_lt:real->real->bool)
          ((real_mul:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_mul:real->real->real)
            ((real_abs:real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (n:num)))
           ((real_abs:real->real)
           ((real_sub:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (k:num))
           ((real_mul:real->real->real)
            ((real_inv:real->real) (x:real))
           (a:real))))))
          ((real_abs:real->real) (x:real)))
          ((real_mul:real->real->real) ((real_abs:real->real) (a:real))
          ((real_abs:real->real) (x:real))) [108]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_MUL_ASSOC]),8,7,6,4,3,18,29,67,107;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_abs:real->real) (x:real)) /\
          (real_lt:real->real->bool)
          ((real_mul:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_mul:real->real->real)
            ((real_abs:real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (n:num)))
           ((real_abs:real->real)
           ((real_sub:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (k:num))
           ((real_mul:real->real->real)
            ((real_inv:real->real) (x:real))
           (a:real))))))
          ((real_abs:real->real) (x:real)))
          ((real_mul:real->real->real) ((real_abs:real->real) (a:real))
          ((real_abs:real->real) (x:real))) [109]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM REAL_ABS_NZ]),8,7,6,4,3,18,29,67,108;
          ?(z:real).
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (z:real) /\
              (real_lt:real->real->bool)
              ((real_mul:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_mul:real->real->real)
                ((real_abs:real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (n:num)))
               ((real_abs:real->real)
               ((real_sub:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (k:num))
               ((real_mul:real->real->real)
                ((real_inv:real->real) (x:real))
               (a:real))))))
              (z:real))
              ((real_mul:real->real->real)
               ((real_abs:real->real) (a:real))
              (z:real)) [110]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "abs(x)")),8,7,6,4,3,18,29,67,109;
          (real_lt:real->real->bool)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_mul:real->real->real)
           ((real_abs:real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num)))
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (k:num))
          ((real_mul:real->real->real) ((real_inv:real->real) (x:real))
          (a:real))))))
          ((real_abs:real->real) (a:real)) [111]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_RCANCEL_IMP),8,7,6,4,3,18,29,67,110;
          (real_lt:real->real->bool)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (n:num))
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (k:num)))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num))
          ((real_mul:real->real->real) ((real_inv:real->real) (x:real))
          (a:real))))))
          ((real_abs:real->real) (a:real)) [112]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_SUB_LDISTRIB; REAL_ABS_MUL]),8,7,6,4,3,18,29,67,111;
          (real_lt:real->real->bool)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           ((n:num) + (k:num)))
          ((real_mul:real->real->real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (n:num))
           ((real_inv:real->real) (x:real)))
          (a:real)))))
          ((real_abs:real->real) (a:real)) [113]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POW_ADD; GSYM REAL_MUL_ASSOC]),8,7,6,4,3,18,29,67,112;
          (real_lt:real->real->bool)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           ((n:num) + (k:num)))
          ((real_mul:real->real->real) (a:real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num))
          ((real_inv:real->real) (x:real)))))))
          ((real_abs:real->real) (a:real)) [114]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV (funpow 3 RAND_CONV)) [REAL_MUL_SYM]),8,7,6,4,3,18,29,67,113;
          (real_le:real->real->bool)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) (a:real) (b:real))
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          ((n:num) + (k:num))))))
          ((real_abs:real->real) (a:real)) /\
          (real_lt:real->real->bool)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           ((n:num) + (k:num)))
          ((real_mul:real->real->real) (a:real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num))
          ((real_inv:real->real) (x:real)))))))
          ((real_abs:real->real) (a:real)) [115]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,4,3,18,29,67,114;
          ?(y:real).
              (real_le:real->real->bool)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_abs:real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real) (a:real) (b:real))
              (y:real))))
              ((real_abs:real->real) (a:real)) /\
              (real_lt:real->real->bool)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (y:real)
              ((real_mul:real->real->real) (a:real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_inv:real->real) (x:real)))))))
              ((real_abs:real->real) (a:real)) [116]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&2 pow (n + k)")),8,7,6,4,3,18,29,67,115;
          (real_lt:real->real->bool)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) (a:real) (b:real))
          ((real_mul:real->real->real) (a:real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num))
          ((real_inv:real->real) (x:real)))))))
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_abs:real->real) (a:real))) [117]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma1 =\n  REAL_ARITH\n    (parse_term\n       \"!x y z b. &2 * abs(x - y) <= b /\\\\ &2 * abs(y - z) < b\\n              ==> &2 * abs(x - z) < &2 * b\") in\nMATCH_MP_TAC lemma1"),8,7,6,4,3,18,29,67,116;
          (real_lt:real->real->bool)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_abs:real->real)
          ((real_mul:real->real->real) (a:real)
          ((real_sub:real->real->real) (b:real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num))
          ((real_inv:real->real) (x:real)))))))
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_mul:real->real->real) ((real_abs:real->real) (a:real))
          ((real_of_num:num->real)1))) [118]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_SUB_LDISTRIB; REAL_MUL_RID]),8,7,6,4,3,18,29,67,117;
          (real_lt:real->real->bool)
          ((real_mul:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_abs:real->real) (a:real)))
          ((real_abs:real->real)
          ((real_sub:real->real->real) (b:real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num))
          ((real_inv:real->real) (x:real))))))
          ((real_mul:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_abs:real->real) (a:real)))
          ((real_of_num:num->real)1)) [119]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_MUL_ASSOC; GSYM REAL_ABS_MUL]),8,7,6,4,3,18,29,67,118;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((real_abs:real->real) (a:real))) /\
          (real_lt:real->real->bool)
          ((real_mul:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_abs:real->real) (a:real)))
          ((real_abs:real->real)
          ((real_sub:real->real->real) (b:real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num))
          ((real_inv:real->real) (x:real))))))
          ((real_mul:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_abs:real->real) (a:real)))
          ((real_of_num:num->real)1)) [120]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,7,6,4,3,18,29,67,70,119;
          ?(x':real).
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (x':real) /\
              (real_lt:real->real->bool)
              ((real_mul:real->real->real) (x':real)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (b:real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_inv:real->real) (x:real))))))
              ((real_mul:real->real->real) (x':real)
              ((real_of_num:num->real)1)) [121]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&2 * abs(a)")),8,7,6,4,3,18,29,67,120;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_LCANCEL_IMP),8,7,6,4,3,18,29,67,121;
        (real_pow:real->num->real) ((real_of_num:num->real)2) (e:num) =
        (real_abs:real->real) (a:real)
        ==> (real_lt:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real) (b:real)
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)2)
             (n:num))
            ((real_inv:real->real) (x:real)))))
            ((real_of_num:num->real)1) [122]
        proof
          assume (real_pow:real->num->real) ((real_of_num:num->real)2)
                 (e:num) =
                 (real_abs:real->real) (a:real) [123];
          (e:num) <= (n:num) + (k:num)
          ==> (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (b:real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_inv:real->real) (x:real)))))
              ((real_of_num:num->real)1) [124]
          proof
            assume (e:num) <= (n:num) + (k:num) [125];
            (e:num) <= (n:num) + (k:num) /\
            (?(k:num).
                 (b:real) = (real_of_num:num->real)(k:num) \/
                 (b:real) =
                 (real_neg:real->real) ((real_of_num:num->real)(k:num))) /\
            (real_abs:real->real) (a:real) =
            (real_pow:real->num->real) ((real_of_num:num->real)2)
            (e:num) /\
            (real_le:real->real->bool)
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_abs:real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real) (a:real) (b:real))
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            ((n:num) + (k:num))))))
            ((real_abs:real->real) (a:real)) [126]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,4,3,18,29,123,125;
            ?(m:num).
                (m:num) <= (n:num) + (k:num) /\
                (?(k:num).
                     (b:real) = (real_of_num:num->real)(k:num) \/
                     (b:real) =
                     (real_neg:real->real)
                     ((real_of_num:num->real)(k:num))) /\
                (real_abs:real->real) (a:real) =
                (real_pow:real->num->real) ((real_of_num:num->real)2)
                (m:num) /\
                (real_le:real->real->bool)
                ((real_mul:real->real->real) ((real_of_num:num->real)2)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((real_mul:real->real->real) (a:real) (b:real))
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                ((n:num) + (k:num))))))
                ((real_abs:real->real) (a:real)) [127]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "e:num")),8,7,6,4,3,18,29,123,125,126;
            (real_mul:real->real->real) (a:real) (b:real) =
            (real_pow:real->num->real) ((real_of_num:num->real)2)
            ((n:num) + (k:num)) [128]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_NDIV_LEMMA3),8,7,6,4,3,18,29,123,125,127;
            (real_mul:real->real->real) (a:real) (b:real) =
            (real_pow:real->num->real) ((real_of_num:num->real)2)
            ((n:num) + (k:num))
            ==> (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real) (b:real)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (n:num))
                ((real_inv:real->real) (x:real)))))
                ((real_of_num:num->real)1) [129]
            proof
              assume (real_mul:real->real->real) (a:real) (b:real) =
                     (real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                     ((n:num) + (k:num)) [130];
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (n:num)) /\
              (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real) (a:real)
               ((real_of_num:num->real)1))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (k:num))
              (x:real))))
              ((real_of_num:num->real)1) [131]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_LT_POW2; REAL_MUL_RID]),8,7,6,4,3,18,29,123,125,130;
              (real_lt:real->real->bool)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_abs:real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real) (a:real)
               ((real_of_num:num->real)1))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (k:num))
              (x:real)))))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_of_num:num->real)1)) [132]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_LMUL),8,7,6,4,3,18,29,123,125,130,131;
              (real_lt:real->real->bool)
              ((real_mul:real->real->real)
               ((real_abs:real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num)))
              ((real_abs:real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real) (a:real)
               ((real_of_num:num->real)1))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (k:num))
              (x:real)))))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_of_num:num->real)1)) [133]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_POW; REAL_ABS_NUM]),8,7,6,4,3,18,29,123,125,130,132;
              (real_le:real->real->bool)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              ((SUC:num->num) ((n:num) + (k:num))))
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (2 * (e:num))) [134]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_MONO_POW2),8,7,6,4,3,18,29,123,125,130,6;
              (real_le:real->real->bool)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              ((SUC:num->num) (k:num))))
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (2 * (e:num))) [135]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_POW_ADD; ADD_CLAUSES]),8,7,6,4,3,18,29,123,125,130,134;
              (SUC:num->num) ((n:num) + (k:num)) <= 2 * 0
              ==> (?(d:num). 0 = (SUC:num->num) (d:num)) [136]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LE; NOT_SUC]),8,7,4,3,18,29,123,125,130;
              !(e':num).
                  ((SUC:num->num) ((n:num) + (k:num)) <= 2 * (e':num)
                   ==> (?(d:num). (e':num) = (SUC:num->num) (d:num)))
                  ==> (SUC:num->num) ((n:num) + (k:num)) <=
                      2 * (SUC:num->num) (e':num)
                  ==> (?(d:num).
                           (SUC:num->num) (e':num) =
                           (SUC:num->num) (d:num)) [137]
              proof
                let e' be num;
                assume (SUC:num->num) ((n:num) + (k:num)) <=
                       2 * (e':num)
                       ==> (?(d:num).
                                (e':num) = (SUC:num->num) (d:num)) [138];
                (SUC:num->num) ((n:num) + (k:num)) <= 2 + 2 * (e':num)
                ==> (?(d:num).
                         (SUC:num->num) (e':num) =
                         (SUC:num->num) (d:num)) [139]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [SUC_INJ; GSYM EXISTS_REFL]),8,7,4,3,18,29,123,125,130,138;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES; LE; NOT_SUC]),8,7,4,3,18,29,123,125,130,138,139;
              !(e:num).
                  (SUC:num->num) ((n:num) + (k:num)) <= 2 * (e:num)
                  ==> (?(d:num). (e:num) = (SUC:num->num) (d:num)) [140]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),8,7,4,3,18,29,123,125,130,136,137;
              (SUC:num->num) ((n:num) + (k:num)) <= 2 * (e:num)
              ==> (?(d:num). (e:num) = (SUC:num->num) (d:num)) [141]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "e:num"), (parse_term "e:num"))),8,7,4,3,18,29,123,125,130,140;
              ?(d:num). (e:num) = (SUC:num->num) (d:num) [142]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "SUC (n + k) <= (2 * e)")),8,7,6,4,3,18,29,123,125,130,141;
              !(d:num).
                  (real_mul:real->real->real) (a:real) (b:real) =
                  (real_pow:real->num->real) ((real_of_num:num->real)2)
                  ((n:num) + (k:num))
                  ==> (SUC:num->num) (d:num) <= (n:num) + (k:num)
                  ==> (real_pow:real->num->real)
                      ((real_of_num:num->real)2)
                      ((SUC:num->num) (d:num)) =
                      (real_abs:real->real) (a:real)
                  ==> ~((x:real) = (real_of_num:num->real)0)
                  ==> ~((a:real) = (real_of_num:num->real)0)
                  ==> (real_le:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)2)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real)
                       ((real_mul:real->real->real) (a:real) (b:real))
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)2)
                      ((n:num) + (k:num))))))
                      ((real_abs:real->real) (a:real))
                  ==> (real_lt:real->real->bool)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real) (a:real)
                      ((real_mul:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_of_num:num->real)2)
                       (k:num))
                      (x:real))))
                      ((real_of_num:num->real)1)
                  ==> (SUC:num->num) ((n:num) + (k:num)) <=
                      2 * (SUC:num->num) (d:num)
                  ==> (real_le:real->real->bool)
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)2)
                      ((SUC:num->num) (d:num)))
                      ((real_mul:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)2)
                       ((real_pow:real->num->real)
                        ((real_of_num:num->real)2)
                       (k:num)))
                      ((real_abs:real->real) (x:real))) [143]
              proof
                let d be num;
                assume (real_mul:real->real->real) (a:real) (b:real) =
                       (real_pow:real->num->real)
                       ((real_of_num:num->real)2)
                       ((n:num) + (k:num)) [144];
                assume (SUC:num->num) (d:num) <= (n:num) + (k:num) [145];
                assume (real_pow:real->num->real)
                       ((real_of_num:num->real)2)
                       ((SUC:num->num) (d:num)) =
                       (real_abs:real->real) (a:real) [146];
                assume ~((x:real) = (real_of_num:num->real)0) [147];
                assume ~((a:real) = (real_of_num:num->real)0) [148];
                assume (real_le:real->real->bool)
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)2)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real)
                        ((real_mul:real->real->real) (a:real) (b:real))
                       ((real_pow:real->num->real)
                        ((real_of_num:num->real)2)
                       ((n:num) + (k:num))))))
                       ((real_abs:real->real) (a:real)) [149];
                assume (real_lt:real->real->bool)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real) (a:real)
                       ((real_mul:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_of_num:num->real)2)
                        (k:num))
                       (x:real))))
                       ((real_of_num:num->real)1) [150];
                assume (SUC:num->num) ((n:num) + (k:num)) <=
                       2 * (SUC:num->num) (d:num) [151];
                (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((real_abs:real->real) (a:real))
                ((real_abs:real->real)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (k:num))
                (x:real)))))
                ((real_of_num:num->real)1) [152]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_LET_IMP REAL_ABS_SUB_ABS)),8,7,151,150,149,148,147,146,145,144,150;
                (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((real_abs:real->real) (a:real))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (k:num))
                ((real_abs:real->real) (x:real)))))
                ((real_of_num:num->real)1) [153]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_LEMMA]),8,7,151,150,149,148,147,146,145,144,152;
                (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((real_abs:real->real) (a:real))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (k:num))
                ((real_abs:real->real) (x:real)))))
                ((real_of_num:num->real)1)
                ==> (real_le:real->real->bool)
                    ((real_abs:real->real) (a:real))
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)2)
                      (k:num))
                     ((real_abs:real->real) (x:real)))
                    ((real_of_num:num->real)1)) [154]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),8,7,151,150,149,148,147,146,145,144;
                (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((real_abs:real->real) (a:real))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (k:num))
                ((real_abs:real->real) (x:real)))))
                ((real_of_num:num->real)1)
                ==> (real_le:real->real->bool)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    ((SUC:num->num) (d:num)))
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)2)
                      (k:num))
                     ((real_abs:real->real) (x:real)))
                    ((real_of_num:num->real)1)) [155]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,151,150,149,148,147,146,145,144,154;
                (real_le:real->real->bool)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                ((SUC:num->num) (d:num)))
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)2)
                  (k:num))
                 ((real_abs:real->real) (x:real)))
                ((real_of_num:num->real)1)) [156]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "abs(abs a - &2 pow k * abs(x)) < &1") MP_TAC),8,7,151,150,149,148,147,146,145,144,153,155;
                (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (d:num))
                ((real_of_num:num->real)1))
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                ((SUC:num->num) (d:num))) /\
                (real_le:real->real->bool)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                ((SUC:num->num) (d:num)))
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)2)
                  (k:num))
                 ((real_abs:real->real) (x:real)))
                ((real_of_num:num->real)1)) [157]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_LE_SUC_POW2]),8,7,151,150,149,148,147,146,145,144,156;
                (real_le:real->real->bool)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (d:num))
                ((real_sub:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 ((SUC:num->num) (d:num)))
                ((real_of_num:num->real)1)) /\
                (real_le:real->real->bool)
                ((real_sub:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 ((SUC:num->num) (d:num)))
                ((real_of_num:num->real)1))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (k:num))
                ((real_abs:real->real) (x:real))) [158]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_LE_SUB_RADD; REAL_LE_SUB_LADD]),8,7,151,150,149,148,147,146,145,144,157;
                ?(y:real).
                    (real_le:real->real->bool)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    (d:num))
                    (y:real) /\
                    (real_le:real->real->bool) (y:real)
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)2)
                     (k:num))
                    ((real_abs:real->real) (x:real))) [159]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&2 pow (SUC d) - &1")),8,7,151,150,149,148,147,146,145,144,158;
                (real_le:real->real->bool)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (d:num))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (k:num))
                ((real_abs:real->real) (x:real))) [160]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),8,7,151,150,149,148,147,146,145,144,159;
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((real_of_num:num->real)2) /\
                (real_le:real->real->bool)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (d:num))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (k:num))
                ((real_abs:real->real) (x:real))) [161]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POS]),8,7,151,150,149,148,147,146,145,144,160;
                (real_le:real->real->bool)
                ((real_mul:real->real->real) ((real_of_num:num->real)2)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (d:num)))
                ((real_mul:real->real->real) ((real_of_num:num->real)2)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (k:num))
                ((real_abs:real->real) (x:real)))) [162]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),8,7,151,150,149,148,147,146,145,144,161;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_pow; GSYM REAL_MUL_ASSOC]),8,7,151,150,149,148,147,146,145,144,162;
              (real_le:real->real->bool)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (e:num))
              ((real_mul:real->real->real)
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (k:num)))
              ((real_abs:real->real) (x:real))) [163]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?d. e = SUC d") (CHOOSE_THEN SUBST_ALL_TAC)),8,7,6,4,3,18,29,123,125,130,142,143;
              (real_le:real->real->bool)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (e:num))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               ((SUC:num->num) (k:num)))
              ((real_abs:real->real) (x:real))) [164]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_pow]),8,7,6,4,3,18,29,123,125,130,163;
              (real_le:real->real->bool)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (e:num))
              ((real_mul:real->real->real)
               ((real_abs:real->real) (x:real))
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              ((SUC:num->num) (k:num)))) [165]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),8,7,6,4,3,18,29,123,125,130,164;
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (e:num)) /\
              (real_le:real->real->bool)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (e:num))
              ((real_mul:real->real->real)
               ((real_abs:real->real) (x:real))
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              ((SUC:num->num) (k:num)))) [166]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MATCH_MP REAL_LT_IMP_LE (SPEC_ALL REAL_LT_POW2)]),8,7,6,4,3,18,29,123,125,130,165;
              (real_le:real->real->bool)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (e:num))
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (e:num)))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (e:num))
              ((real_mul:real->real->real)
               ((real_abs:real->real) (x:real))
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              ((SUC:num->num) (k:num))))) [167]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),8,7,6,4,3,18,29,123,125,130,166;
              (real_le:real->real->bool)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (2 * (e:num)))
              ((real_mul:real->real->real)
               ((real_mul:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (e:num))
               ((real_abs:real->real) (x:real)))
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              ((SUC:num->num) (k:num)))) [168]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MULT_2; REAL_POW_ADD; GSYM REAL_MUL_ASSOC]),8,7,6,4,3,18,29,123,125,130,167;
              (real_le:real->real->bool)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (2 * (e:num)))
              ((real_mul:real->real->real)
               ((real_mul:real->real->real)
                ((real_abs:real->real) (a:real))
               ((real_abs:real->real) (x:real)))
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              ((SUC:num->num) (k:num)))) [169]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBST1_TAC (SYM (ASSUME (parse_term "&2 pow e = abs(a)")))),8,7,6,4,3,18,29,123,125,130,168;
              (real_le:real->real->bool)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              ((SUC:num->num) (k:num))))
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (2 * (e:num))) /\
              (real_le:real->real->bool)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (2 * (e:num)))
              ((real_mul:real->real->real)
               ((real_mul:real->real->real)
                ((real_abs:real->real) (a:real))
               ((real_abs:real->real) (x:real)))
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              ((SUC:num->num) (k:num)))) [170]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,7,6,4,3,18,29,123,125,130,135,169;
              ?(y:real).
                  (real_le:real->real->bool)
                  ((real_mul:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)2)
                   (n:num))
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)2)
                  ((SUC:num->num) (k:num))))
                  (y:real) /\
                  (real_le:real->real->bool) (y:real)
                  ((real_mul:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_abs:real->real) (a:real))
                   ((real_abs:real->real) (x:real)))
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)2)
                  ((SUC:num->num) (k:num)))) [171]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&2 pow (2 * e)")),8,7,6,4,3,18,29,123,125,130,170;
              (real_le:real->real->bool)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              ((SUC:num->num) (k:num))))
              ((real_mul:real->real->real)
               ((real_mul:real->real->real)
                ((real_abs:real->real) (a:real))
               ((real_abs:real->real) (x:real)))
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              ((SUC:num->num) (k:num)))) [172]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),8,7,6,4,3,18,29,123,125,130,171;
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              ((SUC:num->num) (k:num))) /\
              (real_le:real->real->bool)
              ((real_mul:real->real->real)
               ((real_mul:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (n:num))
               ((real_of_num:num->real)1))
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              ((SUC:num->num) (k:num))))
              ((real_mul:real->real->real)
               ((real_mul:real->real->real)
                ((real_abs:real->real) (a:real))
               ((real_abs:real->real) (x:real)))
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              ((SUC:num->num) (k:num)))) [173]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_RID; REAL_LT_POW2]),8,7,6,4,3,18,29,123,125,130,172;
              ?(z:real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (z:real) /\
                  (real_le:real->real->bool)
                  ((real_mul:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    (n:num))
                   ((real_of_num:num->real)1))
                  (z:real))
                  ((real_mul:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_abs:real->real) (a:real))
                   ((real_abs:real->real) (x:real)))
                  (z:real)) [174]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&2 pow (SUC k)")),8,7,6,4,3,18,29,123,125,130,173;
              (real_le:real->real->bool)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_of_num:num->real)1))
              ((real_mul:real->real->real)
               ((real_abs:real->real) (a:real))
              ((real_abs:real->real) (x:real))) [175]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_RCANCEL_IMP),8,7,6,4,3,18,29,123,125,130,174;
              (real_lt:real->real->bool)
              ((real_mul:real->real->real)
               ((real_abs:real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num)))
              ((real_abs:real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real) (a:real)
               ((real_of_num:num->real)1))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (k:num))
              (x:real)))))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_of_num:num->real)1)) /\
              (real_le:real->real->bool)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_of_num:num->real)1))
              ((real_mul:real->real->real)
               ((real_abs:real->real) (a:real))
              ((real_abs:real->real) (x:real))) [176]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,7,6,4,3,18,29,123,125,130,133,175;
              ?(y:real).
                  (real_lt:real->real->bool)
                  ((real_mul:real->real->real)
                   ((real_abs:real->real)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)2)
                   (n:num)))
                  ((real_abs:real->real)
                  ((real_sub:real->real->real)
                   ((real_mul:real->real->real) (a:real)
                   ((real_of_num:num->real)1))
                  ((real_mul:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)2)
                   (k:num))
                  (x:real)))))
                  (y:real) /\
                  (real_le:real->real->bool) (y:real)
                  ((real_mul:real->real->real)
                   ((real_abs:real->real) (a:real))
                  ((real_abs:real->real) (x:real))) [177]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&2 pow n * &1")),8,7,6,4,3,18,29,123,125,130,176;
              (real_lt:real->real->bool)
              ((real_mul:real->real->real)
               ((real_abs:real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num)))
              ((real_abs:real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real) (a:real)
               ((real_of_num:num->real)1))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (k:num))
              (x:real)))))
              ((real_mul:real->real->real)
               ((real_abs:real->real) (a:real))
              ((real_abs:real->real) (x:real))) [178]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LTE_TRANS),8,7,6,4,3,18,29,123,125,130,177;
              (real_lt:real->real->bool)
              ((real_mul:real->real->real)
               ((real_abs:real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num)))
              ((real_abs:real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (k:num))
               (x:real))
              ((real_mul:real->real->real) (a:real)
              ((real_of_num:num->real)1)))))
              ((real_mul:real->real->real)
               ((real_abs:real->real) (a:real))
              ((real_abs:real->real) (x:real))) [179]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ABS_SUB]),8,7,6,4,3,18,29,123,125,130,178;
              (real_lt:real->real->bool)
              ((real_mul:real->real->real)
               ((real_abs:real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num)))
              ((real_abs:real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (k:num))
               (x:real))
              ((real_mul:real->real->real) (a:real)
              ((real_mul:real->real->real)
               ((real_inv:real->real) (x:real))
              (x:real))))))
              ((real_mul:real->real->real)
               ((real_abs:real->real) (a:real))
              ((real_abs:real->real) (x:real))) [180]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MATCH_MP REAL_MUL_LINV (ASSUME (parse_term "~(x = &0)"))]),8,7,6,4,3,18,29,123,125,130,179;
              (real_lt:real->real->bool)
              ((real_mul:real->real->real)
               ((real_abs:real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num)))
              ((real_abs:real->real)
              ((real_mul:real->real->real)
               ((real_sub:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (k:num))
               ((real_mul:real->real->real) (a:real)
               ((real_inv:real->real) (x:real))))
              (x:real))))
              ((real_mul:real->real->real)
               ((real_abs:real->real) (a:real))
              ((real_abs:real->real) (x:real))) [181]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_SUB_RDISTRIB; GSYM REAL_MUL_ASSOC]),8,7,6,4,3,18,29,123,125,130,180;
              (real_lt:real->real->bool)
              ((real_mul:real->real->real)
               ((real_abs:real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num)))
              ((real_mul:real->real->real)
               ((real_abs:real->real)
               ((real_sub:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (k:num))
               ((real_mul:real->real->real) (a:real)
               ((real_inv:real->real) (x:real)))))
              ((real_abs:real->real) (x:real))))
              ((real_mul:real->real->real)
               ((real_abs:real->real) (a:real))
              ((real_abs:real->real) (x:real))) [182]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [GSYM REAL_ABS_MUL]),8,7,6,4,3,18,29,123,125,130,181;
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_abs:real->real) (x:real)) /\
              (real_lt:real->real->bool)
              ((real_mul:real->real->real)
               ((real_mul:real->real->real)
                ((real_abs:real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (n:num)))
               ((real_abs:real->real)
               ((real_sub:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (k:num))
               ((real_mul:real->real->real) (a:real)
               ((real_inv:real->real) (x:real))))))
              ((real_abs:real->real) (x:real)))
              ((real_mul:real->real->real)
               ((real_abs:real->real) (a:real))
              ((real_abs:real->real) (x:real))) [183]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM REAL_ABS_NZ; GSYM REAL_MUL_ASSOC]),8,7,6,4,3,18,29,123,125,130,182;
              ?(z:real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (z:real) /\
                  (real_lt:real->real->bool)
                  ((real_mul:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_abs:real->real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    (n:num)))
                   ((real_abs:real->real)
                   ((real_sub:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    (k:num))
                   ((real_mul:real->real->real) (a:real)
                   ((real_inv:real->real) (x:real))))))
                  (z:real))
                  ((real_mul:real->real->real)
                   ((real_abs:real->real) (a:real))
                  (z:real)) [184]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "abs(x)")),8,7,6,4,3,18,29,123,125,130,183;
              (real_lt:real->real->bool)
              ((real_mul:real->real->real)
               ((real_abs:real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num)))
              ((real_abs:real->real)
              ((real_sub:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (k:num))
              ((real_mul:real->real->real) (a:real)
              ((real_inv:real->real) (x:real))))))
              ((real_abs:real->real) (a:real)) [185]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_RCANCEL_IMP),8,7,6,4,3,18,29,123,125,130,184;
              (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_sub:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (k:num))
              ((real_mul:real->real->real) (a:real)
              ((real_inv:real->real) (x:real))))))
              ((real_mul:real->real->real)
               ((real_abs:real->real) (a:real))
              ((real_of_num:num->real)1)) [186]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_MUL; REAL_MUL_RID]),8,7,6,4,3,18,29,123,125,130,185;
              (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               ((n:num) + (k:num)))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_mul:real->real->real) (a:real)
              ((real_inv:real->real) (x:real))))))
              ((real_mul:real->real->real)
               ((real_abs:real->real) (a:real))
              ((real_of_num:num->real)1)) [187]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POW_ADD; GSYM REAL_SUB_LDISTRIB]),8,7,6,4,3,18,29,123,125,130,186;
              (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               ((n:num) + (k:num)))
              ((real_mul:real->real->real) (a:real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_inv:real->real) (x:real))))))
              ((real_mul:real->real->real)
               ((real_abs:real->real) (a:real))
              ((real_of_num:num->real)1)) [188]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [AC REAL_MUL_AC (parse_term "a * b * c = b * a * c")]),8,7,6,4,3,18,29,123,125,130,187;
              (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_mul:real->real->real) (a:real)
              ((real_sub:real->real->real) (b:real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_inv:real->real) (x:real))))))
              ((real_mul:real->real->real)
               ((real_abs:real->real) (a:real))
              ((real_of_num:num->real)1)) [189]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_SUB_LDISTRIB]),8,7,6,4,3,18,29,123,125,130,188;
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_abs:real->real) (a:real)) /\
              (real_lt:real->real->bool)
              ((real_mul:real->real->real)
               ((real_abs:real->real) (a:real))
              ((real_abs:real->real)
              ((real_sub:real->real->real) (b:real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_inv:real->real) (x:real))))))
              ((real_mul:real->real->real)
               ((real_abs:real->real) (a:real))
              ((real_of_num:num->real)1)) [190]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM REAL_ABS_NZ; GSYM REAL_ABS_MUL]),8,7,6,4,3,18,29,123,125,130,189;
              ?(x':real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (x':real) /\
                  (real_lt:real->real->bool)
                  ((real_mul:real->real->real) (x':real)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (b:real)
                  ((real_mul:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)2)
                   (n:num))
                  ((real_inv:real->real) (x:real))))))
                  ((real_mul:real->real->real) (x':real)
                  ((real_of_num:num->real)1)) [191]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "abs(a)")),8,7,6,4,3,18,29,123,125,130,190;
              (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (b:real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_inv:real->real) (x:real)))))
              ((real_of_num:num->real)1) [192]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_LCANCEL_IMP),8,7,6,4,3,18,29,123,125,130,191;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),8,7,6,4,3,18,29,123,125,130,192;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "a * b = &2 pow (n + k)") ASSUME_TAC),8,7,6,4,3,18,29,123,125,128,129;
          (n:num) + (k:num) < (e:num)
          ==> (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (b:real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_inv:real->real) (x:real)))))
              ((real_of_num:num->real)1) [193]
          proof
            assume (n:num) + (k:num) < (e:num) [194];
            (b:real) = (real_of_num:num->real)0
            ==> (real_le:real->real->bool)
                ((real_abs:real->real) (b:real))
                ((real_of_num:num->real)1) /\
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((real_mul:real->real->real) (a:real) (b:real)) [195]
            proof
              assume (b:real) = (real_of_num:num->real)0 [196];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_ABS_0; REAL_MUL_RZERO; REAL_POS]),8,7,6,4,3,18,29,123,194,196;
            ~((b:real) = (real_of_num:num->real)0)
            ==> (real_le:real->real->bool)
                ((real_abs:real->real) (b:real))
                ((real_of_num:num->real)1) /\
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((real_mul:real->real->real) (a:real) (b:real)) [197]
            proof
              assume ~((b:real) = (real_of_num:num->real)0) [198];
              !(p:num).
                  (b:real) = (real_of_num:num->real)(p:num)
                  ==> (?(q:num).
                           (real_abs:real->real) (b:real) =
                           (real_of_num:num->real)(q:num)) [199]
              proof
                let p be num;
                assume (b:real) = (real_of_num:num->real)(p:num) [200];
                (real_abs:real->real) (b:real) =
                (real_of_num:num->real)(p:num) [201]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_ABS_NEG; REAL_ABS_NUM]),7,6,4,3,18,29,123,194,198,200;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p:num")),7,6,4,3,18,29,123,194,198,200,201;
              !(p:num).
                  (b:real) =
                  (real_neg:real->real)
                  ((real_of_num:num->real)(p:num))
                  ==> (?(q:num).
                           (real_abs:real->real) (b:real) =
                           (real_of_num:num->real)(q:num)) [202]
              proof
                let p be num;
                assume (b:real) =
                       (real_neg:real->real)
                       ((real_of_num:num->real)(p:num)) [203];
                (real_abs:real->real) (b:real) =
                (real_of_num:num->real)(p:num) [204]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_ABS_NEG; REAL_ABS_NUM]),7,6,4,3,18,29,123,194,198,203;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p:num")),7,6,4,3,18,29,123,194,198,203,204;
              (?(m:num).
                   (b:real) = (real_of_num:num->real)(m:num) \/
                   (b:real) =
                   (real_neg:real->real)
                   ((real_of_num:num->real)(m:num)))
              ==> (?(q:num).
                       (real_abs:real->real) (b:real) =
                       (real_of_num:num->real)(q:num)) [205]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (X_CHOOSE_THEN (parse_term "p:num") DISJ_CASES_TAC)),7,6,4,3,18,29,123,194,198,199,202;
              ?(q:num).
                  (real_abs:real->real) (b:real) =
                  (real_of_num:num->real)(q:num) [206]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "?m. (b = &m) \\/ (b = --(&m))")),8,7,6,4,3,18,29,123,194,198,205;
              !(q:num).
                  (real_abs:real->real) (b:real) =
                  (real_of_num:num->real)(q:num)
                  ==> (real_le:real->real->bool)
                      ((real_abs:real->real)
                      ((real_of_num:num->real)1))
                      ((real_abs:real->real) (b:real)) [207]
              proof
                let q be num;
                assume (real_abs:real->real) (b:real) =
                       (real_of_num:num->real)(q:num) [208];
                0 < (q:num) ==> (SUC:num->num) 0 <= (q:num) [209]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [LE_SUC_LT]),8,7,6,4,3,18,29,123,194,208;
                0 < (q:num) ==> 1 <= (q:num) [210]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SYM (REWRITE_CONV [ARITH_SUC] (parse_term "SUC 0"))]),8,7,6,4,3,18,29,123,194,208,209;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_of_num:num->real)(q:num))
                ==> (real_le:real->real->bool)
                    ((real_abs:real->real) ((real_of_num:num->real)1))
                    ((real_of_num:num->real)(q:num)) [211]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_NUM; REAL_OF_NUM_LE; REAL_OF_NUM_LT]),8,7,6,4,3,18,29,123,194,208,210;
                ~((b:real) = (real_of_num:num->real)0)
                ==> (real_le:real->real->bool)
                    ((real_abs:real->real) ((real_of_num:num->real)1))
                    ((real_abs:real->real) (b:real)) [212]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_ABS_NZ]),8,7,6,4,3,18,29,123,194,208,211;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(b = &0)")),8,7,6,4,3,18,29,123,194,198,208,212;
              (real_le:real->real->bool)
              ((real_abs:real->real) ((real_of_num:num->real)1))
              ((real_abs:real->real) (b:real)) [213]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?q. abs(b) = &q") CHOOSE_TAC),8,7,6,4,3,18,29,123,194,198,206,207;
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_abs:real->real) (a:real)) /\
              (real_le:real->real->bool)
              ((real_abs:real->real) ((real_of_num:num->real)1))
              ((real_abs:real->real) (b:real)) [214]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_POS]),8,7,6,4,3,18,29,123,194,198,213;
              (real_le:real->real->bool)
              ((real_mul:real->real->real)
               ((real_abs:real->real) (a:real))
              ((real_abs:real->real) ((real_of_num:num->real)1)))
              ((real_mul:real->real->real)
               ((real_abs:real->real) (a:real))
              ((real_abs:real->real) (b:real))) [215]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),8,7,6,4,3,18,29,123,194,198,214;
              (real_le:real->real->bool)
              ((real_abs:real->real)
              ((real_mul:real->real->real) (a:real)
              ((real_of_num:num->real)1)))
              ((real_abs:real->real)
              ((real_mul:real->real->real) (a:real) (b:real))) [216]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_MUL]),8,7,6,4,3,18,29,123,194,198,215;
              (real_le:real->real->bool)
              ((real_abs:real->real) (a:real))
              ((real_abs:real->real)
              ((real_mul:real->real->real) (a:real) (b:real))) [217]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [GSYM REAL_MUL_RID]),8,7,6,4,3,18,29,123,194,198,216;
              (real_le:real->real->bool)
              ((real_abs:real->real) (a:real))
              ((real_abs:real->real)
              ((real_mul:real->real->real) (a:real) (b:real)))
              ==> (real_le:real->real->bool)
                  ((real_abs:real->real) (b:real))
                  ((real_of_num:num->real)1) /\
                  (real_le:real->real->bool) ((real_of_num:num->real)0)
                  ((real_mul:real->real->real) (a:real) (b:real)) [218]
              proof
                assume (real_le:real->real->bool)
                       ((real_abs:real->real) (a:real))
                       ((real_abs:real->real)
                       ((real_mul:real->real->real) (a:real) (b:real))) [219];
                ~((real_mul:real->real->real) (a:real) (b:real) =
                  (real_of_num:num->real)0) [220]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_ENTIRE]),8,7,6,4,18,29,123,194,198;
                (SUC:num->num) ((n:num) + (k:num)) <= (e:num) [221]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LE_SUC_LT]),8,7,6,4,18,29,123,194,198;
                (real_le:real->real->bool)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                ((SUC:num->num) ((n:num) + (k:num))))
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (e:num)) [222]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_MONO_POW2),8,7,6,4,18,29,123,194,198,221;
                (real_le:real->real->bool)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                ((SUC:num->num) ((n:num) + (k:num))))
                ((real_abs:real->real) (a:real)) [223]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th])),8,7,6,4,18,29,123,194,198,222;
                (real_le:real->real->bool)
                ((real_mul:real->real->real) ((real_of_num:num->real)2)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                ((n:num) + (k:num))))
                ((real_abs:real->real) (a:real)) [224]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM (CONJUNCT2 real_pow)]),8,7,6,4,18,29,123,194,198,223;
                (real_le:real->real->bool)
                ((real_mul:real->real->real) ((real_of_num:num->real)2)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                ((n:num) + (k:num))))
                ((real_abs:real->real) (a:real))
                ==> ~((real_mul:real->real->real) (a:real) (b:real) =
                      (real_of_num:num->real)0)
                ==> (real_le:real->real->bool)
                    ((real_abs:real->real) (a:real))
                    ((real_abs:real->real)
                    ((real_mul:real->real->real) (a:real) (b:real)))
                ==> (real_le:real->real->bool)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)2)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real) (a:real) (b:real))
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    ((n:num) + (k:num))))))
                    ((real_abs:real->real) (a:real))
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    ((n:num) + (k:num)))
                ==> (real_le:real->real->bool)
                    ((real_abs:real->real)
                    ((real_mul:real->real->real) (a:real) (b:real)))
                    ((real_abs:real->real) (a:real)) /\
                    (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_mul:real->real->real) (a:real) (b:real)) [225]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),8,7,6,4,18,29,123,194,198;
                ~((real_mul:real->real->real) (a:real) (b:real) =
                  (real_of_num:num->real)0)
                ==> (real_le:real->real->bool)
                    ((real_abs:real->real) (a:real))
                    ((real_abs:real->real)
                    ((real_mul:real->real->real) (a:real) (b:real)))
                ==> (real_le:real->real->bool)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)2)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real) (a:real) (b:real))
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    ((n:num) + (k:num))))))
                    ((real_abs:real->real) (a:real))
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    ((n:num) + (k:num)))
                ==> (real_le:real->real->bool)
                    ((real_abs:real->real)
                    ((real_mul:real->real->real) (a:real) (b:real)))
                    ((real_abs:real->real) (a:real)) /\
                    (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_mul:real->real->real) (a:real) (b:real)) [226]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&2 * &2 pow (n + k) <= abs(a)") MP_TAC),8,7,6,4,18,29,123,194,198,224,225;
                (real_le:real->real->bool)
                ((real_abs:real->real) (a:real))
                ((real_abs:real->real)
                ((real_mul:real->real->real) (a:real) (b:real)))
                ==> (real_le:real->real->bool)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)2)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real) (a:real) (b:real))
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    ((n:num) + (k:num))))))
                    ((real_abs:real->real) (a:real))
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    ((n:num) + (k:num)))
                ==> (real_le:real->real->bool)
                    ((real_abs:real->real)
                    ((real_mul:real->real->real) (a:real) (b:real)))
                    ((real_abs:real->real) (a:real)) /\
                    (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_mul:real->real->real) (a:real) (b:real)) [227]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(a * b = &0)") MP_TAC),8,7,6,4,18,29,123,194,198,220,226;
                (real_le:real->real->bool)
                ((real_mul:real->real->real) ((real_of_num:num->real)2)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((real_mul:real->real->real) (a:real) (b:real))
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                ((n:num) + (k:num))))))
                ((real_abs:real->real) (a:real))
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    ((n:num) + (k:num)))
                ==> (real_le:real->real->bool)
                    ((real_abs:real->real)
                    ((real_mul:real->real->real) (a:real) (b:real)))
                    ((real_abs:real->real) (a:real)) /\
                    (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_mul:real->real->real) (a:real) (b:real)) [228]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "abs(a) <= abs(a * b)")),8,7,6,4,18,29,123,194,198,219,227;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                ((n:num) + (k:num)))
                ==> (real_le:real->real->bool)
                    ((real_abs:real->real)
                    ((real_mul:real->real->real) (a:real) (b:real)))
                    ((real_abs:real->real) (a:real)) /\
                    (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_mul:real->real->real) (a:real) (b:real)) [229]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "&2 * abs(a * b - &2 pow (n + k)) <= abs a")),8,7,6,4,3,18,29,123,194,198,219,228;
                (real_le:real->real->bool)
                ((real_abs:real->real)
                ((real_mul:real->real->real) (a:real) (b:real)))
                ((real_abs:real->real) (a:real)) /\
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((real_mul:real->real->real) (a:real) (b:real)) [230]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "(n:num) + k") REAL_LT_POW2)),8,7,6,4,3,18,29,123,194,198,219,229;
                (real_le:real->real->bool)
                ((real_abs:real->real)
                ((real_mul:real->real->real) (a:real) (b:real)))
                ((real_abs:real->real) (a:real)) /\
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((real_mul:real->real->real) (a:real) (b:real))
                ==> (real_le:real->real->bool)
                    ((real_abs:real->real) (b:real))
                    ((real_of_num:num->real)1) /\
                    (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_mul:real->real->real) (a:real) (b:real)) [231]
                proof
                  assume (real_le:real->real->bool)
                         ((real_abs:real->real)
                         ((real_mul:real->real->real) (a:real)
                         (b:real)))
                         ((real_abs:real->real) (a:real)) /\
                         (real_le:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((real_mul:real->real->real) (a:real)
                         (b:real)) [232];
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_abs:real->real) (a:real)) /\
                  (real_le:real->real->bool)
                  ((real_mul:real->real->real)
                   ((real_abs:real->real) (a:real))
                  ((real_abs:real->real) (b:real)))
                  ((real_mul:real->real->real)
                   ((real_abs:real->real) (a:real))
                  ((real_of_num:num->real)1)) [233]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [GSYM REAL_ABS_NZ; GSYM REAL_ABS_MUL; REAL_MUL_RID]),8,7,6,4,3,18,29,123,194,198,219,232;
                  ?(x:real).
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      (x:real) /\
                      (real_le:real->real->bool)
                      ((real_mul:real->real->real) (x:real)
                      ((real_abs:real->real) (b:real)))
                      ((real_mul:real->real->real) (x:real)
                      ((real_of_num:num->real)1)) [234]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "abs(a)")),8,7,6,4,3,18,29,123,194,198,219,232,233;
                  (real_le:real->real->bool)
                  ((real_abs:real->real) (b:real))
                  ((real_of_num:num->real)1) [235]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LCANCEL_IMP),8,7,6,4,3,18,29,123,194,198,219,232,234;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,4,3,18,29,123,194,198,219,232,235;
                (real_le:real->real->bool)
                ((real_abs:real->real) (b:real))
                ((real_of_num:num->real)1) /\
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((real_mul:real->real->real) (a:real) (b:real)) [236]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "abs(a * b) <= abs(a) /\\ &0 <= a * b") ASSUME_TAC),8,7,6,4,3,18,29,123,194,198,219,230,231;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),8,7,6,4,3,18,29,123,194,198,219,236;
              (real_le:real->real->bool)
              ((real_abs:real->real) (b:real))
              ((real_of_num:num->real)1) /\
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_mul:real->real->real) (a:real) (b:real)) [237]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "abs(a) <= abs(a * b)") ASSUME_TAC),8,7,6,4,3,18,29,123,194,198,217,218;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_ABS_0; REAL_MUL_RZERO; REAL_POS]),8,7,6,4,3,18,29,123,194,198,237;
            (real_le:real->real->bool) ((real_abs:real->real) (b:real))
            ((real_of_num:num->real)1) /\
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((real_mul:real->real->real) (a:real) (b:real)) [238]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "b = &0")),8,7,6,4,3,18,29,123,194,195,197;
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((real_mul:real->real->real) (a:real) (b:real))
            ==> (real_le:real->real->bool)
                ((real_abs:real->real) (b:real))
                ((real_of_num:num->real)1)
            ==> (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real) (b:real)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (n:num))
                ((real_inv:real->real) (x:real)))))
                ((real_of_num:num->real)1) [239]
            proof
              assume (real_le:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((real_mul:real->real->real) (a:real) (b:real)) [240];
              assume (real_le:real->real->bool)
                     ((real_abs:real->real) (b:real))
                     ((real_of_num:num->real)1) [241];
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (n:num)) [242]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [REAL_LT_POW2]),8,7,6,4,3,18,29,123,194,241,240;
              ~((real_pow:real->num->real) ((real_of_num:num->real)2)
                (n:num) =
                (real_of_num:num->real)0) [243]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_IMP_NZ),8,7,6,4,3,18,29,123,194,241,240,242;
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_abs:real->real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_inv:real->real) (x:real)))) [244]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM REAL_ABS_NZ; REAL_ENTIRE; REAL_INV_EQ_0]),8,7,6,4,3,18,29,123,194,241,240,243;
              (real_mul:real->real->real)
              ((real_inv:real->real) (x:real))
              (x:real) =
              (real_of_num:num->real)1 [245]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_MUL_LINV),8,7,6,4,3,18,29,123,194,241,240,29;
              (SUC:num->num) ((n:num) + (k:num)) <= (e:num) [246]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LE_SUC_LT]),8,7,6,4,3,18,29,123,194,241,240;
              (real_le:real->real->bool)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              ((SUC:num->num) ((n:num) + (k:num))))
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (e:num)) [247]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_MONO_POW2),8,7,6,4,3,18,29,123,194,241,240,246;
              (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (a:real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (k:num))
              (x:real))))
              ((real_of_num:num->real)1)
              ==> (real_lt:real->real->bool)
                  ((real_abs:real->real) (a:real))
                  ((real_add:real->real->real)
                   ((real_abs:real->real)
                   ((real_mul:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    (k:num))
                   (x:real)))
                  ((real_of_num:num->real)1)) [248]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),8,7,6,3,18,29,123,194,241,240;
              (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (a:real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (k:num))
              (x:real))))
              ((real_of_num:num->real)1)
              ==> (real_lt:real->real->bool)
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)2)
                  (e:num))
                  ((real_add:real->real->real)
                   ((real_abs:real->real)
                   ((real_mul:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    (k:num))
                   (x:real)))
                  ((real_of_num:num->real)1)) [249]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,3,18,29,123,194,241,240,248;
              (real_lt:real->real->bool)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (e:num))
              ((real_add:real->real->real)
               ((real_abs:real->real)
               ((real_mul:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (k:num))
               (x:real)))
              ((real_of_num:num->real)1)) [250]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "abs(a - &2 pow k * x) < &1")),8,7,6,4,3,18,29,123,194,241,240,249;
              (real_le:real->real->bool)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              ((SUC:num->num) ((n:num) + (k:num))))
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (e:num)) /\
              (real_lt:real->real->bool)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (e:num))
              ((real_add:real->real->real)
               ((real_abs:real->real)
               ((real_mul:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (k:num))
               (x:real)))
              ((real_of_num:num->real)1)) [251]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,7,6,4,3,18,29,123,194,241,240,247,250;
              ?(y:real).
                  (real_le:real->real->bool)
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)2)
                  ((SUC:num->num) ((n:num) + (k:num))))
                  (y:real) /\
                  (real_lt:real->real->bool) (y:real)
                  ((real_add:real->real->real)
                   ((real_abs:real->real)
                   ((real_mul:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    (k:num))
                   (x:real)))
                  ((real_of_num:num->real)1)) [252]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&2 pow e")),8,7,6,4,3,18,29,123,194,241,240,251;
              (real_lt:real->real->bool)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              ((SUC:num->num) ((n:num) + (k:num))))
              ((real_add:real->real->real)
               ((real_abs:real->real)
               ((real_mul:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (k:num))
               (x:real)))
              ((real_of_num:num->real)1)) [253]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LET_TRANS),8,7,6,4,3,18,29,123,194,241,240,252;
              (real_le:real->real->bool)
              ((real_add:real->real->real)
               ((real_abs:real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               ((n:num) + (k:num))))
              ((real_of_num:num->real)1))
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              ((SUC:num->num) ((n:num) + (k:num)))) /\
              (real_lt:real->real->bool)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              ((SUC:num->num) ((n:num) + (k:num))))
              ((real_add:real->real->real)
               ((real_abs:real->real)
               ((real_mul:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (k:num))
               (x:real)))
              ((real_of_num:num->real)1)) [254]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_LE_SUC_POW2; REAL_ABS_POW; REAL_ABS_NUM]),8,7,6,4,3,18,29,123,194,241,240,253;
              (real_le:real->real->bool)
              ((real_add:real->real->real)
               ((real_abs:real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               ((k:num) + (n:num))))
              ((real_of_num:num->real)1))
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              ((SUC:num->num) ((k:num) + (n:num)))) /\
              (real_lt:real->real->bool)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              ((SUC:num->num) ((k:num) + (n:num))))
              ((real_add:real->real->real)
               ((real_abs:real->real)
               ((real_mul:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (k:num))
               (x:real)))
              ((real_of_num:num->real)1)) [255]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),8,7,6,4,3,18,29,123,194,241,240,254;
              (real_le:real->real->bool)
              ((real_add:real->real->real)
               ((real_abs:real->real)
               ((real_mul:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (k:num))
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))))
              ((real_of_num:num->real)1))
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              ((SUC:num->num) ((k:num) + (n:num)))) /\
              (real_lt:real->real->bool)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              ((SUC:num->num) ((k:num) + (n:num))))
              ((real_add:real->real->real)
               ((real_abs:real->real)
               ((real_mul:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (k:num))
               (x:real)))
              ((real_of_num:num->real)1)) [256]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_POW_ADD]),8,7,6,4,3,18,29,123,194,241,240,255;
              (real_le:real->real->bool)
              ((real_add:real->real->real)
               ((real_abs:real->real)
               ((real_mul:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (k:num))
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))))
              ((real_of_num:num->real)1))
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              ((SUC:num->num) ((n:num) + (k:num)))) /\
              (real_lt:real->real->bool)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              ((SUC:num->num) ((n:num) + (k:num))))
              ((real_add:real->real->real)
               ((real_abs:real->real)
               ((real_mul:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (k:num))
               (x:real)))
              ((real_of_num:num->real)1)) [257]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),8,7,6,4,3,18,29,123,194,241,240,256;
              (real_le:real->real->bool)
              ((real_abs:real->real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (k:num))
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (n:num))))
              ((real_sub:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               ((SUC:num->num) ((n:num) + (k:num))))
              ((real_of_num:num->real)1)) /\
              (real_lt:real->real->bool)
              ((real_sub:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               ((SUC:num->num) ((n:num) + (k:num))))
              ((real_of_num:num->real)1))
              ((real_abs:real->real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (k:num))
              (x:real))) [258]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_LT_SUB_RADD; REAL_LE_SUB_LADD]),8,7,6,4,3,18,29,123,194,241,240,257;
              ?(y:real).
                  (real_le:real->real->bool)
                  ((real_abs:real->real)
                  ((real_mul:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)2)
                   (k:num))
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)2)
                  (n:num))))
                  (y:real) /\
                  (real_lt:real->real->bool) (y:real)
                  ((real_abs:real->real)
                  ((real_mul:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)2)
                   (k:num))
                  (x:real))) [259]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&2 pow (SUC(n + k)) - &1")),8,7,6,4,3,18,29,123,194,241,240,258;
              (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (k:num))
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (n:num))))
              ((real_abs:real->real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (k:num))
              (x:real))) [260]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LET_TRANS),8,7,6,4,3,18,29,123,194,241,240,259;
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (k:num)) /\
              (real_lt:real->real->bool)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (k:num))
              ((real_abs:real->real)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (n:num))))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (k:num))
              ((real_abs:real->real) (x:real))) [261]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_LT_POW2; REAL_ABS_LEMMA]),8,7,6,4,3,18,29,123,194,241,240,260;
              ?(x':real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (x':real) /\
                  (real_lt:real->real->bool)
                  ((real_mul:real->real->real) (x':real)
                  ((real_abs:real->real)
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)2)
                  (n:num))))
                  ((real_mul:real->real->real) (x':real)
                  ((real_abs:real->real) (x:real))) [262]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&2 pow k")),8,7,6,4,3,18,29,123,194,241,240,261;
              (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (n:num)))
              ((real_abs:real->real) (x:real)) [263]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_LCANCEL_IMP),8,7,6,4,3,18,29,123,194,241,240,262;
              (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_of_num:num->real)1)))
              ((real_mul:real->real->real)
               ((real_abs:real->real) (x:real))
              ((real_of_num:num->real)1)) [264]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_RID]),8,7,6,4,3,18,29,123,194,241,240,263;
              (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_mul:real->real->real)
               ((real_inv:real->real) (x:real))
              (x:real))))
              ((real_mul:real->real->real)
               ((real_abs:real->real) (x:real))
              ((real_of_num:num->real)1)) [265]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "inv(x) * x = &1") SUBST1_TAC),8,7,6,4,3,18,29,123,194,241,240,245,264;
              (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_mul:real->real->real) (x:real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_inv:real->real) (x:real)))))
              ((real_mul:real->real->real)
               ((real_abs:real->real) (x:real))
              ((real_of_num:num->real)1)) [266]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [AC REAL_MUL_AC (parse_term "a * b * c = b * c * a")]),8,7,6,4,3,18,29,123,194,241,240,265;
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_abs:real->real) (x:real)) /\
              (real_lt:real->real->bool)
              ((real_mul:real->real->real)
               ((real_abs:real->real) (x:real))
              ((real_abs:real->real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_inv:real->real) (x:real)))))
              ((real_mul:real->real->real)
               ((real_abs:real->real) (x:real))
              ((real_of_num:num->real)1)) [267]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM REAL_ABS_NZ; GSYM REAL_ABS_MUL]),8,7,6,4,3,18,29,123,194,241,240,266;
              ?(x':real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (x':real) /\
                  (real_lt:real->real->bool)
                  ((real_mul:real->real->real) (x':real)
                  ((real_abs:real->real)
                  ((real_mul:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)2)
                   (n:num))
                  ((real_inv:real->real) (x:real)))))
                  ((real_mul:real->real->real) (x':real)
                  ((real_of_num:num->real)1)) [268]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "abs(x)")),8,7,6,4,3,18,29,123,194,241,240,267;
              (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_inv:real->real) (x:real))))
              ((real_of_num:num->real)1) [269]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_LCANCEL_IMP),8,7,6,4,3,18,29,123,194,241,240,268;
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_abs:real->real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_inv:real->real) (x:real)))) /\
              (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_inv:real->real) (x:real))))
              ((real_of_num:num->real)1) [270]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,7,6,4,3,18,29,123,194,241,240,244,269;
              (real_le:real->real->bool)
              ((real_abs:real->real) (b:real))
              ((real_of_num:num->real)1) /\
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_abs:real->real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_inv:real->real) (x:real)))) /\
              (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_inv:real->real) (x:real))))
              ((real_of_num:num->real)1) [271]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,4,3,18,29,123,194,241,240,270;
              !(m:num).
                  (real_le:real->real->bool) ((real_of_num:num->real)0)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)(m:num))
                  (b:real))
                  ==> (real_le:real->real->bool)
                      ((real_abs:real->real) (b:real))
                      ((real_of_num:num->real)1)
                  ==> (n:num) + (k:num) < (e:num)
                  ==> (real_pow:real->num->real)
                      ((real_of_num:num->real)2)
                      (e:num) =
                      (real_abs:real->real)
                      ((real_of_num:num->real)(m:num))
                  ==> ~((x:real) = (real_of_num:num->real)0)
                  ==> ~((real_of_num:num->real)(m:num) =
                        (real_of_num:num->real)0)
                  ==> (real_le:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)2)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)(m:num))
                       (b:real))
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)2)
                      ((n:num) + (k:num))))))
                      ((real_abs:real->real)
                      ((real_of_num:num->real)(m:num)))
                  ==> (real_lt:real->real->bool)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)(m:num))
                      ((real_mul:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_of_num:num->real)2)
                       (k:num))
                      (x:real))))
                      ((real_of_num:num->real)1)
                  ==> (real_le:real->real->bool)
                      ((real_of_num:num->real)1)
                      ((real_abs:real->real)
                      ((real_of_num:num->real)(m:num))) [272]
              proof
                let m be num;
                assume (real_le:real->real->bool)
                       ((real_of_num:num->real)0)
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)(m:num))
                       (b:real)) [273];
                assume (real_le:real->real->bool)
                       ((real_abs:real->real) (b:real))
                       ((real_of_num:num->real)1) [274];
                assume (n:num) + (k:num) < (e:num) [275];
                assume (real_pow:real->num->real)
                       ((real_of_num:num->real)2)
                       (e:num) =
                       (real_abs:real->real)
                       ((real_of_num:num->real)(m:num)) [276];
                assume ~((x:real) = (real_of_num:num->real)0) [277];
                assume ~((real_of_num:num->real)(m:num) =
                         (real_of_num:num->real)0) [278];
                assume (real_le:real->real->bool)
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)2)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real)
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)(m:num))
                        (b:real))
                       ((real_pow:real->num->real)
                        ((real_of_num:num->real)2)
                       ((n:num) + (k:num))))))
                       ((real_abs:real->real)
                       ((real_of_num:num->real)(m:num))) [279];
                assume (real_lt:real->real->bool)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real)
                        ((real_of_num:num->real)(m:num))
                       ((real_mul:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_of_num:num->real)2)
                        (k:num))
                       (x:real))))
                       ((real_of_num:num->real)1) [280];
                ~(0 < (m:num)) ==> ~ ~((m:num) = 0) [281]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [NOT_LT; LE]),8,6,280,279,277,276,275,274,273;
                ~((m:num) = 0) ==> 0 < (m:num) [282]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC CONTRAPOS_CONV),8,6,280,279,277,276,275,274,273,281;
                ~((real_of_num:num->real)(m:num) =
                  (real_of_num:num->real)0)
                ==> 0 < (m:num) [283]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_EQ]),8,6,280,279,277,276,275,274,273,282;
                0 < (m:num) [284]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(&m = &0)")),8,6,280,279,278,277,276,275,274,273,283;
                (SUC:num->num) 0 <= (m:num) [285]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_SUC_LT]),8,6,280,279,278,277,276,275,274,273,284;
                1 <= (m:num) [286]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SYM (REWRITE_CONV [ARITH_SUC] (parse_term "SUC 0"))]),8,6,280,279,278,277,276,275,274,273,285;
                (real_le:real->real->bool) ((real_of_num:num->real)1)
                ((real_of_num:num->real)(m:num)) [287]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_LE]),8,6,280,279,278,277,276,275,274,273,286;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_ABS_NEG; REAL_ABS_NUM]),8,6,280,279,278,277,276,275,274,273,287;
              !(m:num).
                  (real_le:real->real->bool) ((real_of_num:num->real)0)
                  ((real_mul:real->real->real)
                   ((real_neg:real->real)
                   ((real_of_num:num->real)(m:num)))
                  (b:real))
                  ==> (real_le:real->real->bool)
                      ((real_abs:real->real) (b:real))
                      ((real_of_num:num->real)1)
                  ==> (n:num) + (k:num) < (e:num)
                  ==> (real_pow:real->num->real)
                      ((real_of_num:num->real)2)
                      (e:num) =
                      (real_abs:real->real)
                      ((real_neg:real->real)
                      ((real_of_num:num->real)(m:num)))
                  ==> ~((x:real) = (real_of_num:num->real)0)
                  ==> ~((real_neg:real->real)
                        ((real_of_num:num->real)(m:num)) =
                        (real_of_num:num->real)0)
                  ==> (real_le:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)2)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_neg:real->real)
                        ((real_of_num:num->real)(m:num)))
                       (b:real))
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)2)
                      ((n:num) + (k:num))))))
                      ((real_abs:real->real)
                      ((real_neg:real->real)
                      ((real_of_num:num->real)(m:num))))
                  ==> (real_lt:real->real->bool)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real)
                       ((real_neg:real->real)
                       ((real_of_num:num->real)(m:num)))
                      ((real_mul:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_of_num:num->real)2)
                       (k:num))
                      (x:real))))
                      ((real_of_num:num->real)1)
                  ==> (real_le:real->real->bool)
                      ((real_of_num:num->real)1)
                      ((real_abs:real->real)
                      ((real_neg:real->real)
                      ((real_of_num:num->real)(m:num)))) [288]
              proof
                let m be num;
                assume (real_le:real->real->bool)
                       ((real_of_num:num->real)0)
                       ((real_mul:real->real->real)
                        ((real_neg:real->real)
                        ((real_of_num:num->real)(m:num)))
                       (b:real)) [289];
                assume (real_le:real->real->bool)
                       ((real_abs:real->real) (b:real))
                       ((real_of_num:num->real)1) [290];
                assume (n:num) + (k:num) < (e:num) [291];
                assume (real_pow:real->num->real)
                       ((real_of_num:num->real)2)
                       (e:num) =
                       (real_abs:real->real)
                       ((real_neg:real->real)
                       ((real_of_num:num->real)(m:num))) [292];
                assume ~((x:real) = (real_of_num:num->real)0) [293];
                assume ~((real_neg:real->real)
                         ((real_of_num:num->real)(m:num)) =
                         (real_of_num:num->real)0) [294];
                assume (real_le:real->real->bool)
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)2)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real)
                        ((real_mul:real->real->real)
                         ((real_neg:real->real)
                         ((real_of_num:num->real)(m:num)))
                        (b:real))
                       ((real_pow:real->num->real)
                        ((real_of_num:num->real)2)
                       ((n:num) + (k:num))))))
                       ((real_abs:real->real)
                       ((real_neg:real->real)
                       ((real_of_num:num->real)(m:num)))) [295];
                assume (real_lt:real->real->bool)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real)
                        ((real_neg:real->real)
                        ((real_of_num:num->real)(m:num)))
                       ((real_mul:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_of_num:num->real)2)
                        (k:num))
                       (x:real))))
                       ((real_of_num:num->real)1) [296];
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((real_mul:real->real->real)
                 ((real_neg:real->real)
                 ((real_of_num:num->real)(m:num)))
                (b:real))
                ==> (real_le:real->real->bool)
                    ((real_abs:real->real) (b:real))
                    ((real_of_num:num->real)1)
                ==> (n:num) + (k:num) < (e:num)
                ==> (real_pow:real->num->real)
                    ((real_of_num:num->real)2)
                    (e:num) =
                    (real_abs:real->real)
                    ((real_neg:real->real)
                    ((real_of_num:num->real)(m:num)))
                ==> ~((x:real) = (real_of_num:num->real)0)
                ==> ~((real_of_num:num->real)(m:num) =
                      (real_of_num:num->real)0)
                ==> 0 < (m:num) [297]
                proof
                  assume (real_le:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((real_mul:real->real->real)
                          ((real_neg:real->real)
                          ((real_of_num:num->real)(m:num)))
                         (b:real)) [298];
                  assume (real_le:real->real->bool)
                         ((real_abs:real->real) (b:real))
                         ((real_of_num:num->real)1) [299];
                  assume (n:num) + (k:num) < (e:num) [300];
                  assume (real_pow:real->num->real)
                         ((real_of_num:num->real)2)
                         (e:num) =
                         (real_abs:real->real)
                         ((real_neg:real->real)
                         ((real_of_num:num->real)(m:num))) [301];
                  assume ~((x:real) = (real_of_num:num->real)0) [302];
                  assume ~((real_of_num:num->real)(m:num) =
                           (real_of_num:num->real)0) [303];
                  ~(0 < (m:num)) ==> ~ ~((m:num) = 0) [304]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [NOT_LT; LE]),8,6,296,295,302,301,300,299,298;
                  ~((m:num) = 0) ==> 0 < (m:num) [305]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC CONTRAPOS_CONV),8,6,296,295,302,301,300,299,298,304;
                  ~((real_of_num:num->real)(m:num) =
                    (real_of_num:num->real)0)
                  ==> 0 < (m:num) [306]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_EQ]),8,6,296,295,302,301,300,299,298,305;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(&m = &0)")),8,6,296,295,303,302,301,300,299,298,306;
                0 < (m:num) [307]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC
  (REWRITE_RULE [REAL_ARITH (parse_term "(--x = &0) = (x = &0)")])),8,6,296,295,294,293,292,291,290,289,297;
                (SUC:num->num) 0 <= (m:num) [308]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_SUC_LT]),8,6,296,295,294,293,292,291,290,289,307;
                1 <= (m:num) [309]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SYM (REWRITE_CONV [ARITH_SUC] (parse_term "SUC 0"))]),8,6,296,295,294,293,292,291,290,289,308;
                (real_le:real->real->bool) ((real_of_num:num->real)1)
                ((real_of_num:num->real)(m:num)) [310]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_LE]),8,6,296,295,294,293,292,291,290,289,309;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_ABS_NEG; REAL_ABS_NUM]),8,6,296,295,294,293,292,291,290,289,310;
              (?(m:num).
                   (a:real) = (real_of_num:num->real)(m:num) \/
                   (a:real) =
                   (real_neg:real->real)
                   ((real_of_num:num->real)(m:num)))
              ==> (real_le:real->real->bool) ((real_of_num:num->real)1)
                  ((real_abs:real->real) (a:real)) [311]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (CHOOSE_THEN (DISJ_CASES_THEN SUBST_ALL_TAC))),8,6,4,3,18,29,123,194,241,240,272,288;
              (real_le:real->real->bool) ((real_of_num:num->real)1)
              ((real_abs:real->real) (a:real)) [312]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "?m. (a = &m) \\/ (a = -- (&m))")),8,7,6,4,3,18,29,123,194,241,240,311;
              (real_le:real->real->bool)
              ((real_abs:real->real) (a:real))
              ((real_add:real->real->real)
               ((real_abs:real->real) (a:real))
              ((real_abs:real->real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (k:num))
              (x:real)))) [313]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [REAL_LE_ADDR; REAL_ABS_POS]),8,7,6,4,3,18,29,123,194,241,240;
              (real_le:real->real->bool) ((real_of_num:num->real)1)
              ((real_abs:real->real) (a:real)) /\
              (real_le:real->real->bool)
              ((real_abs:real->real) (a:real))
              ((real_add:real->real->real)
               ((real_abs:real->real) (a:real))
              ((real_abs:real->real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (k:num))
              (x:real)))) [314]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,7,6,4,3,18,29,123,194,241,240,312,313;
              ?(y:real).
                  (real_le:real->real->bool) ((real_of_num:num->real)1)
                  (y:real) /\
                  (real_le:real->real->bool) (y:real)
                  ((real_add:real->real->real)
                   ((real_abs:real->real) (a:real))
                  ((real_abs:real->real)
                  ((real_mul:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)2)
                   (k:num))
                  (x:real)))) [315]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "abs(a)")),8,7,6,4,3,18,29,123,194,241,240,314;
              (real_le:real->real->bool) ((real_of_num:num->real)1)
              ((real_add:real->real->real)
               ((real_abs:real->real) (a:real))
              ((real_abs:real->real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (k:num))
              (x:real)))) [316]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),8,7,6,4,3,18,29,123,194,241,240,315;
              (real_le:real->real->bool) ((real_of_num:num->real)1)
              ((real_add:real->real->real)
               ((real_abs:real->real) (a:real))
              ((real_abs:real->real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (k:num))
              (x:real)))) /\
              (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (a:real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (k:num))
              (x:real))))
              ((real_of_num:num->real)1) [317]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,4,3,18,29,123,194,241,240,316;
              ?(c:real).
                  (real_le:real->real->bool) (c:real)
                  ((real_add:real->real->real)
                   ((real_abs:real->real) (a:real))
                  ((real_abs:real->real)
                  ((real_mul:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)2)
                   (k:num))
                  (x:real)))) /\
                  (real_lt:real->real->bool)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (a:real)
                  ((real_mul:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)2)
                   (k:num))
                  (x:real))))
                  (c:real) [318]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&1")),8,7,6,4,3,18,29,123,194,241,240,317;
              ((real_lt:real->real->bool) ((real_of_num:num->real)0)
               (a:real)
               ==> (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_mul:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    (k:num))
                   (x:real))) /\
              ((real_lt:real->real->bool) (a:real)
               ((real_of_num:num->real)0)
               ==> (real_le:real->real->bool)
                   ((real_mul:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    (k:num))
                   (x:real))
                   ((real_of_num:num->real)0)) [319]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma4 =\n  REAL_ARITH\n    (parse_term\n       \"!a b c. c <= abs(a) + abs(b) /\\\\ abs(a - b) < c ==>\\n             (&0 < a ==> &0 <= b) /\\\\ (a < &0 ==> b <= &0)\") in\nMATCH_MP_TAC lemma4"),8,7,6,4,3,18,29,123,194,241,240,318;
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_mul:real->real->real) (a:real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (k:num))
              (x:real))) [320]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM REAL_OPPSIGN]),8,7,6,4,3,18,29,123,194,241,240,319;
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (k:num))
              ((real_mul:real->real->real) (a:real) (x:real))) [321]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [AC REAL_MUL_AC (parse_term "a * b * c = b * (a * c)")]),8,7,6,4,3,18,29,123,194,241,240,320;
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (k:num)) /\
              (real_le:real->real->bool)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (k:num))
              ((real_of_num:num->real)0))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (k:num))
              ((real_mul:real->real->real) ((real_of_num:num->real)1)
              ((real_mul:real->real->real) (a:real) (x:real)))) [322]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_LT_POW2; REAL_MUL_RZERO; REAL_MUL_LID]),8,7,6,4,3,18,29,123,194,241,240,321;
              ?(x':real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (x':real) /\
                  (real_le:real->real->bool)
                  ((real_mul:real->real->real) (x':real)
                  ((real_of_num:num->real)0))
                  ((real_mul:real->real->real) (x':real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)1)
                  ((real_mul:real->real->real) (a:real) (x:real)))) [323]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&2 pow k")),8,7,6,4,3,18,29,123,194,241,240,322;
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_mul:real->real->real) ((real_of_num:num->real)1)
              ((real_mul:real->real->real) (a:real) (x:real))) [324]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LCANCEL_IMP),8,7,6,4,3,18,29,123,194,241,240,323;
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_mul:real->real->real)
               ((real_mul:real->real->real)
                ((real_inv:real->real) (x:real))
               (x:real))
              ((real_mul:real->real->real) (a:real) (x:real))) [325]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  (fun th ->
     GEN_REWRITE_TAC ((o) RAND_CONV LAND_CONV) [MATCH_MP REAL_MUL_LINV th])),8,7,6,4,3,18,29,123,194,241,240,324;
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (n:num)) /\
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_mul:real->real->real)
               ((real_mul:real->real->real)
                ((real_inv:real->real) (x:real))
               (x:real))
              ((real_mul:real->real->real) (a:real) (x:real))) [326]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MATCH_MP REAL_LT_IMP_LE (SPEC_ALL REAL_LT_POW2)]),8,7,6,4,3,18,29,123,194,241,240,325;
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_mul:real->real->real)
               ((real_mul:real->real->real)
                ((real_inv:real->real) (x:real))
               (x:real))
              ((real_mul:real->real->real) (a:real) (x:real)))) [327]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL),8,7,6,4,3,18,29,123,194,241,240,326;
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_mul:real->real->real)
               ((real_mul:real->real->real) (x:real) (x:real))
              ((real_mul:real->real->real) (a:real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_inv:real->real) (x:real))))) [328]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [AC REAL_MUL_AC (parse_term "(a * b) * c * d * e = d * (e * a) * c * b")]),8,7,6,4,3,18,29,123,194,241,240,327;
              (real_le:real->real->bool)
              ((real_mul:real->real->real)
               ((real_mul:real->real->real) (x:real) (x:real))
              ((real_of_num:num->real)0))
              ((real_mul:real->real->real)
               ((real_mul:real->real->real) (x:real) (x:real))
              ((real_mul:real->real->real) (a:real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_inv:real->real) (x:real))))) [329]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_RZERO]),8,7,6,4,3,18,29,123,194,241,240,328;
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_mul:real->real->real) (x:real) (x:real)) /\
              (real_le:real->real->bool)
              ((real_mul:real->real->real)
               ((real_mul:real->real->real) (x:real) (x:real))
              ((real_of_num:num->real)0))
              ((real_mul:real->real->real)
               ((real_mul:real->real->real) (x:real) (x:real))
              ((real_mul:real->real->real) (a:real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_inv:real->real) (x:real))))) [330]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_LT_SQUARE]),8,7,6,4,3,18,29,123,194,241,240,329;
              ?(x':real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (x':real) /\
                  (real_le:real->real->bool)
                  ((real_mul:real->real->real) (x':real)
                  ((real_of_num:num->real)0))
                  ((real_mul:real->real->real) (x':real)
                  ((real_mul:real->real->real) (a:real)
                  ((real_mul:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)2)
                   (n:num))
                  ((real_inv:real->real) (x:real))))) [331]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x * x")),8,7,6,4,3,18,29,123,194,241,240,330;
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_mul:real->real->real) (a:real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_inv:real->real) (x:real)))) [332]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LCANCEL_IMP),8,7,6,4,3,18,29,123,194,241,240,331;
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_mul:real->real->real) (a:real) (b:real)) /\
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_mul:real->real->real) (a:real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_inv:real->real) (x:real)))) [333]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,6,4,3,18,29,123,194,241,240,332;
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_mul:real->real->real)
               ((real_mul:real->real->real) (a:real) (b:real))
              ((real_mul:real->real->real) (a:real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_inv:real->real) (x:real))))) [334]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL),8,7,6,4,3,18,29,123,194,241,240,333;
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_mul:real->real->real)
               ((real_mul:real->real->real) (a:real) (a:real))
              ((real_mul:real->real->real) (b:real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_inv:real->real) (x:real))))) [335]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [AC REAL_MUL_AC (parse_term "(a * b) * c * d = (a * c) * (b * d)")]),8,7,6,4,3,18,29,123,194,241,240,334;
              (real_le:real->real->bool)
              ((real_mul:real->real->real)
               ((real_mul:real->real->real) (a:real) (a:real))
              ((real_of_num:num->real)0))
              ((real_mul:real->real->real)
               ((real_mul:real->real->real) (a:real) (a:real))
              ((real_mul:real->real->real) (b:real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_inv:real->real) (x:real))))) [336]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_RZERO]),8,7,6,4,3,18,29,123,194,241,240,335;
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_mul:real->real->real) (a:real) (a:real)) /\
              (real_le:real->real->bool)
              ((real_mul:real->real->real)
               ((real_mul:real->real->real) (a:real) (a:real))
              ((real_of_num:num->real)0))
              ((real_mul:real->real->real)
               ((real_mul:real->real->real) (a:real) (a:real))
              ((real_mul:real->real->real) (b:real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_inv:real->real) (x:real))))) [337]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_LT_SQUARE]),8,7,6,4,3,18,29,123,194,241,240,336;
              ?(x':real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (x':real) /\
                  (real_le:real->real->bool)
                  ((real_mul:real->real->real) (x':real)
                  ((real_of_num:num->real)0))
                  ((real_mul:real->real->real) (x':real)
                  ((real_mul:real->real->real) (b:real)
                  ((real_mul:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)2)
                   (n:num))
                  ((real_inv:real->real) (x:real))))) [338]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "a * a")),8,7,6,4,3,18,29,123,194,241,240,337;
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_mul:real->real->real) (b:real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_inv:real->real) (x:real)))) [339]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LCANCEL_IMP),8,7,6,4,3,18,29,123,194,241,240,338;
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_mul:real->real->real) (b:real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_inv:real->real) (x:real))))
              ==> ((real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (b:real)
                   ==> (real_le:real->real->bool)
                       ((real_of_num:num->real)0)
                       ((real_mul:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_of_num:num->real)2)
                        (n:num))
                       ((real_inv:real->real) (x:real)))) /\
                  ((real_lt:real->real->bool) (b:real)
                   ((real_of_num:num->real)0)
                   ==> (real_le:real->real->bool)
                       ((real_mul:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_of_num:num->real)2)
                        (n:num))
                       ((real_inv:real->real) (x:real)))
                       ((real_of_num:num->real)0)) [340]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [REAL_OPPSIGN]),8,7,6,4,3,18,29,123,194,241,240;
              ((real_lt:real->real->bool) ((real_of_num:num->real)0)
               (b:real)
               ==> (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_mul:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    (n:num))
                   ((real_inv:real->real) (x:real)))) /\
              ((real_lt:real->real->bool) (b:real)
               ((real_of_num:num->real)0)
               ==> (real_le:real->real->bool)
                   ((real_mul:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    (n:num))
                   ((real_inv:real->real) (x:real)))
                   ((real_of_num:num->real)0)) [341]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&0 <= b * (&2 pow n * inv x)") MP_TAC),8,7,6,4,3,18,29,123,194,241,240,339,340;
              ((real_le:real->real->bool)
               ((real_abs:real->real) (b:real))
               ((real_of_num:num->real)1) /\
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               ((real_abs:real->real)
               ((real_mul:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (n:num))
               ((real_inv:real->real) (x:real)))) /\
               (real_lt:real->real->bool)
               ((real_abs:real->real)
               ((real_mul:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (n:num))
               ((real_inv:real->real) (x:real))))
               ((real_of_num:num->real)1)) /\
              ((real_lt:real->real->bool) ((real_of_num:num->real)0)
               (b:real)
               ==> (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_mul:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    (n:num))
                   ((real_inv:real->real) (x:real)))) /\
              ((real_lt:real->real->bool) (b:real)
               ((real_of_num:num->real)0)
               ==> (real_le:real->real->bool)
                   ((real_mul:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    (n:num))
                   ((real_inv:real->real) (x:real)))
                   ((real_of_num:num->real)0)) [342]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),8,7,6,4,3,18,29,123,194,241,240,271,341;
              (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (b:real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_inv:real->real) (x:real)))))
              ((real_of_num:num->real)1) [343]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma3 =\n  REAL_ARITH\n    (parse_term\n       \"(abs(x) <= &1 /\\\\ &0 < abs(y) /\\\\ abs(y) < &1) /\\\\\\n     (&0 < x ==> &0 <= y) /\\\\ (x < &0 ==> y <= &0)\\n      ==> abs(x - y) < &1\") in\nMATCH_MP_TAC lemma3"),8,7,6,4,3,18,29,123,194,241,240,342;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),8,7,6,4,3,18,29,123,194,241,240,343;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "abs(b) <= &1 /\\ &0 <= a * b") STRIP_ASSUME_TAC),8,7,6,4,3,18,29,123,194,238,239;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (DISJ_CASES_TAC (SPECL [parse_term "e:num"; parse_term "n + k:num"] LET_CASES)),8,7,6,4,3,18,29,123,124,193;
        (real_le:real->real->bool)
        ((real_add:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (e:num))
        ((real_of_num:num->real)1))
        ((real_abs:real->real) (a:real)) \/
        (real_pow:real->num->real) ((real_of_num:num->real)2) (e:num) =
        (real_abs:real->real) (a:real)
        ==> (real_lt:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real) (b:real)
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)2)
             (n:num))
            ((real_inv:real->real) (x:real)))))
            ((real_of_num:num->real)1) [344]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),8,7,6,4,3,18,29,66,122;
        (real_le:real->real->bool)
        ((real_pow:real->num->real) ((real_of_num:num->real)2) (e:num))
        ((real_abs:real->real) (a:real))
        ==> (real_le:real->real->bool)
            ((real_add:real->real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)2)
             (e:num))
            ((real_of_num:num->real)1))
            ((real_abs:real->real) (a:real)) \/
            (real_pow:real->num->real) ((real_of_num:num->real)2)
            (e:num) =
            (real_abs:real->real) (a:real)
        ==> (real_lt:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real) (b:real)
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)2)
             (n:num))
            ((real_inv:real->real) (x:real)))))
            ((real_of_num:num->real)1) [345]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),8,7,6,4,3,18,29,344;
        (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (b:real)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (n:num))
        ((real_inv:real->real) (x:real)))))
        ((real_of_num:num->real)1) [346] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(&2 pow e + &1 <= abs(a)) \\/ (&2 pow e = abs(a))")
  MP_TAC),8,7,6,5,4,3,18,29,65,344;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),8,7,6,5,4,3,18,29,346;
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (b:real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((real_inv:real->real) (x:real)))))
      ((real_of_num:num->real)1) [347]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(x = &0)") ASSUME_TAC),8,7,6,5,4,3,18,27,28;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),8,7,6,5,4,3,18,347;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(a = &0)") ASSUME_TAC),8,7,6,5,4,3,16,17;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)),2;
|miz}));;

let REALCALC_INV = Miz3_inline.prove
 (`abs(a - &2 pow k * x) < &1 ==>
   (?m. (a = &m) \/ (a = --(&m))) ==>
   (?m. (b = &m) \/ (b = --(&m))) ==>
   SUC(n + k) <= (2 * e) ==>
   &2 pow e <= abs(a) ==>
   &2 * abs(a * b - &2 pow (n + k)) <= abs(a)
   ==> abs(b - &2 pow n * inv(x)) < &1`,
  ("@binding:Library/calc_real.ml:421:4:REALCALC_INV:0", {miz|parameter e k n be num;
parameter a b x be real;
abs (a - &2 pow k * x) < &1
==> (exists m. a = &m \/ a = -- &m)
==> (exists m. b = &m \/ b = -- &m)
==> SUC (n + k) <= 2 * e
==> &2 pow e <= abs a
==> &2 * abs (a * b - &2 pow (n + k)) <= abs a
==> abs (b - &2 pow n * inv x) < &1
proof
  assume abs (a - &2 pow k * x) < &1 [hyp];
  assume exists m. a = &m \/ a = -- &m [hyp2];
  assume exists m. b = &m \/ b = -- &m [hyp3];
  assume SUC (n + k) <= 2 * e [hyp4];
  assume &2 pow e <= abs a [hyp5];
  assume &2 * abs (a * b - &2 pow (n + k)) <= abs a [hyp6];
  (exists m. b = &m \/ b = -- &m) /\
  (exists m. a = &m \/ a = -- &m) /\
  SUC (n + k) <= 2 * e /\
  &2 pow e <= abs a /\
  abs (a - &2 pow k * x) < &1 /\
  &2 * abs (a * b - &2 pow (n + k)) <= abs a [sufficient] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6;
qed by MATCH_MP_TAC REALCALC_INV_LEMMA, sufficient;
|miz}));;

let REALCALC_ADD = Miz3_inline.prove
 (`(n + 2 = n') ==>
   abs(a - &2 pow n' * x) < &1 ==>
   abs(b - &2 pow n' * y) < &1 ==>
   abs(&4 * c - (a + b)) <= &2
   ==> abs(c - &2 pow n * (x + y)) < &1`,
  ("@binding:Library/calc_real.ml:432:4:REALCALC_ADD:0", {miz|parameter n' n be num;
parameter a b c x y be real;
n + 2 = n'
==> abs (a - &2 pow n' * x) < &1
==> abs (b - &2 pow n' * y) < &1
==> abs (&4 * c - (a + b)) <= &2
==> abs (c - &2 pow n * (x + y)) < &1
proof
  abs (a - &2 pow (n + 2) * x) < &1
  ==> abs (b - &2 pow (n + 2) * y) < &1
  ==> abs (&4 * c - (a + b)) <= &2
  ==> abs (c - &2 pow n * (x + y)) < &1 [sufficient]
  proof
    assume abs (a - &2 pow (n + 2) * x) < &1 [hyp];
    assume abs (b - &2 pow (n + 2) * y) < &1 [hyp2];
    assume abs (&4 * c - (a + b)) <= &2 [hyp3];
    exists x'. &0 < x' /\ x' * abs (c - &2 pow n * (x + y)) < x' * &1 [sufficient2]
    proof
      take &2 pow 2;
      exists x'. abs (x' - &2 pow (n + 2) * (x + y)) + abs (&4 * c - x') < &4 [sufficient8]
      proof
        take a + b;
        abs (a - &2 pow (n + 2) * x) < &1 /\ abs (b - &2 pow (n + 2) * y) < &1 [sufficient15] by ASM_REWRITE_TAC [], hyp, hyp2;
        abs (a - &2 pow (n + 2) * x) + abs (b - &2 pow (n + 2) * y) < &1 + &1 [sufficient14] by MATCH_MP_TAC REAL_LT_ADD2, sufficient15;
        abs (a - &2 pow (n + 2) * x + b - &2 pow (n + 2) * y) < &1 + &1 [sufficient13] by MATCH_MP_TAC (REAL_LET_IMP REAL_ABS_TRIANGLE), sufficient14;
        abs (a - &2 pow (n + 2) * x + b - &2 pow (n + 2) * y) < &2 [sufficient12] by GEN_REWRITE_TAC RAND_CONV [SYM (REAL_INT_REDUCE_CONV `&1 + &1`)], hyp, hyp2, hyp3, sufficient13;
        abs ((a + b) - &2 pow (n + 2) * (x + y)) < &2 [sufficient11] by ONCE_REWRITE_TAC
          [REAL_ARITH
             `(x + y) - a * (u + v) = (x - a * u) + (y - a * v)`], sufficient12;
        abs ((a + b) - &2 pow (n + 2) * (x + y)) < &2 /\
        abs (&4 * c - (a + b)) <= &2 [sufficient10] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient11;
        abs ((a + b) - &2 pow (n + 2) * (x + y)) + abs (&4 * c - (a + b)) <
        &2 + &2 [sufficient9] by MATCH_MP_TAC REAL_LTE_ADD2, sufficient10;
      qed by GEN_REWRITE_TAC RAND_CONV [SYM (REAL_INT_REDUCE_CONV `&2 + &2`)], hyp, hyp2, hyp3, sufficient9;
      abs (&4 * c - &2 pow (n + 2) * (x + y)) < &4 [sufficient7] by MATCH_MP_TAC REAL_ABS_TRIANGLE_LEMMA, sufficient8;
      abs (&2 pow 2 * c - &2 pow (n + 2) * (x + y)) < &2 pow 2 [sufficient6] by SUBST1_TAC (REAL_INT_REDUCE_CONV `&2 pow 2`), hyp, hyp2, hyp3, sufficient7;
      abs (&2 pow 2 * c - &2 pow (2 + n) * (x + y)) < &2 pow 2 [sufficient5] by ONCE_REWRITE_TAC [ADD_SYM], sufficient6;
      abs (&2 pow 2 * c - &2 pow 2 * &2 pow n * (x + y)) < &2 pow 2 [sufficient4] by REWRITE_TAC [REAL_MUL_ASSOC; GSYM REAL_POW_ADD], sufficient5;
      true /\ &2 pow 2 * abs (c - &2 pow n * (x + y)) < &2 pow 2 * &1 [sufficient3] by REWRITE_TAC [REAL_ABS_LEMMA; REAL_SUB_LDISTRIB; REAL_MUL_RID], sufficient4;
    qed by CONV_TAC (LAND_CONV REAL_INT_REDUCE_CONV), hyp, hyp2, hyp3, sufficient3;
  qed by MATCH_MP_TAC REAL_LT_LCANCEL_IMP, sufficient2;
qed by DISCH_THEN ((o) SUBST_ALL_TAC SYM), sufficient;
|miz}));;

let REALCALC_MUL = Miz3_inline.prove
 (`abs(a - &2 pow k * x) < &1 ==>
   abs(b - &2 pow l * y) < &1 ==>
   (n + m = k + l) ==>
   &2 * (abs(a) + abs(b) + &1) <= &2 pow m ==>
   &2 * abs(&2 pow m * c - a * b) <= &2 pow m
   ==> abs(c - &2 pow n * (x * y)) < &1`,
  ("@binding:Library/calc_real.ml:455:4:REALCALC_MUL:0", {miz|parameter k l m n be num;
parameter a b c x y be real;
abs (a - &2 pow k * x) < &1
==> abs (b - &2 pow l * y) < &1
==> n + m = k + l
==> &2 * (abs a + abs b + &1) <= &2 pow m
==> &2 * abs (&2 pow m * c - a * b) <= &2 pow m
==> abs (c - &2 pow n * x * y) < &1
proof
  assume abs (a - &2 pow k * x) < &1 [hyp];
  assume abs (b - &2 pow l * y) < &1 [hyp2];
  assume n + m = k + l [hyp3];
  assume &2 * (abs a + abs b + &1) <= &2 pow m [hyp4];
  assume &2 * abs (&2 pow m * c - a * b) <= &2 pow m [hyp5];
  exists x'. &0 < x' /\ x' * abs (c - &2 pow n * x * y) < x' * &1 [sufficient]
  proof
    take &2 pow m;
    exists x'.
        &0 < x' /\
        x' * abs (&2 pow m * c - &2 pow m * &2 pow n * x * y) <
        x' * &2 pow m * &1 [sufficient3]
    proof
      take &2;
      exists y'.
          &2 * abs (&2 pow m * c - &2 pow m * &2 pow n * x * y) <= y' /\
          y' < &2 pow m + &2 pow m [sufficient7]
      proof
        take &2 * abs (&2 pow m * c - a * b) +
        &2 * abs (a * b - &2 pow m * &2 pow n * x * y);
        exists d. abs d < &1 /\ &2 pow k * x = a + d [first]
        proof
          take &2 pow k * x - a;
          abs (a - &2 pow k * x) < &1
          ==> abs (&2 pow k * x - a) < &1 /\ &2 pow k * x = a + &2 pow k * x - a [sufficient17] by REAL_ARITH_TAC, hyp2, hyp3, hyp4, hyp5;
        qed by MATCH_MP_TAC, sufficient17, hyp;
        (exists d. abs d < &1 /\ &2 pow k * x = a + d)
        ==> &2 * abs (a * b - (&2 pow k * x) * &2 pow l * y) < &2 pow m [second]
        proof
          now [sufficient18]
            let d be real;
            assume abs d < &1 [hyp6];
            thus &2 * abs (a * b - (a + d) * &2 pow l * y) < &2 pow m
            proof
              exists e. abs e < &1 /\ &2 pow l * y = b + e [first2]
              proof
                take &2 pow l * y - b;
                abs (b - &2 pow l * y) < &1
                ==> abs (&2 pow l * y - b) < &1 /\ &2 pow l * y = b + &2 pow l * y - b [sufficient19] by REAL_ARITH_TAC, hyp, hyp3, hyp4, hyp5, hyp6;
              qed by MATCH_MP_TAC, sufficient19, hyp2;
              (exists e. abs e < &1 /\ &2 pow l * y = b + e)
              ==> &2 * abs (a * b - (a + d) * &2 pow l * y) < &2 pow m [second2]
              proof
                now [sufficient20]
                  let e be real;
                  assume abs e < &1 [hyp7];
                  thus &2 * abs (a * b - (a + d) * (b + e)) < &2 pow m
                  proof
                    exists y. &2 * abs (a * b - (a + d) * (b + e)) < y /\ y <= &2 pow m [sufficient21]
                    proof
                      take &2 * (abs a * &1 + abs b * &1 + &1 * &1);
                      thus &2 * abs (a * b - (a + d) * (b + e)) <
                      &2 * (abs a * &1 + abs b * &1 + &1 * &1)
                      proof
                        exists y.
                            abs (a * b - (a + d) * (b + e)) <= y /\
                            y < abs a * &1 + abs b * &1 + &1 * &1 [sufficient25]
                        proof
                          take abs a * abs e + abs b * abs d + abs d * abs e;
                          thus abs (a * b - (a + d) * (b + e)) <=
                          abs a * abs e + abs b * abs d + abs d * abs e by (REWRITE_TAC [GSYM REAL_ABS_MUL] THEN REAL_ARITH_TAC), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
                          thus abs a * abs e + abs b * abs d + abs d * abs e <
                          abs a * &1 + abs b * &1 + &1 * &1
                          proof
                            abs a * abs e <= abs a * &1 /\
                            abs b * abs d + abs d * abs e < abs b * &1 + &1 * &1 [sufficient26]
                            proof
                              thus abs a * abs e <= abs a * &1
                              proof
                                abs e <= &1 [sufficient32] by MATCH_MP_TAC REAL_LT_IMP_LE, hyp7;
                                &0 <= abs a /\ abs e <= &1 [sufficient31] by REWRITE_TAC [REAL_ABS_POS], sufficient32;
                              qed by MATCH_MP_TAC REAL_LE_LMUL, sufficient31;
                              thus abs b * abs d + abs d * abs e < abs b * &1 + &1 * &1
                              proof
                                abs b * abs d <= abs b * &1 /\ abs d * abs e < &1 * &1 [sufficient27]
                                proof
                                  thus abs b * abs d <= abs b * &1
                                  proof
                                    abs d <= &1 [sufficient30] by MATCH_MP_TAC REAL_LT_IMP_LE, hyp6;
                                    &0 <= abs b /\ abs d <= &1 [sufficient29] by REWRITE_TAC [REAL_ABS_POS], sufficient30;
                                  qed by MATCH_MP_TAC REAL_LE_LMUL, sufficient29;
                                  thus abs d * abs e < &1 * &1
                                  proof
                                    &0 <= abs d /\ abs d < &1 /\ &0 <= abs e /\ abs e < &1 [sufficient28] by ASM_REWRITE_TAC [REAL_ABS_POS], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
                                  qed by MATCH_MP_TAC REAL_LT_MUL2, sufficient28;
                                end;
                              qed by MATCH_MP_TAC REAL_LET_ADD2, sufficient27;
                            end;
                          qed by MATCH_MP_TAC REAL_LET_ADD2, sufficient26;
                        end;
                        abs (a * b - (a + d) * (b + e)) < abs a * &1 + abs b * &1 + &1 * &1 [sufficient24] by MATCH_MP_TAC REAL_LET_TRANS, sufficient25;
                        true /\
                        abs (a * b - (a + d) * (b + e)) < abs a * &1 + abs b * &1 + &1 * &1 [sufficient23] by REWRITE_TAC [], sufficient24;
                        &0 < &2 /\
                        abs (a * b - (a + d) * (b + e)) < abs a * &1 + abs b * &1 + &1 * &1 [sufficient22] by CONV_TAC (LAND_CONV ((o) EQT_INTRO REAL_ARITH)), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient23;
                      qed by MATCH_MP_TAC REAL_LT_LMUL, sufficient22;
                      thus &2 * (abs a * &1 + abs b * &1 + &1 * &1) <= &2 pow m by ASM_REWRITE_TAC [REAL_MUL_RID], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
                    end;
                  qed by MATCH_MP_TAC REAL_LTE_TRANS, sufficient21;
                end;
              qed by DISCH_THEN (CHOOSE_THEN (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)), hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient20;
            qed by SUBGOAL_THEN `?e. abs(e) < &1 /\ (&2 pow l * y = b + e)` MP_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, first2, second2;
          end;
        qed by DISCH_THEN (CHOOSE_THEN (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)), hyp, hyp2, hyp3, hyp4, hyp5, sufficient18;
        &2 * abs (a * b - (&2 pow k * x) * &2 pow l * y) < &2 pow m [sufficient16] by SUBGOAL_THEN `?d. abs(d) < &1 /\ (&2 pow k * x = a + d)` MP_TAC, hyp, hyp2, hyp3, hyp4, hyp5, first, second;
        &2 * abs (a * b - ((&2 pow k * &2 pow l) * x) * y) < &2 pow m [sufficient15] by ONCE_REWRITE_TAC
          [AC REAL_MUL_AC `((a * b) * c) * d = (a * c) * (b * d)`], sufficient16;
        &2 * abs (a * b - (&2 pow (k + l) * x) * y) < &2 pow m [sufficient14] by REWRITE_TAC [REAL_POW_ADD], sufficient15;
        &2 * abs (a * b - (&2 pow (n + m) * x) * y) < &2 pow m [sufficient13] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, sufficient14;
        &2 * abs (a * b - (&2 pow (m + n) * x) * y) < &2 pow m [sufficient12] by ONCE_REWRITE_TAC [ADD_SYM], sufficient13;
        &2 * abs (a * b - &2 pow m * &2 pow n * x * y) < &2 pow m [sufficient11] by REWRITE_TAC [REAL_MUL_ASSOC; GSYM REAL_POW_ADD], sufficient12;
        &2 * abs (&2 pow m * c - a * b) <= &2 pow m /\
        &2 * abs (a * b - &2 pow m * &2 pow n * x * y) < &2 pow m [sufficient10] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, sufficient11;
        &2 * abs (&2 pow m * c - a * b) +
        &2 * abs (a * b - &2 pow m * &2 pow n * x * y) <
        &2 pow m + &2 pow m [sufficient9] by MATCH_MP_TAC REAL_LET_ADD2, sufficient10;
        true /\
        &2 * abs (&2 pow m * c - a * b) +
        &2 * abs (a * b - &2 pow m * &2 pow n * x * y) <
        &2 pow m + &2 pow m [sufficient8] by REWRITE_TAC [], sufficient9;
      qed by CONV_TAC (LAND_CONV ((o) EQT_INTRO REAL_ARITH)), hyp, hyp2, hyp3, hyp4, hyp5, sufficient8;
      &2 * abs (&2 pow m * c - &2 pow m * &2 pow n * x * y) <
      &2 pow m + &2 pow m [sufficient6] by MATCH_MP_TAC REAL_LET_TRANS, sufficient7;
      &2 * abs (&2 pow m * c - &2 pow m * &2 pow n * x * y) < &2 * &2 pow m [sufficient5] by GEN_REWRITE_TAC RAND_CONV [REAL_MUL_2], hyp, hyp2, hyp3, hyp4, hyp5, sufficient6;
      true /\
      &2 * abs (&2 pow m * c - &2 pow m * &2 pow n * x * y) <
      &2 * &2 pow m * &1 [sufficient4] by REWRITE_TAC [REAL_MUL_RID], sufficient5;
    qed by CONV_TAC (LAND_CONV ((o) EQT_INTRO REAL_ARITH)), hyp, hyp2, hyp3, hyp4, hyp5, sufficient4;
    abs (&2 pow m * c - &2 pow m * &2 pow n * x * y) < &2 pow m * &1 [sufficient2] by MATCH_MP_TAC REAL_LT_LCANCEL_IMP, sufficient3;
  qed by REWRITE_TAC [REAL_LT_POW2; REAL_ABS_LEMMA; REAL_SUB_LDISTRIB], sufficient2;
qed by MATCH_MP_TAC REAL_LT_LCANCEL_IMP, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Square root.                                                              *)
(* ------------------------------------------------------------------------- *)

let REALCALC_SQRT = Miz3_inline.prove
 (`abs(a - &2 pow n * x) < &1
       ==> &1 <= x
           ==> abs(b pow 2 - &2 pow n * a) <= b
               ==> abs(b - &2 pow n * sqrt(x)) < &1`,
  ("@binding:Library/calc_real.ml:507:4:REALCALC_SQRT:0", {miz|parameter a b x be real;
parameter n be num;
abs (a - &2 pow n * x) < &1
==> &1 <= x
==> abs (b pow 2 - &2 pow n * a) <= b
==> abs (b - &2 pow n * sqrt x) < &1
proof
  assume abs (a - &2 pow n * x) < &1 [hyp];
  assume &1 <= x [hyp2];
  assume abs (b pow 2 - &2 pow n * a) <= b [hyp3];
  exists x'. &0 < x' /\ x' * abs (b - &2 pow n * sqrt x) < x' * &1 [sufficient]
  proof
    take abs (b + &2 pow n * sqrt x);
    thus &0 < abs (b + &2 pow n * sqrt x)
    proof
      exists z. abs z <= b /\ &0 < &2 pow n * sqrt x [sufficient23]
      proof
        take b pow 2 - &2 pow n * a;
        &0 < &2 pow n * sqrt x [sufficient24] by ASM_SIMP_TAC
          [REAL_POW_LT;
          REAL_OF_NUM_LT;
          ARITH;
          REAL_LT_MUL;
          SQRT_POS_LT;
          REAL_ARITH `&1 <= x ==> &0 < x`], hyp2;
      qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient24;
    qed by MATCH_MP_TAC
      (REAL_ARITH `!z. abs(z) <= b /\ &0 < c ==> &0 < abs(b + c)`), sufficient23;
    thus abs (b + &2 pow n * sqrt x) * abs (b - &2 pow n * sqrt x) <
    abs (b + &2 pow n * sqrt x) * &1
    proof
      exists y. abs (a - (&2 pow n * sqrt x) * sqrt x) < y /\ y <= sqrt x [sufficient14]
      proof
        take &1;
        now [sufficient16]
          assume &0 <= x [hyp4];
          thus &1 <= sqrt x
          proof
            sqrt x < &1 ==> x < &1 [sufficient19]
            proof
              assume sqrt x < &1 [hyp5];
              x = sqrt x pow 2 [first] by (CONV_TAC SYM_CONV THEN ASM_REWRITE_TAC [SQRT_POW2]), hyp, hyp3, hyp4, hyp5;
              sqrt x pow 2 < &1 [second]
              proof
                &0 <= sqrt x /\ sqrt x < &1 /\ &0 <= sqrt x /\ sqrt x < &1 [sufficient22] by ASM_SIMP_TAC [SQRT_POS_LE], hyp4, hyp5;
                sqrt x * sqrt x < &1 * &1 [sufficient21] by MATCH_MP_TAC REAL_LT_MUL2, sufficient22;
                sqrt x pow 2 < &1 * &1 [sufficient20] by REWRITE_TAC [POW_2], sufficient21;
              qed by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID], hyp, hyp3, hyp4, hyp5, sufficient20;
            qed by SUBGOAL_THEN `x = sqrt(x) pow 2` SUBST1_TAC, hyp, hyp3, hyp4, hyp5, first, second;
            ~(&1 <= sqrt x) ==> ~(&1 <= x) [sufficient18] by REWRITE_TAC [REAL_NOT_LE], sufficient19;
            &1 <= x ==> &1 <= sqrt x [sufficient17] by CONV_TAC CONTRAPOS_CONV, hyp, hyp3, hyp4, sufficient18;
          qed by MATCH_MP_TAC, sufficient17, hyp2;
        end;
        &1 <= sqrt x [sufficient15] by FIRST_ASSUM
          ((o) ASSUME_TAC (MATCH_MP (REAL_ARITH `&1 <= x ==> &0 <= x`))), hyp, hyp2, hyp3, sufficient16;
      qed by ASM_SIMP_TAC
        [GSYM REAL_MUL_ASSOC;
        GSYM POW_2;
        SQRT_POW_2;
        REAL_ARITH `&1 <= x ==> &0 <= x`], hyp, hyp2, hyp3, sufficient15;
      abs (a - (&2 pow n * sqrt x) * sqrt x) < sqrt x [sufficient13] by MATCH_MP_TAC REAL_LTE_TRANS, sufficient14;
      abs (a - sqrt x * &2 pow n * sqrt x) < sqrt x [sufficient12] by ONCE_REWRITE_TAC [REAL_MUL_SYM], sufficient13;
      &0 < &2 pow n /\ abs (a - sqrt x * &2 pow n * sqrt x) < sqrt x [sufficient11] by SIMP_TAC [REAL_POW_LT; REAL_OF_NUM_LT; ARITH], hyp, hyp2, hyp3, sufficient12;
      &2 pow n * abs (a - sqrt x * &2 pow n * sqrt x) < &2 pow n * sqrt x [sufficient10] by MATCH_MP_TAC REAL_LT_LMUL, sufficient11;
      abs (&2 pow n) * abs (a - sqrt x * &2 pow n * sqrt x) <
      &2 pow n * sqrt x [sufficient9] by REWRITE_TAC [REAL_ABS_POW; REAL_ABS_NUM], sufficient10;
      abs (&2 pow n) * abs (a - sqrt x * &2 pow n * sqrt x) <
      abs (b + &2 pow n * sqrt x) - b [sufficient8] by MATCH_MP_TAC (REAL_ARITH `a < c ==> a < abs(b + c) - b`), sufficient9;
      abs (&2 pow n * a - &2 pow n * sqrt x * &2 pow n * sqrt x) <
      abs (b + &2 pow n * sqrt x) - b [sufficient7] by REWRITE_TAC [GSYM REAL_SUB_LDISTRIB; REAL_ABS_MUL], sufficient8;
      abs (&2 pow n * a - (&2 pow n * sqrt x) pow 2) <
      abs (b + &2 pow n * sqrt x) - b [sufficient6] by REWRITE_TAC [REAL_POW_2; GSYM REAL_MUL_ASSOC], sufficient7;
      abs (b * b - &2 pow n * a) <= b /\
      abs (&2 pow n * a - (&2 pow n * sqrt x) * &2 pow n * sqrt x) <
      abs (b + &2 pow n * sqrt x) - b [sufficient5] by ASM_REWRITE_TAC [GSYM REAL_POW_2], hyp, hyp2, hyp3, sufficient6;
      exists c d.
          abs (b * b - c) <= d /\
          abs (c - (&2 pow n * sqrt x) * &2 pow n * sqrt x) <
          abs (b + &2 pow n * sqrt x) - d [sufficient4] by MAP_EVERY EXISTS_TAC [`&2 pow n * a`; `b:real`], hyp, hyp2, hyp3, sufficient5;
      abs (b * b - (&2 pow n * sqrt x) * &2 pow n * sqrt x) <
      abs (b + &2 pow n * sqrt x) [sufficient3] by MATCH_MP_TAC
        (REAL_ARITH
           `!c d. abs(b - c) <= d /\ abs(c - a) < e - d
                ==> abs(b - a) < e`), sufficient4;
      abs ((b + &2 pow n * sqrt x) * (b - &2 pow n * sqrt x)) <
      abs (b + &2 pow n * sqrt x) [sufficient2] by ONCE_REWRITE_TAC
        [REAL_ARITH `(a + b) * (a - b) = a * a - b * b`], sufficient3;
    qed by REWRITE_TAC [GSYM REAL_ABS_MUL; REAL_MUL_RID], sufficient2;
  end;
qed by MATCH_MP_TAC REAL_LT_LCANCEL_IMP, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lemmas common to all the Taylor series error analyses.                    *)
(* ------------------------------------------------------------------------- *)

let STEP_LEMMA1 = Miz3_inline.prove
 (`!a b c d x y.
        abs(a - c) <= x /\ abs(b - d) <= y
        ==> abs(a * b - c * d) <= abs(c) * y + abs(d) * x + x * y`,
  ("@binding:Library/calc_real.ml:551:4:STEP_LEMMA1:0", {miz|!(a:real) (b:real) (c:real) (d:real) (x:real) (y:real).
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (a:real) (c:real)))
    (x:real) /\
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (b:real) (d:real)))
    (y:real)
    ==> (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) (a:real) (b:real))
        ((real_mul:real->real->real) (c:real) (d:real))))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_abs:real->real) (c:real))
         (y:real))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_abs:real->real) (d:real))
         (x:real))
        ((real_mul:real->real->real) (x:real) (y:real)))) [1]
proof
  let a b c d x y be real;
  !(u:real).
      (real_sub:real->real->real) (a:real) (c:real) = (u:real)
      ==> (real_le:real->real->bool) ((real_abs:real->real) (u:real))
          (x:real) /\
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (b:real) (d:real)))
          (y:real)
      ==> (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) (a:real) (b:real))
          ((real_mul:real->real->real) (c:real) (d:real))))
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_abs:real->real) (c:real))
           (y:real))
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_abs:real->real) (d:real))
           (x:real))
          ((real_mul:real->real->real) (x:real) (y:real)))) [2]
  proof
    let u be real;
    assume (real_sub:real->real->real) (a:real) (c:real) = (u:real) [3];
    !(v:real).
        (real_sub:real->real->real) (b:real) (d:real) = (v:real)
        ==> (real_le:real->real->bool) ((real_abs:real->real) (u:real))
            (x:real) /\
            (real_le:real->real->bool) ((real_abs:real->real) (v:real))
            (y:real)
        ==> (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real) (a:real) (b:real))
            ((real_mul:real->real->real) (c:real) (d:real))))
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_abs:real->real) (c:real))
             (y:real))
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_abs:real->real) (d:real))
             (x:real))
            ((real_mul:real->real->real) (x:real) (y:real)))) [4]
    proof
      let v be real;
      assume (real_sub:real->real->real) (b:real) (d:real) = (v:real) [5];
      (real_sub:real->real->real) (b:real) (d:real) = (v:real) /\
      (real_sub:real->real->real) (a:real) (c:real) = (u:real)
      ==> (a:real) = (real_add:real->real->real) (c:real) (u:real) [6]
        from REAL_ARITH_TAC;
      (a:real) = (real_add:real->real->real) (c:real) (u:real) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),3,5,6;
      (real_sub:real->real->real) (b:real) (d:real) = (v:real) /\
      (real_sub:real->real->real) (a:real) (c:real) = (u:real)
      ==> (b:real) = (real_add:real->real->real) (d:real) (v:real) [8]
        from REAL_ARITH_TAC;
      (b:real) = (real_add:real->real->real) (d:real) (v:real) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),3,5,8;
      (real_le:real->real->bool) ((real_abs:real->real) (v:real))
      (y:real)
      ==> (real_le:real->real->bool) ((real_abs:real->real) (u:real))
          (x:real)
      ==> (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real)
            ((real_add:real->real->real) (c:real) (u:real))
           ((real_add:real->real->real) (d:real) (v:real)))
          ((real_mul:real->real->real) (c:real) (d:real))))
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_abs:real->real) (c:real))
           (y:real))
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_abs:real->real) (d:real))
           (x:real))
          ((real_mul:real->real->real) (x:real) (y:real)))) [10]
      proof
        assume (real_le:real->real->bool)
               ((real_abs:real->real) (v:real))
               (y:real) [11];
        assume (real_le:real->real->bool) ((real_abs:real->real) (u:real))
               (x:real) [12];
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_abs:real->real) (c:real)) /\
        (real_le:real->real->bool) ((real_abs:real->real) (v:real))
        (y:real) [13]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_ABS_POS]),3,5,12,11;
        (real_le:real->real->bool)
        ((real_mul:real->real->real) ((real_abs:real->real) (c:real))
        ((real_abs:real->real) (v:real)))
        ((real_mul:real->real->real) ((real_abs:real->real) (c:real))
        (y:real)) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),3,5,12,11,13;
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_mul:real->real->real) (c:real) (v:real)))
        ((real_mul:real->real->real) ((real_abs:real->real) (c:real))
        (y:real)) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_MUL]),3,5,12,11,14;
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_abs:real->real) (d:real)) /\
        (real_le:real->real->bool) ((real_abs:real->real) (u:real))
        (x:real) [16]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_ABS_POS]),3,5,12,11;
        (real_le:real->real->bool)
        ((real_mul:real->real->real) ((real_abs:real->real) (d:real))
        ((real_abs:real->real) (u:real)))
        ((real_mul:real->real->real) ((real_abs:real->real) (d:real))
        (x:real)) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),3,5,12,11,16;
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_mul:real->real->real) (d:real) (u:real)))
        ((real_mul:real->real->real) ((real_abs:real->real) (d:real))
        (x:real)) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_MUL]),3,5,12,11,17;
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_abs:real->real) (u:real)) /\
        (real_le:real->real->bool) ((real_abs:real->real) (u:real))
        (x:real) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_abs:real->real) (v:real)) /\
        (real_le:real->real->bool) ((real_abs:real->real) (v:real))
        (y:real) [19]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_ABS_POS]),3,5,12,11;
        (real_le:real->real->bool)
        ((real_mul:real->real->real) ((real_abs:real->real) (u:real))
        ((real_abs:real->real) (v:real)))
        ((real_mul:real->real->real) (x:real) (y:real)) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL2),3,5,12,11,19;
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_mul:real->real->real) (u:real) (v:real)))
        ((real_mul:real->real->real) (x:real) (y:real)) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_MUL]),3,5,12,11,20;
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (c:real) (v:real))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (d:real) (u:real))
        ((real_mul:real->real->real) (u:real) (v:real)))))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_abs:real->real) (c:real))
         (y:real))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_abs:real->real) (d:real))
         (x:real))
        ((real_mul:real->real->real) (x:real) (y:real)))) [22] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 3 (REPEAT
  (then_
     (then_ (MATCH_MP_TAC (REAL_LE_IMP REAL_ABS_TRIANGLE))
        (MATCH_MP_TAC REAL_LE_ADD2)) CONJ_TAC)),3,5,12,11,15,18,21;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SUBST1_TAC
  (REAL_ARITH
     (parse_term "(c + u) * (d + v) - c * d = c * v + d * u + u * v"))),3,5,12,11,22;
      (real_le:real->real->bool) ((real_abs:real->real) (u:real))
      (x:real) /\
      (real_le:real->real->bool) ((real_abs:real->real) (v:real))
      (y:real)
      ==> (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real)
            ((real_add:real->real->real) (c:real) (u:real))
           ((real_add:real->real->real) (d:real) (v:real)))
          ((real_mul:real->real->real) (c:real) (d:real))))
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_abs:real->real) (c:real))
           (y:real))
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_abs:real->real) (d:real))
           (x:real))
          ((real_mul:real->real->real) (x:real) (y:real)))) [23]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),3,5,10;
      (real_le:real->real->bool) ((real_abs:real->real) (u:real))
      (x:real) /\
      (real_le:real->real->bool) ((real_abs:real->real) (v:real))
      (y:real)
      ==> (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real)
            ((real_add:real->real->real) (c:real) (u:real))
           (b:real))
          ((real_mul:real->real->real) (c:real) (d:real))))
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_abs:real->real) (c:real))
           (y:real))
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_abs:real->real) (d:real))
           (x:real))
          ((real_mul:real->real->real) (x:real) (y:real)))) [24]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "b = d + v") SUBST1_TAC),3,5,9,23;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "a = c + u") SUBST1_TAC),3,5,7,24;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ABBREV_TAC (parse_term "v = b - d")),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (ABBREV_TAC (parse_term "u = a - c")),2;
|miz}));;

let STEP_LEMMA2 = Miz3_inline.prove
 (`!n s t u x y k l a d.
        &0 < a /\
        &0 < d /\
        abs(s - &2 pow n * x) <= k /\
        abs(t - &2 pow n * y) <= l /\
        &2 * abs(u * &2 pow n * d - a * s * t) <= &2 pow n * d
        ==> abs(u - &2 pow n * (a / d) * (x * y)) <=
            (a / d) * (abs(x) + k / (&2 pow n)) * l +
            ((a / d) * k * abs(y) + &1 / &2)`,
   ("@binding:Library/calc_real.ml:571:4:STEP_LEMMA2:0", {miz|forall n s t u x y k l a d.
    &0 < a /\
    &0 < d /\
    abs (s - &2 pow n * x) <= k /\
    abs (t - &2 pow n * y) <= l /\
    &2 * abs (u * &2 pow n * d - a * s * t) <= &2 pow n * d
    ==> abs (u - &2 pow n * a / d * x * y) <=
        a / d * (abs x + k / &2 pow n) * l +
        a / d * k * abs y +
        &1 / &2
proof
  let n be num;
  let s t u x y k l a d be real;
  now [sufficient]
    assume &0 < a [hyp];
    thus &0 < d /\
    abs (s - &2 pow n * x) <= k /\
    abs (t - &2 pow n * y) <= l /\
    &2 * abs (u * &2 pow n * d - a * s * t) <= &2 pow n * d
    ==> abs (u - &2 pow n * a / d * x * y) <=
        a / d * (abs x + k / &2 pow n) * l + a / d * k * abs y + &1 / &2
    proof
      now [sufficient2]
        assume &0 < d [hyp2];
        thus abs (s - &2 pow n * x) <= k /\
        abs (t - &2 pow n * y) <= l /\
        &2 * abs (u * &2 pow n * d - a * s * t) <= &2 pow n * d
        ==> abs (u - &2 pow n * a / d * x * y) <=
            a / d * (abs x + k / &2 pow n) * l + a / d * k * abs y + &1 / &2
        proof
          now [sufficient4]
            assume abs (s * t - (&2 pow n * x) * &2 pow n * y) <=
            abs (&2 pow n * x) * l + abs (&2 pow n * y) * k + k * l [hyp3];
            assume &2 * abs (u * &2 pow n * d - a * s * t) <= &2 pow n * d [hyp4];
            thus abs (u - &2 pow n * a / d * x * y) <=
            a / d * (abs x + k / &2 pow n) * l + a / d * k * abs y + &1 / &2
            proof
              &0 < &2 * &2 pow n * d [fact]
              proof
                &0 < &2 [branch4] by REAL_ARITH_TAC, hyp, hyp2, hyp3, hyp4;
                &0 < &2 pow n [branch5] by ASM_REWRITE_TAC [REAL_LT_POW2];
              qed by REPEAT (then_ (MATCH_MP_TAC REAL_LT_MUL) CONJ_TAC), hyp, hyp2, hyp3, hyp4, branch4, branch5, hyp2;
              exists x'.
                  &0 < x' /\
                  x' * abs (u - &2 pow n * a / d * x * y) <=
                  x' *
                  (a / d * (abs x + k / &2 pow n) * l + a / d * k * abs y + &1 / &2) [sufficient5]
              proof
                take &2 * &2 pow n * d;
                forall z. (&2 * &2 pow n * d) * abs z = abs ((&2 * &2 pow n * d) * z) [first]
                proof
                  let z be real;
                  &0 < &2 * &2 pow n * d ==> &2 * &2 pow n * d = abs (&2 * &2 pow n * d) [sufficient11] by REAL_ARITH_TAC, hyp, hyp2, hyp3, hyp4;
                  &2 * &2 pow n * d = abs (&2 * &2 pow n * d) [sufficient10] by MATCH_MP_TAC, sufficient11, fact;
                  (*) (&2 * &2 pow n * d) = (*) (abs (&2 * &2 pow n * d)) [sufficient9] by AP_TERM_TAC, sufficient10;
                  (&2 * &2 pow n * d) * abs z = abs (&2 * &2 pow n * d) * abs z [sufficient8] by AP_THM_TAC, hyp, hyp2, hyp3, hyp4, fact, sufficient9;
                qed by ONCE_REWRITE_TAC [REAL_ABS_MUL], sufficient8;
                abs ((&2 * &2 pow n * d) * (u - &2 pow n * (a * inv d) * x * y)) <=
                ((&2 * &2 pow n * d) * (a * inv d) * abs x * l +
                 (&2 * &2 pow n * d) * (a * inv d) * (k * inv (&2 pow n)) * l) +
                (&2 * &2 pow n * d) * (a * inv d) * k * abs y +
                (&2 * &2 pow n * d) * &1 * inv (&2) [second]
                proof
                  exists b.
                      abs ((&2 * &2 pow n * d) * u - b) +
                      abs (b - (&2 * &2 pow n * d) * &2 pow n * (a * inv d) * x * y) <=
                      ((&2 * &2 pow n * d) * (a * inv d) * abs x * l +
                       (&2 * &2 pow n * d) * (a * inv d) * (k * inv (&2 pow n)) * l) +
                      (&2 * &2 pow n * d) * (a * inv d) * k * abs y +
                      (&2 * &2 pow n * d) * &1 * inv (&2) [sufficient13]
                  proof
                    take &2 * a * s * t;
                    inv (&2) * &2 = &1 /\ inv (&2 pow n) * &2 pow n = &1 /\ inv d * d = &1 [first2]
                    proof
                      inv (&2) * &2 = &1 [branch]
                      proof
                        &0 < d ==> ~(&2 = &0) [sufficient17] by REAL_ARITH_TAC, hyp, hyp3, hyp4, fact;
                        ~(&2 = &0) [sufficient16] by MATCH_MP_TAC, sufficient17, hyp2;
                      qed by MATCH_MP_TAC REAL_MUL_LINV, sufficient16;
                      inv (&2 pow n) * &2 pow n = &1 [branch2]
                      proof
                        &0 < d ==> ~(&2 = &0 /\ ~(n = 0)) [sufficient20] by REAL_ARITH_TAC, hyp, hyp3, hyp4, fact;
                        ~(&2 = &0 /\ ~(n = 0)) [sufficient19] by MATCH_MP_TAC, sufficient20, hyp2;
                        ~(&2 pow n = &0) [sufficient18] by REWRITE_TAC [REAL_POW_EQ_0], sufficient19;
                      qed by MATCH_MP_TAC REAL_MUL_LINV, sufficient18;
                      inv d * d = &1 [branch3]
                      proof
                        &0 < d ==> ~(d = &0) [sufficient22] by REAL_ARITH_TAC, hyp, hyp3, hyp4, fact;
                        ~(d = &0) [sufficient21] by MATCH_MP_TAC, sufficient22, hyp2;
                      qed by MATCH_MP_TAC REAL_MUL_LINV, sufficient21;
                    qed by REPEAT CONJ_TAC, hyp, hyp2, hyp3, hyp4, fact, branch, branch2, branch3;
                    now [second2]
                      assume inv (&2) * &2 = &1 [hyp5];
                      assume inv (&2 pow n) * &2 pow n = &1 [hyp6];
                      assume inv d * d = &1 [hyp7];
                      thus abs (&2 * &2 pow n * d * u - &2 * a * s * t) +
                      abs (&2 * a * s * t - &2 * &2 pow n * d * &2 pow n * a * inv d * x * y) <=
                      &2 * &2 pow n * d * &1 * inv (&2) +
                      (&2 * &2 pow n * d * a * inv d * abs x * l +
                       &2 * &2 pow n * d * a * inv d * k * inv (&2 pow n) * l) +
                      &2 * &2 pow n * d * a * inv d * k * abs y
                      proof
                        abs (&2 * &2 pow n * d * u - &2 * a * s * t) <=
                        &2 * &2 pow n * d * &1 * inv (&2) /\
                        abs (&2 * a * s * t - &2 * &2 pow n * d * &2 pow n * a * inv d * x * y) <=
                        (&2 * &2 pow n * d * a * inv d * abs x * l +
                         &2 * &2 pow n * d * a * inv d * k * inv (&2 pow n) * l) +
                        &2 * &2 pow n * d * a * inv d * k * abs y [sufficient23]
                        proof
                          thus abs (&2 * &2 pow n * d * u - &2 * a * s * t) <=
                          &2 * &2 pow n * d * &1 * inv (&2)
                          proof
                            &2 * abs ((&2 pow n * d) * u - (a * s) * t) <= &2 pow n * d [sufficient43] by (GEN_REWRITE_TAC ((o) ((o) LAND_CONV (funpow 2 RAND_CONV)) LAND_CONV)
                              [REAL_MUL_SYM] THEN ASM_REWRITE_TAC [GSYM REAL_MUL_ASSOC]), hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp6, hyp7;
                            &2 * abs (&2 pow n * d * u - a * s * t) <= &2 pow n * d [sufficient42] by REWRITE_TAC [REAL_MUL_ASSOC], sufficient43;
                            abs (&2 * &2 pow n * d * u - &2 * a * s * t) <= &2 pow n * d [sufficient41] by REWRITE_TAC [GSYM REAL_SUB_LDISTRIB; GSYM REAL_ABS_LEMMA1], sufficient42;
                            abs (&2 * &2 pow n * d * u - &2 * a * s * t) <=
                            (&2 pow n * d * &1 * inv (&2)) * &2 [sufficient40] by ASM_REWRITE_TAC [GSYM REAL_MUL_ASSOC; REAL_MUL_RID], hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp6, hyp7, sufficient41;
                          qed by GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM], hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp6, hyp7, sufficient40;
                          thus abs (&2 * a * s * t - &2 * &2 pow n * d * &2 pow n * a * inv d * x * y) <=
                          (&2 * &2 pow n * d * a * inv d * abs x * l +
                           &2 * &2 pow n * d * a * inv d * k * inv (&2 pow n) * l) +
                          &2 * &2 pow n * d * a * inv d * k * abs y
                          proof
                            abs a = a [first3]
                            proof
                              &0 < a ==> abs a = a [sufficient37] by REAL_ARITH_TAC, hyp2, hyp3, hyp4, fact, hyp5, hyp6, hyp7;
                            qed by MATCH_MP_TAC, sufficient37, hyp;
                            a * abs (s * t - (&2 pow n * x) * &2 pow n * y) <=
                            a * ((&2 pow n * abs x) * l + (&2 pow n * abs y) * k + k * l) [second3]
                            proof
                              &0 <= a [sufficient39] by MATCH_MP_TAC REAL_LT_IMP_LE, hyp;
                              &0 <= a /\
                              abs (s * t - (&2 pow n * x) * &2 pow n * y) <=
                              (&2 pow n * abs x) * l + (&2 pow n * abs y) * k + k * l [sufficient38] by ASM_REWRITE_TAC [REAL_ABS_LEMMA], hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp6, hyp7, sufficient39;
                            qed by MATCH_MP_TAC REAL_LE_LMUL, sufficient38;
                            abs a * abs (s * t - (&2 pow n * x) * &2 pow n * y) <=
                            a * ((&2 pow n * abs x) * l + (&2 pow n * abs y) * k + k * l) [sufficient36] by SUBGOAL_THEN `abs(a) = a` SUBST1_TAC, hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp6, hyp7, first3, second3;
                            abs (a * (s * t - (&2 pow n * x) * &2 pow n * y)) <=
                            a * ((&2 pow n * abs x) * l + (&2 pow n * abs y) * k + k * l) [sufficient35] by REWRITE_TAC [REAL_ABS_MUL], sufficient36;
                            abs (a * s * t - a * (&2 pow n * x) * &2 pow n * y) <=
                            a * (&2 pow n * abs x) * l + a * (&2 pow n * abs y) * k + a * k * l [sufficient34] by REWRITE_TAC [GSYM REAL_ADD_LDISTRIB; GSYM REAL_SUB_LDISTRIB], sufficient35;
                            abs (a * s * t - a * (&2 pow n * x) * (&2 pow n * y) * inv d * d) <=
                            a * (&2 pow n * abs x) * l * inv d * d +
                            a * (&2 pow n * abs y) * k * inv d * d +
                            a * (k * l) * (inv (&2 pow n) * &2 pow n) * inv d * d [sufficient33] by ASM_REWRITE_TAC [REAL_MUL_RID], hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp6, hyp7, sufficient34;
                            abs (a * s * t - a * (&2 pow n * x) * (&2 pow n * y) * inv d * d) <=
                            (a * (&2 pow n * abs x) * l * inv d * d +
                             a * (k * l) * (inv (&2 pow n) * &2 pow n) * inv d * d) +
                            a * (&2 pow n * abs y) * k * inv d * d [sufficient32] by GEN_REWRITE_TAC RAND_CONV
                              [AC REAL_ADD_AC `(a + b) + c = a + c + b`], hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp6, hyp7, sufficient33;
                            abs (a * s * t - a * (&2 pow n * x) * (&2 pow n * y) * inv d * d) <=
                            (a * (&2 pow n * abs x) * l * inv d * d +
                             a * (k * l) * (inv (&2 pow n) * &2 pow n) * inv d * d) +
                            &2 pow n * d * a * inv d * k * abs y [sufficient31] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV)
                              [AC REAL_MUL_AC
                                 `a * b * c * d * e * f = c * (a * f) * e * (d * b)`], hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp6, hyp7, sufficient32;
                            abs (a * s * t - a * (&2 pow n * x) * (&2 pow n * y) * inv d * d) <=
                            (a * (&2 pow n * abs x) * l * inv d * d +
                             &2 pow n * d * a * inv d * k * inv (&2 pow n) * l) +
                            &2 pow n * d * a * inv d * k * abs y [sufficient30] by GEN_REWRITE_TAC ((o) ((o) RAND_CONV LAND_CONV) RAND_CONV)
                              [AC REAL_MUL_AC
                                 `a * b * c * d * e * f * g = c * (e * g) * (f * a) * (d * b)`], hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp6, hyp7, sufficient31;
                            abs (a * s * t - a * (&2 pow n * x) * (&2 pow n * y) * inv d * d) <=
                            (&2 pow n * d * a * inv d * abs x * l +
                             &2 pow n * d * a * inv d * k * inv (&2 pow n) * l) +
                            &2 pow n * d * a * inv d * k * abs y [sufficient29] by GEN_REWRITE_TAC ((o) ((o) RAND_CONV LAND_CONV) LAND_CONV)
                              [AC REAL_MUL_AC
                                 `a * b * c * d * e * f = c * (a * e) * f * (d * b)`], hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp6, hyp7, sufficient30;
                            abs (a * s * t - &2 pow n * d * &2 pow n * a * inv d * x * y) <=
                            (&2 pow n * d * a * inv d * abs x * l +
                             &2 pow n * d * a * inv d * k * inv (&2 pow n) * l) +
                            &2 pow n * d * a * inv d * k * abs y [sufficient28] by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV)
                              [AC REAL_MUL_AC
                                 `a * b * c * d * e * f * g = d * (a * f) * (c * g) * (e * b)`], hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp6, hyp7, sufficient29;
                            true /\
                            abs (a * s * t - &2 pow n * d * &2 pow n * a * inv d * x * y) <=
                            (&2 pow n * d * a * inv d * abs x * l +
                             &2 pow n * d * a * inv d * k * inv (&2 pow n) * l) +
                            &2 pow n * d * a * inv d * k * abs y [sufficient27] by REWRITE_TAC [], sufficient28;
                            &0 <= &2 /\
                            abs (a * s * t - &2 pow n * d * &2 pow n * a * inv d * x * y) <=
                            (&2 pow n * d * a * inv d * abs x * l +
                             &2 pow n * d * a * inv d * k * inv (&2 pow n) * l) +
                            &2 pow n * d * a * inv d * k * abs y [sufficient26] by CONV_TAC (LAND_CONV ((o) EQT_INTRO REAL_ARITH)), hyp, hyp2, hyp3, hyp4, fact, hyp5, hyp6, hyp7, sufficient27;
                            &2 * abs (a * s * t - &2 pow n * d * &2 pow n * a * inv d * x * y) <=
                            &2 *
                            ((&2 pow n * d * a * inv d * abs x * l +
                              &2 pow n * d * a * inv d * k * inv (&2 pow n) * l) +
                             &2 pow n * d * a * inv d * k * abs y) [sufficient25] by MATCH_MP_TAC REAL_LE_LMUL, sufficient26;
                            abs (&2 * (a * s * t - &2 pow n * d * &2 pow n * a * inv d * x * y)) <=
                            &2 *
                            ((&2 pow n * d * a * inv d * abs x * l +
                              &2 pow n * d * a * inv d * k * inv (&2 pow n) * l) +
                             &2 pow n * d * a * inv d * k * abs y) [sufficient24] by REWRITE_TAC [GSYM REAL_ABS_LEMMA1], sufficient25;
                          qed by REWRITE_TAC
                            (map ((o) GSYM (SPEC `&2`))
                               [REAL_SUB_LDISTRIB; REAL_ADD_LDISTRIB]), sufficient24;
                        end;
                      qed by MATCH_MP_TAC REAL_LE_ADD2, sufficient23;
                    end;
                    abs (&2 * &2 pow n * d * u - &2 * a * s * t) +
                    abs (&2 * a * s * t - &2 * &2 pow n * d * &2 pow n * a * inv d * x * y) <=
                    &2 * &2 pow n * d * &1 * inv (&2) +
                    (&2 * &2 pow n * d * a * inv d * abs x * l +
                     &2 * &2 pow n * d * a * inv d * k * inv (&2 pow n) * l) +
                    &2 * &2 pow n * d * a * inv d * k * abs y [sufficient15] by SUBGOAL_THEN
                      `(inv(&2) * &2 = &1) /\
                                     (inv(&2 pow n) * &2 pow n = &1) /\
                                     (inv(d) * d = &1)`
                      STRIP_ASSUME_TAC, hyp, hyp2, hyp3, hyp4, fact, first2, second2;
                    abs (&2 * &2 pow n * d * u - &2 * a * s * t) +
                    abs (&2 * a * s * t - &2 * &2 pow n * d * &2 pow n * a * inv d * x * y) <=
                    ((&2 * &2 pow n * d * a * inv d * abs x * l +
                      &2 * &2 pow n * d * a * inv d * k * inv (&2 pow n) * l) +
                     &2 * &2 pow n * d * a * inv d * k * abs y) +
                    &2 * &2 pow n * d * &1 * inv (&2) [sufficient14] by GEN_REWRITE_TAC RAND_CONV [REAL_ADD_SYM], hyp, hyp2, hyp3, hyp4, fact, sufficient15;
                  qed by REWRITE_TAC [GSYM REAL_MUL_ASSOC; REAL_ADD_ASSOC], sufficient14;
                  abs
                  ((&2 * &2 pow n * d) * u -
                   (&2 * &2 pow n * d) * &2 pow n * (a * inv d) * x * y) <=
                  ((&2 * &2 pow n * d) * (a * inv d) * abs x * l +
                   (&2 * &2 pow n * d) * (a * inv d) * (k * inv (&2 pow n)) * l) +
                  (&2 * &2 pow n * d) * (a * inv d) * k * abs y +
                  (&2 * &2 pow n * d) * &1 * inv (&2) [sufficient12] by (o) ((o) MATCH_MP_TAC GEN_ALL) REAL_ARITH
                    `abs(a - b) + abs(b - c) <= d ==> abs(a - c) <= d`, hyp, hyp2, hyp3, hyp4, fact, sufficient13;
                qed by REWRITE_TAC [REAL_SUB_LDISTRIB], sufficient12;
                (&2 * &2 pow n * d) * abs (u - &2 pow n * (a * inv d) * x * y) <=
                ((&2 * &2 pow n * d) * (a * inv d) * abs x * l +
                 (&2 * &2 pow n * d) * (a * inv d) * (k * inv (&2 pow n)) * l) +
                (&2 * &2 pow n * d) * (a * inv d) * k * abs y +
                (&2 * &2 pow n * d) * &1 * inv (&2) [sufficient7] by SUBGOAL_THEN
                  `!z. (&2 * &2 pow n * d) * abs(z) = abs((&2 * &2 pow n * d) * z)`
                  (fun th -> REWRITE_TAC [th]), hyp, hyp2, hyp3, hyp4, fact, first, second;
                (&2 * &2 pow n * d) * abs (u - &2 pow n * a / d * x * y) <=
                (&2 * &2 pow n * d) *
                (a / d * (abs x + k / &2 pow n) * l + a / d * k * abs y + &1 / &2) [sufficient6] by REWRITE_TAC [real_div; REAL_ADD_LDISTRIB; REAL_ADD_RDISTRIB], sufficient7;
              qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, fact, sufficient6;
            qed by MATCH_MP_TAC REAL_LE_LCANCEL_IMP, sufficient5;
          end;
          (abs (s - &2 pow n * x) <= k /\ abs (t - &2 pow n * y) <= l) /\
          &2 * abs (u * &2 pow n * d - a * s * t) <= &2 pow n * d
          ==> abs (u - &2 pow n * a / d * x * y) <=
              a / d * (abs x + k / &2 pow n) * l + a / d * k * abs y + &1 / &2 [sufficient3] by DISCH_THEN
            (CONJUNCTS_THEN2 ((o) ASSUME_TAC (MATCH_MP STEP_LEMMA1)) ASSUME_TAC), hyp, hyp2, sufficient4;
        qed by ONCE_REWRITE_TAC [CONJ_ASSOC], sufficient3;
      end;
    qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), hyp, sufficient2;
  end;
qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now specific instances.                                                   *)
(* ------------------------------------------------------------------------- *)

let STEP_EXP = Miz3_inline.prove
 (`abs(x) <= &1 /\
   abs(s - &2 pow n * x) <= &1 /\
   abs(t - &2 pow n * (x pow i / &(FACT i))) <= k /\
   &2 * abs(u * &2 pow n * &(SUC i) - s * t) <= &2 pow n * &(SUC i)
   ==> abs(u - &2 pow n * (x pow (SUC i)) / &(FACT(SUC i))) <=
            (&2 / &(SUC i)) * k + &1 / &(FACT(SUC i)) + &1 / &2`,
  ("@binding:Library/calc_real.ml:649:4:STEP_EXP:0", {miz|parameter s t u x k be real;
parameter n i be num;
abs x <= &1 /\
abs (s - &2 pow n * x) <= &1 /\
abs (t - &2 pow n * x pow i / &(FACT i)) <= k /\
&2 * abs (u * &2 pow n * &(SUC i) - s * t) <= &2 pow n * &(SUC i)
==> abs (u - &2 pow n * x pow SUC i / &(FACT (SUC i))) <=
    &2 / &(SUC i) * k + &1 / &(FACT (SUC i)) + &1 / &2
proof
  assume abs x <= &1 /\
  abs (s - &2 pow n * x) <= &1 /\
  abs (t - &2 pow n * x pow i / &(FACT i)) <= k /\
  &2 * abs (u * &2 pow n * &(SUC i) - s * t) <= &2 pow n * &(SUC i) [hyp];
  abs (u - &2 pow n * inv (&(SUC i)) * x * x pow i * inv (&(FACT i))) =
  abs (u - &2 pow n * (x * x pow i) * inv (&(SUC i)) * inv (&(FACT i))) /\
  inv (&(SUC i)) * (abs x + inv (&2 pow n)) * k +
  inv (&(SUC i)) * abs (x pow i * inv (&(FACT i))) +
  inv (&2) <=
  (&2 * inv (&(SUC i))) * k + inv (&(SUC i)) * inv (&(FACT i)) + inv (&2) [sufficient6]
  proof
    thus abs (u - &2 pow n * inv (&(SUC i)) * x * x pow i * inv (&(FACT i))) =
    abs (u - &2 pow n * (x * x pow i) * inv (&(SUC i)) * inv (&(FACT i))) by REWRITE_TAC [REAL_MUL_AC];
    thus inv (&(SUC i)) * (abs x + inv (&2 pow n)) * k +
    inv (&(SUC i)) * abs (x pow i * inv (&(FACT i))) +
    inv (&2) <=
    (&2 * inv (&(SUC i))) * k + inv (&(SUC i)) * inv (&(FACT i)) + inv (&2)
    proof
      &0 <= inv (&(SUC i)) /\
      (abs x + inv (&2 pow n)) * k + abs (x pow i * inv (&(FACT i))) <=
      &2 * k + inv (&(FACT i)) [sufficient10]
      proof
        thus &0 <= inv (&(SUC i))
        proof
          &0 <= &(SUC i) [sufficient26] by REWRITE_TAC [REAL_OF_NUM_LE; LE_0];
        qed by MATCH_MP_TAC REAL_LE_INV, sufficient26;
        thus (abs x + inv (&2 pow n)) * k + abs (x pow i * inv (&(FACT i))) <=
        &2 * k + inv (&(FACT i))
        proof
          (abs x + inv (&2 pow n)) * k <= &2 * k /\
          abs (x pow i * inv (&(FACT i))) <= inv (&(FACT i)) [sufficient11]
          proof
            thus (abs x + inv (&2 pow n)) * k <= &2 * k
            proof
              abs x + inv (&2 pow n) <= &2 /\ &0 <= k [sufficient20]
              proof
                thus abs x + inv (&2 pow n) <= &2
                proof
                  &1 <= &2 pow n [sufficient25] by REWRITE_TAC [REAL_LE_POW2];
                  inv (&2 pow n) <= &1 [sufficient24] by MATCH_MP_TAC REAL_INV_LE_1, sufficient25;
                  abs x <= &1 /\ inv (&2 pow n) <= &1 [sufficient23] by ASM_REWRITE_TAC [], hyp, sufficient24;
                  abs x + inv (&2 pow n) <= &1 + &1 [sufficient22] by MATCH_MP_TAC REAL_LE_ADD2, sufficient23;
                qed by GEN_REWRITE_TAC RAND_CONV [REAL_ARITH `&2 = &1 + &1`], hyp, sufficient22;
                thus &0 <= k
                proof
                  exists y. &0 <= y /\ y <= k [sufficient21]
                  proof
                    take abs (t - &2 pow n * x pow i / &(FACT i));
                  qed by ASM_REWRITE_TAC [REAL_ABS_POS], hyp;
                qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient21;
              end;
            qed by MATCH_MP_TAC REAL_LE_RMUL, sufficient20;
            thus abs (x pow i * inv (&(FACT i))) <= inv (&(FACT i))
            proof
              abs (x pow i) <= &1 /\ abs (inv (&(FACT i))) <= inv (&(FACT i)) [sufficient15]
              proof
                thus abs (x pow i) <= &1
                proof
                  &0 <= abs x /\ abs x <= &1 [sufficient19] by ASM_REWRITE_TAC [REAL_ABS_POS], hyp;
                  abs x pow i <= &1 [sufficient18] by MATCH_MP_TAC REAL_POW_1_LE, sufficient19;
                qed by REWRITE_TAC [REAL_ABS_POW], sufficient18;
                thus abs (inv (&(FACT i))) <= inv (&(FACT i))
                proof
                  &0 <= &(FACT i) [sufficient17] by REWRITE_TAC [REAL_OF_NUM_LE; LE_0];
                  &0 <= inv (&(FACT i)) [sufficient16] by MATCH_MP_TAC REAL_LE_INV, sufficient17;
                qed by MATCH_MP_TAC (REAL_ARITH `&0 <= a ==> abs(a) <= a`), sufficient16;
              end;
              &0 <= abs (x pow i) /\
              abs (x pow i) <= &1 /\
              &0 <= abs (inv (&(FACT i))) /\
              abs (inv (&(FACT i))) <= inv (&(FACT i)) [sufficient14] by REWRITE_TAC [REAL_ABS_POS], sufficient15;
              abs (x pow i) * abs (inv (&(FACT i))) <= &1 * inv (&(FACT i)) [sufficient13] by MATCH_MP_TAC REAL_LE_MUL2, sufficient14;
              abs (x pow i) * abs (inv (&(FACT i))) <= inv (&(FACT i)) [sufficient12] by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID], hyp, sufficient13;
            qed by REWRITE_TAC [REAL_ABS_MUL], sufficient12;
          end;
        qed by MATCH_MP_TAC REAL_LE_ADD2, sufficient11;
      end;
      inv (&(SUC i)) *
      ((abs x + inv (&2 pow n)) * k + abs (x pow i * inv (&(FACT i)))) <=
      inv (&(SUC i)) * (&2 * k + inv (&(FACT i))) [sufficient9] by MATCH_MP_TAC REAL_LE_LMUL, sufficient10;
      inv (&(SUC i)) * (abs x + inv (&2 pow n)) * k +
      inv (&(SUC i)) * abs (x pow i * inv (&(FACT i))) <=
      (inv (&(SUC i)) * &2) * k + inv (&(SUC i)) * inv (&(FACT i)) [sufficient8] by REWRITE_TAC [GSYM REAL_ADD_LDISTRIB; GSYM REAL_MUL_ASSOC], sufficient9;
      inv (&(SUC i)) * (abs x + inv (&2 pow n)) * k +
      inv (&(SUC i)) * abs (x pow i * inv (&(FACT i))) <=
      (&2 * inv (&(SUC i))) * k + inv (&(SUC i)) * inv (&(FACT i)) [sufficient7] by GEN_REWRITE_TAC ((o) ((o) RAND_CONV LAND_CONV) LAND_CONV) [REAL_MUL_SYM], hyp, sufficient8;
    qed by REWRITE_TAC [REAL_ADD_ASSOC; REAL_LE_RADD], sufficient7;
  end;
  abs (u - &2 pow n * inv (&(SUC i)) * x * x pow i * inv (&(FACT i))) <=
  inv (&(SUC i)) * (abs x + inv (&2 pow n)) * k +
  inv (&(SUC i)) * abs (x pow i * inv (&(FACT i))) +
  inv (&2)
  ==> abs
      (u - &2 pow n * (x * x pow i) * inv (&(SUC i)) * inv (&(FACT i))) <=
      (&2 * inv (&(SUC i))) * k +
      inv (&(SUC i)) * inv (&(FACT i)) +
      inv (&2) [sufficient5] by MATCH_MP_TAC
    (REAL_ARITH `(a = b) /\ c <= d ==> a <= c ==> b <= d`), sufficient6;
  abs
  (u - &2 pow n * (&1 * inv (&(SUC i))) * x * x pow i * inv (&(FACT i))) <=
  (&1 * inv (&(SUC i))) * (abs x + &1 * inv (&2 pow n)) * k +
  (&1 * inv (&(SUC i))) * abs (x pow i * inv (&(FACT i))) +
  &1 * inv (&2)
  ==> abs (u - &2 pow n * (x * x pow i) * inv (&(SUC i) * &(FACT i))) <=
      (&2 * inv (&(SUC i))) * k +
      &1 * inv (&(SUC i) * &(FACT i)) +
      &1 * inv (&2) [sufficient4] by REWRITE_TAC [REAL_MUL_LID; REAL_INV_MUL], sufficient5;
  abs (u - &2 pow n * &1 / &(SUC i) * x * x pow i / &(FACT i)) <=
  &1 / &(SUC i) * (abs x + &1 / &2 pow n) * k +
  &1 / &(SUC i) * abs (x pow i / &(FACT i)) +
  &1 / &2
  ==> abs (u - &2 pow n * x pow SUC i / &(FACT (SUC i))) <=
      &2 / &(SUC i) * k + &1 / &(FACT (SUC i)) + &1 / &2 [sufficient3] by REWRITE_TAC [FACT; real_div; GSYM REAL_OF_NUM_MUL; real_pow], sufficient4;
  (&0 < &(SUC i)
   ==> abs (u - &2 pow n * &1 / &(SUC i) * x * x pow i / &(FACT i)) <=
       &1 / &(SUC i) * (abs x + &1 / &2 pow n) * k +
       &1 / &(SUC i) * abs (x pow i / &(FACT i)) +
       &1 / &2)
  ==> abs (u - &2 pow n * x pow SUC i / &(FACT (SUC i))) <=
      &2 / &(SUC i) * k + &1 / &(FACT (SUC i)) + &1 / &2 [sufficient2] by REWRITE_TAC [REAL_OF_NUM_LT; LT_0], sufficient3;
  (&0 < &1 /\
   &0 < &(SUC i) /\
   abs (s - &2 pow n * x) <= &1 /\
   abs (t - &2 pow n * x pow i / &(FACT i)) <= k /\
   &2 * abs (u * &2 pow n * &(SUC i) - &1 * s * t) <= &2 pow n * &(SUC i)
   ==> abs (u - &2 pow n * &1 / &(SUC i) * x * x pow i / &(FACT i)) <=
       &1 / &(SUC i) * (abs x + &1 / &2 pow n) * k +
       &1 / &(SUC i) * &1 * abs (x pow i / &(FACT i)) +
       &1 / &2)
  ==> abs (u - &2 pow n * x pow SUC i / &(FACT (SUC i))) <=
      &2 / &(SUC i) * k + &1 / &(FACT (SUC i)) + &1 / &2 [sufficient] by ASM_REWRITE_TAC [REAL_LT_01; REAL_MUL_LID], hyp, sufficient2;
qed by MP_TAC
  (SPECL
     [`n:num`;
     `s:real`;
     `t:real`;
     `u:real`;
     `x:real`;
     `x pow i / &(FACT i)`;
     `&1`;
     `k:real`;
     `&1`;
     `&(SUC i)`] STEP_LEMMA2), hyp, sufficient;
|miz}));;

let STEP_SIN = Miz3_inline.prove
 (`abs(x) <= &1 /\
   abs(s - &2 pow n * --(x pow 2)) <= &1 /\
   abs(t - &2 pow n *
           x pow (2 * i + 1) / &(FACT (2 * i + 1)))
   <= &1 /\
   &2 * abs(u * &2 pow n * &(2 * i + 2) * &(2 * i + 3)
            - s * t)
   <= &2 pow n * &(2 * i + 2) * &(2 * i + 3)
   ==> abs(u - &2 pow n *
               --(x pow (2 * (SUC i) + 1)) /
               &(FACT (2 * (SUC i) + 1))) <= &1`,
  ("@binding:Library/calc_real.ml:690:4:STEP_SIN:0", {miz|parameter s t u x be real;
parameter n i be num;
abs x <= &1 /\
abs (s - &2 pow n * --(x pow 2)) <= &1 /\
abs (t - &2 pow n * x pow (2 * i + 1) / &(FACT (2 * i + 1))) <= &1 /\
&2 * abs (u * &2 pow n * &(2 * i + 2) * &(2 * i + 3) - s * t) <=
&2 pow n * &(2 * i + 2) * &(2 * i + 3)
==> abs
    (u -
     &2 pow n * --(x pow (2 * SUC i + 1)) / &(FACT (2 * SUC i + 1))) <=
    &1
proof
  assume abs x <= &1 /\
  abs (s - &2 pow n * --(x pow 2)) <= &1 /\
  abs (t - &2 pow n * x pow (2 * i + 1) / &(FACT (2 * i + 1))) <= &1 /\
  &2 * abs (u * &2 pow n * &(2 * i + 2) * &(2 * i + 3) - s * t) <=
  &2 pow n * &(2 * i + 2) * &(2 * i + 3) [hyp];
  &0 < &(2 * i + 2) * &(2 * i + 3) [first]
  proof
    &0 <
    &(SUC (SUC 0) * i + SUC (SUC 0)) *
    &(SUC (SUC 0) * i + SUC (SUC (SUC 0))) [sufficient3] by REWRITE_TAC [REAL_OF_NUM_MUL; REAL_OF_NUM_LT; ADD_CLAUSES; MULT_CLAUSES; LT_0];
  qed by REWRITE_TAC (map num_CONV [`3`; `2`; `1`]), sufficient3;
  abs
  (u -
   &2 pow n *
   &1 / (&(2 * i + 2) * &(2 * i + 3)) *
   --(x pow 2) *
   x pow (2 * i + 1) / &(FACT (2 * i + 1))) <=
  &1 / (&(2 * i + 2) * &(2 * i + 3)) *
  (abs (--(x pow 2)) + &1 / &2 pow n) *
  &1 +
  &1 / (&(2 * i + 2) * &(2 * i + 3)) *
  abs (x pow (2 * i + 1) / &(FACT (2 * i + 1))) +
  &1 / &2
  ==> abs
      (u -
       &2 pow n * --(x pow (2 * SUC i + 1)) / &(FACT (2 * SUC i + 1))) <=
      &1 [second]
  proof
    abs
    (u -
     &2 pow n *
     &1 / (&(2 * i + 2) * &(2 * i + 3)) *
     --(x pow 2) *
     x pow (2 * i + 1) / &(FACT (2 * i + 1))) =
    abs
    (u - &2 pow n * --(x pow (2 * SUC i + 1)) / &(FACT (2 * SUC i + 1))) /\
    &1 / (&(2 * i + 2) * &(2 * i + 3)) *
    (abs (--(x pow 2)) + &1 / &2 pow n) *
    &1 +
    &1 / (&(2 * i + 2) * &(2 * i + 3)) *
    abs (x pow (2 * i + 1) / &(FACT (2 * i + 1))) +
    &1 / &2 <=
    &1 [sufficient4]
    proof
      thus abs
      (u -
       &2 pow n *
       &1 / (&(2 * i + 2) * &(2 * i + 3)) *
       --(x pow 2) *
       x pow (2 * i + 1) / &(FACT (2 * i + 1))) =
      abs
      (u - &2 pow n * --(x pow (2 * SUC i + 1)) / &(FACT (2 * SUC i + 1)))
      proof
        2 * SUC i + 1 = SUC (SUC (2 * i + 1)) [first2]
        proof
          &(2 * SUC i + 1) = &(SUC (SUC (2 * i + 1))) [sufficient43] by (REWRITE_TAC [ADD1; GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD] THEN REAL_ARITH_TAC), hyp;
        qed by GEN_REWRITE_TAC I [GSYM REAL_OF_NUM_EQ], hyp, sufficient43;
        &1 / (&(2 * i + 2) * &(2 * i + 3)) *
        --(x pow 2) *
        x pow (2 * i + 1) / &(FACT (2 * i + 1)) =
        --(x pow SUC (SUC (2 * i + 1))) / &(FACT (SUC (SUC (2 * i + 1)))) [second2]
        proof
          (&1 * inv (&2 * &i + &2) * inv (&2 * &i + &3)) *
          --(x pow 2) *
          x pow (2 * i + 1) *
          inv (&(FACT (2 * i + 1))) =
          --(x * x * x pow (2 * i + 1)) *
          inv (&2 * &i + &3) *
          inv (&2 * &i + &2) *
          inv (&(FACT (2 * i + 1))) [sufficient47] by REWRITE_TAC [REAL_MUL_LID; REAL_MUL_RNEG; REAL_MUL_LNEG; REAL_POW_2; REAL_MUL_AC];
          &1 / (&(2 * i + 2) * &(2 * i + 3)) *
          --(x pow 2) *
          x pow (2 * i + 1) / &(FACT (2 * i + 1)) =
          --(x * x * x pow (2 * i + 1)) /
          &((2 * i + 3) * (2 * i + 2) * FACT (2 * i + 1)) [sufficient46] by REWRITE_TAC
            [real_div; REAL_INV_MUL; GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD], sufficient47;
          &1 / (&(2 * i + 2) * &(2 * i + 3)) *
          --(x pow 2) *
          x pow (2 * i + 1) / &(FACT (2 * i + 1)) =
          --(x * x * x pow (2 * i + 1)) /
          &((2 * i + 1 + 1 + 1) * (2 * i + 1 + 1) * FACT (2 * i + 1)) [sufficient45] by REWRITE_TAC [ARITH], sufficient46;
          &1 / (&(2 * i + 2) * &(2 * i + 3)) *
          --(x pow 2) *
          x pow (2 * i + 1) / &(FACT (2 * i + 1)) =
          --(x * x * x pow (2 * i + 1)) /
          &(SUC (SUC (2 * i + 1)) * SUC (2 * i + 1) * FACT (2 * i + 1)) [sufficient44] by REWRITE_TAC [ADD1; GSYM ADD_ASSOC], sufficient45;
        qed by REWRITE_TAC [real_pow; FACT], sufficient44;
        &1 / (&(2 * i + 2) * &(2 * i + 3)) *
        --(x pow 2) *
        x pow (2 * i + 1) / &(FACT (2 * i + 1)) =
        --(x pow (2 * SUC i + 1)) / &(FACT (2 * SUC i + 1)) [sufficient42] by SUBGOAL_THEN `2 * (SUC i) + 1 = SUC(SUC(2 * i + 1))` SUBST1_TAC, hyp, first2, second2;
        &2 pow n *
        &1 / (&(2 * i + 2) * &(2 * i + 3)) *
        --(x pow 2) *
        x pow (2 * i + 1) / &(FACT (2 * i + 1)) =
        &2 pow n * --(x pow (2 * SUC i + 1)) / &(FACT (2 * SUC i + 1)) [sufficient41] by AP_TERM_TAC, sufficient42;
        u -
        &2 pow n *
        &1 / (&(2 * i + 2) * &(2 * i + 3)) *
        --(x pow 2) *
        x pow (2 * i + 1) / &(FACT (2 * i + 1)) =
        u - &2 pow n * --(x pow (2 * SUC i + 1)) / &(FACT (2 * SUC i + 1)) [sufficient40] by AP_TERM_TAC, sufficient41;
      qed by AP_TERM_TAC, sufficient40;
      thus &1 / (&(2 * i + 2) * &(2 * i + 3)) *
      (abs (--(x pow 2)) + &1 / &2 pow n) *
      &1 +
      &1 / (&(2 * i + 2) * &(2 * i + 3)) *
      abs (x pow (2 * i + 1) / &(FACT (2 * i + 1))) +
      &1 / &2 <=
      &1
      proof
        &1 / (&(2 * i + 2) * &(2 * i + 3)) <= &1 / &6 [fact]
        proof
          2 <= 2 * i + 2 /\ 3 <= 2 * i + 3 [sufficient39] by (ONCE_REWRITE_TAC [ADD_SYM] THEN REWRITE_TAC [LE_ADD]), hyp;
          2 * 3 <= (2 * i + 2) * (2 * i + 3) [sufficient38] by MATCH_MP_TAC LE_MULT2, sufficient39;
          &2 * &3 <= &(2 * i + 2) * &(2 * i + 3) [sufficient37] by REWRITE_TAC [REAL_OF_NUM_MUL; REAL_OF_NUM_LE], sufficient38;
          &6 <= &(2 * i + 2) * &(2 * i + 3) [sufficient36] by REWRITE_TAC [REAL_ARITH `&6 = &2 * &3`], sufficient37;
          true /\ &6 <= &(2 * i + 2) * &(2 * i + 3) [sufficient35] by REWRITE_TAC [], sufficient36;
          &0 < &6 /\ &6 <= &(2 * i + 2) * &(2 * i + 3) [sufficient34] by CONV_TAC (LAND_CONV ((o) EQT_INTRO REAL_ARITH)), hyp, sufficient35;
          inv (&(2 * i + 2) * &(2 * i + 3)) <= inv (&6) [sufficient33] by MATCH_MP_TAC REAL_LE_INV2, sufficient34;
        qed by REWRITE_TAC [real_div; REAL_MUL_LID], sufficient33;
        &0 <= &1 / (&(2 * i + 2) * &(2 * i + 3)) [branch] by REWRITE_TAC [real_div; REAL_MUL_LID; REAL_LE_INV_EQ; REAL_OF_NUM_MUL; REAL_POS];
        &0 <=
        (abs (--(x pow 2)) + &1 / &2 pow n) * &1 +
        abs (x pow (2 * i + 1) / &(FACT (2 * i + 1))) [branch2]
        proof
          &0 < &2 pow n [sufficient16] by REWRITE_TAC [REAL_LT_POW2];
          &0 <= &2 pow n [sufficient15] by MATCH_MP_TAC REAL_LT_IMP_LE, sufficient16;
          &0 <= abs (--(x pow 2)) /\ &0 <= &1 / &2 pow n [sufficient14] by REWRITE_TAC [real_div; REAL_MUL_LID; REAL_LE_INV_EQ; REAL_ABS_POS], sufficient15;
          &0 <= abs (--(x pow 2)) + &1 / &2 pow n [sufficient13] by MATCH_MP_TAC REAL_LE_ADD, sufficient14;
          &0 <= (abs (--(x pow 2)) + &1 / &2 pow n) * &1 /\
          &0 <= abs (x pow (2 * i + 1) / &(FACT (2 * i + 1))) [sufficient12] by REWRITE_TAC [REAL_MUL_RID; REAL_ABS_POS], sufficient13;
        qed by MATCH_MP_TAC REAL_LE_ADD, sufficient12;
        (abs (--(x pow 2)) + &1 / &2 pow n) * &1 +
        abs (x pow (2 * i + 1) / &(FACT (2 * i + 1))) <=
        &2 + &1 [branch3]
        proof
          abs (--(x pow 2)) + &1 / &2 pow n <= &2 /\
          abs (x pow (2 * i + 1) / &(FACT (2 * i + 1))) <= &1 [sufficient18]
          proof
            thus abs (--(x pow 2)) + &1 / &2 pow n <= &2
            proof
              abs (--(x pow 2)) <= &1 /\ &1 / &2 pow n <= &1 [sufficient28]
              proof
                thus abs (--(x pow 2)) <= &1
                proof
                  &0 <= abs x /\ abs x <= &1 [sufficient32] by ASM_REWRITE_TAC [REAL_ABS_POS], hyp;
                  abs x pow 2 <= &1 [sufficient31] by MATCH_MP_TAC REAL_POW_1_LE, sufficient32;
                qed by REWRITE_TAC [REAL_ABS_NEG; REAL_ABS_POW], sufficient31;
                thus &1 / &2 pow n <= &1
                proof
                  &1 <= &2 pow n [sufficient30] by REWRITE_TAC [REAL_LE_POW2];
                  inv (&2 pow n) <= &1 [sufficient29] by MATCH_MP_TAC REAL_INV_LE_1, sufficient30;
                qed by REWRITE_TAC [real_div; REAL_MUL_LID], sufficient29;
              end;
              abs (--(x pow 2)) + &1 / &2 pow n <= &1 + &1 [sufficient27] by MATCH_MP_TAC REAL_LE_ADD2, sufficient28;
            qed by GEN_REWRITE_TAC RAND_CONV [REAL_ARITH `&2 = &1 + &1`], hyp, fact, sufficient27;
            thus abs (x pow (2 * i + 1) / &(FACT (2 * i + 1))) <= &1
            proof
              abs (x pow (2 * i + 1)) <= &1 /\ abs (inv (&(FACT (2 * i + 1)))) <= &1 [sufficient22]
              proof
                thus abs (x pow (2 * i + 1)) <= &1
                proof
                  &0 <= abs x /\ abs x <= &1 [sufficient26] by ASM_REWRITE_TAC [REAL_ABS_POS], hyp;
                  abs x pow (2 * i + 1) <= &1 [sufficient25] by MATCH_MP_TAC REAL_POW_1_LE, sufficient26;
                qed by REWRITE_TAC [REAL_ABS_POW], sufficient25;
                thus abs (inv (&(FACT (2 * i + 1)))) <= &1
                proof
                  &1 <= &(FACT (2 * i + 1)) [sufficient24] by REWRITE_TAC [REAL_OF_NUM_LE; FACT_LE];
                  inv (&(FACT (2 * i + 1))) <= &1 [sufficient23] by MATCH_MP_TAC REAL_INV_LE_1, sufficient24;
                qed by REWRITE_TAC [REAL_ABS_INV; REAL_ABS_NUM], sufficient23;
              end;
              &0 <= abs (x pow (2 * i + 1)) /\
              abs (x pow (2 * i + 1)) <= &1 /\
              &0 <= abs (inv (&(FACT (2 * i + 1)))) /\
              abs (inv (&(FACT (2 * i + 1)))) <= &1 [sufficient21] by REWRITE_TAC [REAL_ABS_POS], sufficient22;
              abs (x pow (2 * i + 1)) * abs (inv (&(FACT (2 * i + 1)))) <= &1 * &1 [sufficient20] by MATCH_MP_TAC REAL_LE_MUL2, sufficient21;
              abs (x pow (2 * i + 1)) * abs (inv (&(FACT (2 * i + 1)))) <= &1 [sufficient19] by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID], hyp, fact, sufficient20;
            qed by REWRITE_TAC [real_div; REAL_ABS_MUL], sufficient19;
          end;
          (abs (--(x pow 2)) + &1 / &2 pow n) +
          abs (x pow (2 * i + 1) / &(FACT (2 * i + 1))) <=
          &2 + &1 [sufficient17] by MATCH_MP_TAC REAL_LE_ADD2, sufficient18;
        qed by REWRITE_TAC [REAL_MUL_RID], sufficient17;
        &0 <= &1 / (&(2 * i + 2) * &(2 * i + 3)) /\
        &0 <=
        (abs (--(x pow 2)) + &1 / &2 pow n) * &1 +
        abs (x pow (2 * i + 1) / &(FACT (2 * i + 1))) /\
        (abs (--(x pow 2)) + &1 / &2 pow n) * &1 +
        abs (x pow (2 * i + 1) / &(FACT (2 * i + 1))) <=
        &2 + &1 [sufficient11] by REPEAT CONJ_TAC, hyp, fact, branch, branch2, branch3;
        &0 <= &1 / (&(2 * i + 2) * &(2 * i + 3)) /\
        &1 / (&(2 * i + 2) * &(2 * i + 3)) <= &1 / &6 /\
        &0 <=
        (abs (--(x pow 2)) + &1 / &2 pow n) * &1 +
        abs (x pow (2 * i + 1) / &(FACT (2 * i + 1))) /\
        (abs (--(x pow 2)) + &1 / &2 pow n) * &1 +
        abs (x pow (2 * i + 1) / &(FACT (2 * i + 1))) <=
        &2 + &1 [sufficient10] by ASM_REWRITE_TAC [], hyp, fact, sufficient11;
        &1 / (&(2 * i + 2) * &(2 * i + 3)) *
        ((abs (--(x pow 2)) + &1 / &2 pow n) * &1 +
         abs (x pow (2 * i + 1) / &(FACT (2 * i + 1)))) <=
        &1 / &6 * (&2 + &1) [sufficient9] by MATCH_MP_TAC REAL_LE_MUL2, sufficient10;
        &1 / (&(2 * i + 2) * &(2 * i + 3)) *
        (abs (--(x pow 2)) + &1 / &2 pow n) *
        &1 +
        &1 / (&(2 * i + 2) * &(2 * i + 3)) *
        abs (x pow (2 * i + 1) / &(FACT (2 * i + 1))) <=
        &1 / &6 * &2 + &1 / &6 * &1 [sufficient8] by REWRITE_TAC [GSYM REAL_ADD_LDISTRIB], sufficient9;
        &1 / (&(2 * i + 2) * &(2 * i + 3)) *
        (abs (--(x pow 2)) + &1 / &2 pow n) *
        &1 +
        &1 / (&(2 * i + 2) * &(2 * i + 3)) *
        abs (x pow (2 * i + 1) / &(FACT (2 * i + 1))) <=
        &1 / &6 * &2 + &1 / &6 [sufficient7] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM REAL_MUL_RID], hyp, fact, sufficient8;
        &1 / (&(2 * i + 2) * &(2 * i + 3)) *
        (abs (--(x pow 2)) + &1 / &2 pow n) *
        &1 +
        &1 / (&(2 * i + 2) * &(2 * i + 3)) *
        abs (x pow (2 * i + 1) / &(FACT (2 * i + 1))) <=
        &1 / &3 + &1 / &6 [sufficient6] by REWRITE_TAC [SYM (REAL_RAT_REDUCE_CONV `&1 / &6 * &2`)], sufficient7;
        &1 / (&(2 * i + 2) * &(2 * i + 3)) *
        (abs (--(x pow 2)) + &1 / &2 pow n) *
        &1 +
        &1 / (&(2 * i + 2) * &(2 * i + 3)) *
        abs (x pow (2 * i + 1) / &(FACT (2 * i + 1))) +
        &1 / &2 <=
        &1 / &3 + &1 / &6 + &1 / &2 [sufficient5] by REWRITE_TAC [REAL_ADD_ASSOC; REAL_LE_RADD], sufficient6;
      qed by GEN_REWRITE_TAC RAND_CONV
        [SYM (REAL_RAT_REDUCE_CONV `&1 / &3 + &1 / &6 + &1 / &2`)], hyp, sufficient5;
    end;
  qed by MATCH_MP_TAC
    (REAL_ARITH `(a = b) /\ c <= d ==> a <= c ==> b <= d`), sufficient4;
  (&0 < &(2 * i + 2) * &(2 * i + 3)
   ==> abs
       (u -
        &2 pow n *
        &1 / (&(2 * i + 2) * &(2 * i + 3)) *
        --(x pow 2) *
        x pow (2 * i + 1) / &(FACT (2 * i + 1))) <=
       &1 / (&(2 * i + 2) * &(2 * i + 3)) *
       (abs (--(x pow 2)) + &1 / &2 pow n) *
       &1 +
       &1 / (&(2 * i + 2) * &(2 * i + 3)) *
       abs (x pow (2 * i + 1) / &(FACT (2 * i + 1))) +
       &1 / &2)
  ==> abs
      (u -
       &2 pow n * --(x pow (2 * SUC i + 1)) / &(FACT (2 * SUC i + 1))) <=
      &1 [sufficient2] by W
    ((o)
       ((o) (C SUBGOAL_THEN (fun th -> REWRITE_TAC [th]))
          (funpow 2 ((o) fst dest_imp))) snd), hyp, first, second;
  (&0 < &1 /\
   &0 < &(2 * i + 2) * &(2 * i + 3) /\
   abs (s - &2 pow n * --(x pow 2)) <= &1 /\
   abs (t - &2 pow n * x pow (2 * i + 1) / &(FACT (2 * i + 1))) <= &1 /\
   &2 * abs (u * &2 pow n * &(2 * i + 2) * &(2 * i + 3) - &1 * s * t) <=
   &2 pow n * &(2 * i + 2) * &(2 * i + 3)
   ==> abs
       (u -
        &2 pow n *
        &1 / (&(2 * i + 2) * &(2 * i + 3)) *
        --(x pow 2) *
        x pow (2 * i + 1) / &(FACT (2 * i + 1))) <=
       &1 / (&(2 * i + 2) * &(2 * i + 3)) *
       (abs (--(x pow 2)) + &1 / &2 pow n) *
       &1 +
       &1 / (&(2 * i + 2) * &(2 * i + 3)) *
       &1 *
       abs (x pow (2 * i + 1) / &(FACT (2 * i + 1))) +
       &1 / &2)
  ==> abs
      (u -
       &2 pow n * --(x pow (2 * SUC i + 1)) / &(FACT (2 * SUC i + 1))) <=
      &1 [sufficient] by ASM_REWRITE_TAC [REAL_LT_01; REAL_MUL_LID], hyp, sufficient2;
qed by MP_TAC
  (SPECL
     [`n:num`;
     `s:real`;
     `t:real`;
     `u:real`;
     `--(x pow 2)`;
     `x pow (2 * i + 1) /
                 &(FACT(2 * i + 1))`;
     `&1`;
     `&1`;
     `&1`;
     `&(2 * i + 2) * &(2 * i + 3)`] STEP_LEMMA2), hyp, sufficient;
|miz}));;

let STEP_COS = Miz3_inline.prove
 (`abs(x) <= &1 /\
   abs(s - &2 pow n * --(x pow 2)) <= &1 /\
   abs(t - &2 pow n *
           x pow (2 * i) / &(FACT (2 * i)))
   <= k /\
   &2 * abs(u * &2 pow n * &(2 * i + 1) * &(2 * i + 2)
            - s * t)
   <= &2 pow n * &(2 * i + 1) * &(2 * i + 2)
   ==> abs(u - &2 pow n *
               --(x pow (2 * (SUC i))) /
               &(FACT (2 * (SUC i))))
       <= (&2 * inv(&(2 * i + 1) * &(2 * i + 2))) * k
          + inv(&(FACT(2 * i + 2))) + &1 / &2`,
  ("@binding:Library/calc_real.ml:772:4:STEP_COS:0", {miz|parameter s t u x k be real;
parameter n i be num;
abs x <= &1 /\
abs (s - &2 pow n * --(x pow 2)) <= &1 /\
abs (t - &2 pow n * x pow (2 * i) / &(FACT (2 * i))) <= k /\
&2 * abs (u * &2 pow n * &(2 * i + 1) * &(2 * i + 2) - s * t) <=
&2 pow n * &(2 * i + 1) * &(2 * i + 2)
==> abs (u - &2 pow n * --(x pow (2 * SUC i)) / &(FACT (2 * SUC i))) <=
    (&2 * inv (&(2 * i + 1) * &(2 * i + 2))) * k +
    inv (&(FACT (2 * i + 2))) +
    &1 / &2
proof
  assume abs x <= &1 /\
  abs (s - &2 pow n * --(x pow 2)) <= &1 /\
  abs (t - &2 pow n * x pow (2 * i) / &(FACT (2 * i))) <= k /\
  &2 * abs (u * &2 pow n * &(2 * i + 1) * &(2 * i + 2) - s * t) <=
  &2 pow n * &(2 * i + 1) * &(2 * i + 2) [hyp];
  &0 < &(2 * i + 1) * &(2 * i + 2) [first]
  proof
    &0 < &(SUC (SUC 0) * i + SUC 0) * &(SUC (SUC 0) * i + SUC (SUC 0)) [sufficient3] by REWRITE_TAC [REAL_OF_NUM_MUL; REAL_OF_NUM_LT; ADD_CLAUSES; MULT_CLAUSES; LT_0];
  qed by REWRITE_TAC (map num_CONV [`3`; `2`; `1`]), sufficient3;
  abs
  (u -
   &2 pow n *
   &1 / (&(2 * i + 1) * &(2 * i + 2)) *
   --(x pow 2) *
   x pow (2 * i) / &(FACT (2 * i))) <=
  &1 / (&(2 * i + 1) * &(2 * i + 2)) *
  (abs (--(x pow 2)) + &1 / &2 pow n) *
  k +
  &1 / (&(2 * i + 1) * &(2 * i + 2)) *
  abs (x pow (2 * i) / &(FACT (2 * i))) +
  &1 / &2
  ==> abs (u - &2 pow n * --(x pow (2 * SUC i)) / &(FACT (2 * SUC i))) <=
      (&2 * inv (&(2 * i + 1) * &(2 * i + 2))) * k +
      inv (&(FACT (2 * i + 2))) +
      &1 / &2 [second]
  proof
    abs
    (u -
     &2 pow n *
     &1 / (&(2 * i + 1) * &(2 * i + 2)) *
     --(x pow 2) *
     x pow (2 * i) / &(FACT (2 * i))) =
    abs (u - &2 pow n * --(x pow (2 * SUC i)) / &(FACT (2 * SUC i))) /\
    &1 / (&(2 * i + 1) * &(2 * i + 2)) *
    (abs (--(x pow 2)) + &1 / &2 pow n) *
    k +
    &1 / (&(2 * i + 1) * &(2 * i + 2)) *
    abs (x pow (2 * i) / &(FACT (2 * i))) +
    &1 / &2 <=
    (&2 * inv (&(2 * i + 1) * &(2 * i + 2))) * k +
    inv (&(FACT (2 * i + 2))) +
    &1 / &2 [sufficient4]
    proof
      thus abs
      (u -
       &2 pow n *
       &1 / (&(2 * i + 1) * &(2 * i + 2)) *
       --(x pow 2) *
       x pow (2 * i) / &(FACT (2 * i))) =
      abs (u - &2 pow n * --(x pow (2 * SUC i)) / &(FACT (2 * SUC i)))
      proof
        2 * SUC i = SUC (SUC (2 * i)) [first2]
        proof
          &(2 * SUC i) = &(SUC (SUC (2 * i))) [sufficient35] by (REWRITE_TAC [ADD1; GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD] THEN REAL_ARITH_TAC), hyp;
        qed by GEN_REWRITE_TAC I [GSYM REAL_OF_NUM_EQ], hyp, sufficient35;
        &1 / (&(2 * i + 1) * &(2 * i + 2)) *
        --(x pow 2) *
        x pow (2 * i) / &(FACT (2 * i)) =
        --(x pow SUC (SUC (2 * i))) / &(FACT (SUC (SUC (2 * i)))) [second2]
        proof
          (&1 * inv (&2 * &i + &1) * inv (&2 * &i + &2)) *
          --(x pow 2) *
          x pow (2 * i) *
          inv (&(FACT (2 * i))) =
          --(x * x * x pow (2 * i)) *
          inv (&2 * &i + &2) *
          inv (&2 * &i + &1) *
          inv (&(FACT (2 * i))) [sufficient39] by REWRITE_TAC [REAL_MUL_LID; REAL_MUL_RNEG; REAL_MUL_LNEG; REAL_POW_2; REAL_MUL_AC];
          &1 / (&(2 * i + 1) * &(2 * i + 2)) *
          --(x pow 2) *
          x pow (2 * i) / &(FACT (2 * i)) =
          --(x * x * x pow (2 * i)) / &((2 * i + 2) * (2 * i + 1) * FACT (2 * i)) [sufficient38] by REWRITE_TAC
            [real_div; REAL_INV_MUL; GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD], sufficient39;
          &1 / (&(2 * i + 1) * &(2 * i + 2)) *
          --(x pow 2) *
          x pow (2 * i) / &(FACT (2 * i)) =
          --(x * x * x pow (2 * i)) /
          &((2 * i + 1 + 1) * (2 * i + 1) * FACT (2 * i)) [sufficient37] by REWRITE_TAC [ARITH], sufficient38;
          &1 / (&(2 * i + 1) * &(2 * i + 2)) *
          --(x pow 2) *
          x pow (2 * i) / &(FACT (2 * i)) =
          --(x * x * x pow (2 * i)) /
          &(SUC (SUC (2 * i)) * SUC (2 * i) * FACT (2 * i)) [sufficient36] by REWRITE_TAC [ADD1; GSYM ADD_ASSOC], sufficient37;
        qed by REWRITE_TAC [real_pow; FACT], sufficient36;
        &1 / (&(2 * i + 1) * &(2 * i + 2)) *
        --(x pow 2) *
        x pow (2 * i) / &(FACT (2 * i)) =
        --(x pow (2 * SUC i)) / &(FACT (2 * SUC i)) [sufficient34] by SUBGOAL_THEN `2 * (SUC i) = SUC(SUC(2 * i))` SUBST1_TAC, hyp, first2, second2;
        &2 pow n *
        &1 / (&(2 * i + 1) * &(2 * i + 2)) *
        --(x pow 2) *
        x pow (2 * i) / &(FACT (2 * i)) =
        &2 pow n * --(x pow (2 * SUC i)) / &(FACT (2 * SUC i)) [sufficient33] by AP_TERM_TAC, sufficient34;
        u -
        &2 pow n *
        &1 / (&(2 * i + 1) * &(2 * i + 2)) *
        --(x pow 2) *
        x pow (2 * i) / &(FACT (2 * i)) =
        u - &2 pow n * --(x pow (2 * SUC i)) / &(FACT (2 * SUC i)) [sufficient32] by AP_TERM_TAC, sufficient33;
      qed by AP_TERM_TAC, sufficient32;
      thus &1 / (&(2 * i + 1) * &(2 * i + 2)) *
      (abs (--(x pow 2)) + &1 / &2 pow n) *
      k +
      &1 / (&(2 * i + 1) * &(2 * i + 2)) *
      abs (x pow (2 * i) / &(FACT (2 * i))) +
      &1 / &2 <=
      (&2 * inv (&(2 * i + 1) * &(2 * i + 2))) * k +
      inv (&(FACT (2 * i + 2))) +
      &1 / &2
      proof
        &1 / (&(2 * i + 1) * &(2 * i + 2)) *
        (abs (--(x pow 2)) + &1 / &2 pow n) *
        k <=
        (&2 * inv (&(2 * i + 1) * &(2 * i + 2))) * k /\
        &1 / (&(2 * i + 1) * &(2 * i + 2)) *
        abs (x pow (2 * i) / &(FACT (2 * i))) <=
        inv (&(FACT (2 * i + 2))) [sufficient6]
        proof
          thus &1 / (&(2 * i + 1) * &(2 * i + 2)) *
          (abs (--(x pow 2)) + &1 / &2 pow n) *
          k <=
          (&2 * inv (&(2 * i + 1) * &(2 * i + 2))) * k
          proof
            &1 / (&(2 * i + 1) * &(2 * i + 2)) *
            (abs (--(x pow 2)) + &1 / &2 pow n) <=
            &2 * inv (&(2 * i + 1) * &(2 * i + 2)) /\
            &0 <= k [sufficient21]
            proof
              thus &1 / (&(2 * i + 1) * &(2 * i + 2)) *
              (abs (--(x pow 2)) + &1 / &2 pow n) <=
              &2 * inv (&(2 * i + 1) * &(2 * i + 2))
              proof
                &0 <= inv (&(2 * i + 1) * &(2 * i + 2)) /\
                abs (--(x pow 2)) + inv (&2 pow n) <= &2 [sufficient25]
                proof
                  thus &0 <= inv (&(2 * i + 1) * &(2 * i + 2))
                  proof
                    &0 <= &(2 * i + 1) * &(2 * i + 2) [sufficient31] by REWRITE_TAC [REAL_OF_NUM_MUL; REAL_POS];
                  qed by MATCH_MP_TAC REAL_LE_INV, sufficient31;
                  thus abs (--(x pow 2)) + inv (&2 pow n) <= &2
                  proof
                    abs (--(x pow 2)) <= &1 /\ inv (&2 pow n) <= &1 [sufficient27]
                    proof
                      thus abs (--(x pow 2)) <= &1
                      proof
                        &0 <= abs x /\ abs x <= &1 [sufficient30] by ASM_REWRITE_TAC [REAL_ABS_POS], hyp;
                        abs x pow 2 <= &1 [sufficient29] by MATCH_MP_TAC REAL_POW_1_LE, sufficient30;
                      qed by REWRITE_TAC [REAL_ABS_NEG; REAL_ABS_POW], sufficient29;
                      thus inv (&2 pow n) <= &1
                      proof
                        &1 <= &2 pow n [sufficient28] by REWRITE_TAC [REAL_LE_POW2];
                      qed by MATCH_MP_TAC REAL_INV_LE_1, sufficient28;
                    end;
                    abs (--(x pow 2)) + inv (&2 pow n) <= &1 + &1 [sufficient26] by MATCH_MP_TAC REAL_LE_ADD2, sufficient27;
                  qed by GEN_REWRITE_TAC RAND_CONV [REAL_ARITH `&2 = &1 + &1`], hyp, sufficient26;
                end;
                inv (&(2 * i + 1) * &(2 * i + 2)) *
                (abs (--(x pow 2)) + inv (&2 pow n)) <=
                inv (&(2 * i + 1) * &(2 * i + 2)) * &2 [sufficient24] by MATCH_MP_TAC REAL_LE_LMUL, sufficient25;
                inv (&(2 * i + 1) * &(2 * i + 2)) *
                (abs (--(x pow 2)) + inv (&2 pow n)) <=
                &2 * inv (&(2 * i + 1) * &(2 * i + 2)) [sufficient23] by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_SYM], hyp, sufficient24;
              qed by REWRITE_TAC [real_div; REAL_MUL_LID], sufficient23;
              thus &0 <= k
              proof
                exists y. &0 <= y /\ y <= k [sufficient22]
                proof
                  take abs (t - &2 pow n * x pow (2 * i) / &(FACT (2 * i)));
                qed by ASM_REWRITE_TAC [REAL_ABS_POS], hyp;
              qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient22;
            end;
            (&1 / (&(2 * i + 1) * &(2 * i + 2)) *
             (abs (--(x pow 2)) + &1 / &2 pow n)) *
            k <=
            (&2 * inv (&(2 * i + 1) * &(2 * i + 2))) * k [sufficient20] by MATCH_MP_TAC REAL_LE_RMUL, sufficient21;
          qed by REWRITE_TAC [REAL_MUL_ASSOC], sufficient20;
          thus &1 / (&(2 * i + 1) * &(2 * i + 2)) *
          abs (x pow (2 * i) / &(FACT (2 * i))) <=
          inv (&(FACT (2 * i + 2)))
          proof
            &0 <=
            abs (inv (&(FACT (2 * i)))) * inv (&(2 * i + 1)) * inv (&(2 * i + 2)) [branch]
            proof
              &0 <= abs (inv (&(FACT (2 * i)))) [branch2] by REWRITE_TAC [REAL_POS; REAL_ABS_POS; REAL_LE_INV_EQ];
              &0 <= inv (&(2 * i + 1)) [branch3] by REWRITE_TAC [REAL_POS; REAL_ABS_POS; REAL_LE_INV_EQ];
              &0 <= inv (&(2 * i + 2)) [branch4] by REWRITE_TAC [REAL_POS; REAL_ABS_POS; REAL_LE_INV_EQ];
            qed by REPEAT (then_ (MATCH_MP_TAC REAL_LE_MUL) CONJ_TAC), hyp, branch2, branch3, branch4;
            abs (inv (&(FACT (2 * i)))) * inv (&(2 * i + 1)) * inv (&(2 * i + 2)) <=
            inv (&(FACT (2 * i + 2))) [branch5]
            proof
              &(FACT (2 * i)) * &(SUC (2 * i)) * &(SUC (SUC (2 * i))) =
              &(FACT (SUC (SUC (2 * i)))) [sufficient17] by REWRITE_TAC [FACT; REAL_OF_NUM_MUL; MULT_AC];
              &(FACT (SUC (SUC 0) * i)) *
              &(SUC (SUC (SUC 0) * i)) *
              &(SUC (SUC (SUC (SUC 0) * i))) =
              &(FACT (SUC (SUC (SUC (SUC 0) * i)))) [sufficient16] by REWRITE_TAC
                [SYM (num_CONV `2`); SYM (num_CONV `1`)], sufficient17;
              &(FACT (2 * i)) * &(2 * i + 1) * &(2 * i + 2) = &(FACT (2 * i + 2)) [sufficient15] by REWRITE_TAC
                [num_CONV `2`; num_CONV `1`; ADD_CLAUSES], sufficient16;
              inv (&(FACT (2 * i)) * &(2 * i + 1) * &(2 * i + 2)) =
              inv (&(FACT (2 * i + 2))) [sufficient14] by AP_TERM_TAC, sufficient15;
              inv (&(FACT (2 * i)) * &(2 * i + 1) * &(2 * i + 2)) <=
              inv (&(FACT (2 * i + 2))) [sufficient13] by MATCH_MP_TAC REAL_EQ_IMP_LE, sufficient14;
              inv (abs (&(FACT (2 * i)))) * inv (&(2 * i + 1)) * inv (&(2 * i + 2)) <=
              inv (&(FACT (2 * i + 2))) [sufficient12] by REWRITE_TAC [GSYM REAL_INV_MUL; REAL_ABS_NUM], sufficient13;
            qed by REWRITE_TAC [REAL_ABS_INV], sufficient12;
            abs (x pow (2 * i)) <= &1 [branch6]
            proof
              &0 <= abs x /\ abs x <= &1 [sufficient19] by ASM_REWRITE_TAC [REAL_ABS_POS], hyp;
              abs x pow (2 * i) <= &1 [sufficient18] by MATCH_MP_TAC REAL_POW_1_LE, sufficient19;
            qed by REWRITE_TAC [REAL_ABS_POW], sufficient18;
            &0 <=
            abs (inv (&(FACT (2 * i)))) * inv (&(2 * i + 1)) * inv (&(2 * i + 2)) /\
            abs (inv (&(FACT (2 * i)))) * inv (&(2 * i + 1)) * inv (&(2 * i + 2)) <=
            inv (&(FACT (2 * i + 2))) /\
            abs (x pow (2 * i)) <= &1 [sufficient11] by REPEAT CONJ_TAC, hyp, branch, branch5, branch6;
            &0 <=
            abs (inv (&(FACT (2 * i)))) * inv (&(2 * i + 1)) * inv (&(2 * i + 2)) /\
            abs (inv (&(FACT (2 * i)))) * inv (&(2 * i + 1)) * inv (&(2 * i + 2)) <=
            inv (&(FACT (2 * i + 2))) /\
            &0 <= abs (x pow (2 * i)) /\
            abs (x pow (2 * i)) <= &1 [sufficient10] by REWRITE_TAC [REAL_ABS_POS], sufficient11;
            (abs (inv (&(FACT (2 * i)))) * inv (&(2 * i + 1)) * inv (&(2 * i + 2))) *
            abs (x pow (2 * i)) <=
            inv (&(FACT (2 * i + 2))) * &1 [sufficient9] by MATCH_MP_TAC REAL_LE_MUL2, sufficient10;
            (inv (&(2 * i + 1)) * inv (&(2 * i + 2))) *
            abs (x pow (2 * i)) *
            abs (inv (&(FACT (2 * i)))) <=
            inv (&(FACT (2 * i + 2))) * &1 [sufficient8] by ONCE_REWRITE_TAC
              [AC REAL_MUL_AC `(a * b) * c * d = (d * a * b) * c`], sufficient9;
            (inv (&(2 * i + 1)) * inv (&(2 * i + 2))) *
            abs (x pow (2 * i)) *
            abs (inv (&(FACT (2 * i)))) <=
            inv (&(FACT (2 * i + 2))) [sufficient7] by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID], hyp, sufficient8;
          qed by REWRITE_TAC [real_div; REAL_MUL_LID; REAL_INV_MUL; REAL_ABS_MUL], sufficient7;
        end;
        &1 / (&(2 * i + 1) * &(2 * i + 2)) *
        (abs (--(x pow 2)) + &1 / &2 pow n) *
        k +
        &1 / (&(2 * i + 1) * &(2 * i + 2)) *
        abs (x pow (2 * i) / &(FACT (2 * i))) <=
        (&2 * inv (&(2 * i + 1) * &(2 * i + 2))) * k +
        inv (&(FACT (2 * i + 2))) [sufficient5] by MATCH_MP_TAC REAL_LE_ADD2, sufficient6;
      qed by REWRITE_TAC [REAL_ADD_ASSOC; REAL_LE_RADD], sufficient5;
    end;
  qed by MATCH_MP_TAC
    (REAL_ARITH `(a = b) /\ c <= d ==> a <= c ==> b <= d`), sufficient4;
  (&0 < &(2 * i + 1) * &(2 * i + 2)
   ==> abs
       (u -
        &2 pow n *
        &1 / (&(2 * i + 1) * &(2 * i + 2)) *
        --(x pow 2) *
        x pow (2 * i) / &(FACT (2 * i))) <=
       &1 / (&(2 * i + 1) * &(2 * i + 2)) *
       (abs (--(x pow 2)) + &1 / &2 pow n) *
       k +
       &1 / (&(2 * i + 1) * &(2 * i + 2)) *
       abs (x pow (2 * i) / &(FACT (2 * i))) +
       &1 / &2)
  ==> abs (u - &2 pow n * --(x pow (2 * SUC i)) / &(FACT (2 * SUC i))) <=
      (&2 * inv (&(2 * i + 1) * &(2 * i + 2))) * k +
      inv (&(FACT (2 * i + 2))) +
      &1 / &2 [sufficient2] by W
    ((o)
       ((o) (C SUBGOAL_THEN (fun th -> REWRITE_TAC [th]))
          (funpow 2 ((o) fst dest_imp))) snd), hyp, first, second;
  (&0 < &1 /\
   &0 < &(2 * i + 1) * &(2 * i + 2) /\
   abs (s - &2 pow n * --(x pow 2)) <= &1 /\
   abs (t - &2 pow n * x pow (2 * i) / &(FACT (2 * i))) <= k /\
   &2 * abs (u * &2 pow n * &(2 * i + 1) * &(2 * i + 2) - &1 * s * t) <=
   &2 pow n * &(2 * i + 1) * &(2 * i + 2)
   ==> abs
       (u -
        &2 pow n *
        &1 / (&(2 * i + 1) * &(2 * i + 2)) *
        --(x pow 2) *
        x pow (2 * i) / &(FACT (2 * i))) <=
       &1 / (&(2 * i + 1) * &(2 * i + 2)) *
       (abs (--(x pow 2)) + &1 / &2 pow n) *
       k +
       &1 / (&(2 * i + 1) * &(2 * i + 2)) *
       &1 *
       abs (x pow (2 * i) / &(FACT (2 * i))) +
       &1 / &2)
  ==> abs (u - &2 pow n * --(x pow (2 * SUC i)) / &(FACT (2 * SUC i))) <=
      (&2 * inv (&(2 * i + 1) * &(2 * i + 2))) * k +
      inv (&(FACT (2 * i + 2))) +
      &1 / &2 [sufficient] by ASM_REWRITE_TAC [REAL_LT_01; REAL_MUL_LID], hyp, sufficient2;
qed by MP_TAC
  (SPECL
     [`n:num`;
     `s:real`;
     `t:real`;
     `u:real`;
     `--(x pow 2)`;
     `x pow (2 * i) /
                 &(FACT(2 * i))`;
     `&1`;
     `k:real`;
     `&1`;
     `&(2 * i + 1) * &(2 * i + 2)`] STEP_LEMMA2), hyp, sufficient;
|miz}));;

let STEP_LN = Miz3_inline.prove
 (`2 <= n /\
   abs(x) <= &1 / &2 /\
   abs(s - &2 pow n * --x) <= &1 /\
   abs(t - &2 pow n * -- ((--x) pow (SUC i) / &(SUC i))) <= &3 /\
   &2 * abs(u * &2 pow n * &(SUC(SUC i)) - &(SUC i) * s * t)
   <= &2 pow n * &(SUC(SUC i))
   ==> abs(u - &2 pow n * -- ((--x) pow (SUC(SUC i)) / &(SUC(SUC i)))) <= &3`,
  ("@binding:Library/calc_real.ml:851:4:STEP_LN:0", {miz|parameter s t u x be real;
parameter n i be num;
2 <= n /\
abs x <= &1 / &2 /\
abs (s - &2 pow n * --x) <= &1 /\
abs (t - &2 pow n * --(--x pow SUC i / &(SUC i))) <= &3 /\
&2 * abs (u * &2 pow n * &(SUC (SUC i)) - &(SUC i) * s * t) <=
&2 pow n * &(SUC (SUC i))
==> abs (u - &2 pow n * --(--x pow SUC (SUC i) / &(SUC (SUC i)))) <= &3
proof
  assume 2 <= n /\
  abs x <= &1 / &2 /\
  abs (s - &2 pow n * --x) <= &1 /\
  abs (t - &2 pow n * --(--x pow SUC i / &(SUC i))) <= &3 /\
  &2 * abs (u * &2 pow n * &(SUC (SUC i)) - &(SUC i) * s * t) <=
  &2 pow n * &(SUC (SUC i)) [hyp];
  abs
  (u -
   &2 pow n *
   &(SUC i) / &(SUC (SUC i)) *
   --x *
   --(--x pow SUC i / &(SUC i))) =
  abs (u - &2 pow n * --(--x pow SUC (SUC i) / &(SUC (SUC i)))) /\
  &(SUC i) / &(SUC (SUC i)) * (abs (--x) + &1 / &2 pow n) * &3 +
  &(SUC i) / &(SUC (SUC i)) * abs (--(--x pow SUC i / &(SUC i))) +
  &1 / &2 <=
  &3 [sufficient4]
  proof
    thus abs
    (u -
     &2 pow n *
     &(SUC i) / &(SUC (SUC i)) *
     --x *
     --(--x pow SUC i / &(SUC i))) =
    abs (u - &2 pow n * --(--x pow SUC (SUC i) / &(SUC (SUC i))))
    proof
      inv (&(SUC i)) * &(SUC i) = &1 [fact2]
      proof
        ~(&(SUC i) = &0) [sufficient70] by REWRITE_TAC [REAL_OF_NUM_EQ; NOT_SUC];
      qed by MATCH_MP_TAC REAL_MUL_LINV, sufficient70;
      inv (&(SUC i)) *
      (((&(SUC i) * inv (&(SUC (SUC i)))) * x) * x) *
      --x pow i =
      ((x * x) * --x pow i) * inv (&(SUC (SUC i))) [sufficient69] by (ASM_REWRITE_TAC [REAL_MUL_ASSOC; REAL_MUL_LID] THEN REWRITE_TAC [REAL_MUL_AC]), hyp, fact2;
      ((((&(SUC i) * inv (&(SUC (SUC i)))) * x) * x) * --x pow i) *
      inv (&(SUC i)) =
      ((x * x) * --x pow i) * inv (&(SUC (SUC i))) [sufficient68] by GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM], hyp, sufficient69;
      (&(SUC i) * inv (&(SUC (SUC i)))) *
      x *
      (x * --x pow i) *
      inv (&(SUC i)) =
      (x * x * --x pow i) * inv (&(SUC (SUC i))) [sufficient67] by REWRITE_TAC [REAL_MUL_ASSOC], sufficient68;
      --((&(SUC i) * inv (&(SUC (SUC i)))) *
         x *
         (x * --x pow i) *
         inv (&(SUC i))) =
      --((x * x * --x pow i) * inv (&(SUC (SUC i)))) [sufficient66] by AP_TERM_TAC, sufficient67;
      (&(SUC i) * inv (&(SUC (SUC i)))) *
      --x *
      --((--x * --x pow i) * inv (&(SUC i))) =
      --((--x * --x * --x pow i) * inv (&(SUC (SUC i)))) [sufficient65] by REWRITE_TAC [REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG], sufficient66;
      &(SUC i) / &(SUC (SUC i)) * --x * --(--x pow SUC i / &(SUC i)) =
      --(--x pow SUC (SUC i) / &(SUC (SUC i))) [sufficient64] by REWRITE_TAC [real_pow; real_div; REAL_INV_MUL], sufficient65;
      &2 pow n *
      &(SUC i) / &(SUC (SUC i)) *
      --x *
      --(--x pow SUC i / &(SUC i)) =
      &2 pow n * --(--x pow SUC (SUC i) / &(SUC (SUC i))) [sufficient63] by AP_TERM_TAC, sufficient64;
      u -
      &2 pow n *
      &(SUC i) / &(SUC (SUC i)) *
      --x *
      --(--x pow SUC i / &(SUC i)) =
      u - &2 pow n * --(--x pow SUC (SUC i) / &(SUC (SUC i))) [sufficient62] by AP_TERM_TAC, sufficient63;
    qed by AP_TERM_TAC, sufficient62;
    thus &(SUC i) / &(SUC (SUC i)) * (abs (--x) + &1 / &2 pow n) * &3 +
    &(SUC i) / &(SUC (SUC i)) * abs (--(--x pow SUC i / &(SUC i))) +
    &1 / &2 <=
    &3
    proof
      &(SUC i) / &(SUC (SUC i)) * (abs (--x) + &1 / &2 pow n) * &3 <=
      (&1 / &2 + &1 / &4) * &3 /\
      &(SUC i) / &(SUC (SUC i)) * abs (--(--x pow SUC i / &(SUC i))) <=
      &1 / &4 [sufficient7]
      proof
        thus &(SUC i) / &(SUC (SUC i)) * (abs (--x) + &1 / &2 pow n) * &3 <=
        (&1 / &2 + &1 / &4) * &3
        proof
          &0 <= &(SUC i) / &(SUC (SUC i)) [branch4]
          proof
            exists z. &0 < z /\ &0 * z <= &(SUC i) / &(SUC (SUC i)) * z [sufficient35]
            proof
              take &(SUC (SUC i));
              ~(&(SUC (SUC i)) = &0) [sufficient41] by REWRITE_TAC [REAL_OF_NUM_EQ; NOT_SUC];
              inv (&(SUC (SUC i))) * &(SUC (SUC i)) = &1 [sufficient40] by MATCH_MP_TAC REAL_MUL_LINV, sufficient41;
              &0 <= inv (&(SUC (SUC i))) * &(SUC (SUC i)) [sufficient39] by MATCH_MP_TAC (REAL_ARITH `(x = &1) ==> &0 <= x`), sufficient40;
              &0 <= &(SUC i) /\ &0 <= inv (&(SUC (SUC i))) * &(SUC (SUC i)) [sufficient38] by REWRITE_TAC [REAL_POS], sufficient39;
              &0 <= &(SUC i) * inv (&(SUC (SUC i))) * &(SUC (SUC i)) [sufficient37] by MATCH_MP_TAC REAL_LE_MUL, sufficient38;
              &0 <= &(SUC i) / &(SUC (SUC i)) * &(SUC (SUC i)) [sufficient36] by REWRITE_TAC [real_div; GSYM REAL_MUL_ASSOC], sufficient37;
            qed by REWRITE_TAC [REAL_MUL_LZERO; REAL_OF_NUM_LT; LT_0], sufficient36;
          qed by MATCH_MP_TAC REAL_LE_RCANCEL_IMP, sufficient35;
          &(SUC i) / &(SUC (SUC i)) <= &1 [branch5]
          proof
            exists z. &0 < z /\ &(SUC i) / &(SUC (SUC i)) * z <= &1 * z [sufficient42]
            proof
              take &(SUC (SUC i));
              ~(&(SUC (SUC i)) = &0) [sufficient50] by REWRITE_TAC [REAL_OF_NUM_EQ; NOT_SUC];
              inv (&(SUC (SUC i))) * &(SUC (SUC i)) = &1 [sufficient49] by MATCH_MP_TAC REAL_MUL_LINV, sufficient50;
              &0 <= inv (&(SUC (SUC i))) * &(SUC (SUC i)) /\
              inv (&(SUC (SUC i))) * &(SUC (SUC i)) <= &1 [sufficient48] by MATCH_MP_TAC (REAL_ARITH `(x = &1) ==> &0 <= x /\ x <= &1`), sufficient49;
              &(SUC i) <= &(SUC (SUC i)) /\
              &0 <= inv (&(SUC (SUC i))) * &(SUC (SUC i)) /\
              inv (&(SUC (SUC i))) * &(SUC (SUC i)) <= &1 [sufficient47] by REWRITE_TAC [REAL_OF_NUM_LE; LE], sufficient48;
              &0 <= &(SUC i) /\
              &(SUC i) <= &(SUC (SUC i)) /\
              &0 <= inv (&(SUC (SUC i))) * &(SUC (SUC i)) /\
              inv (&(SUC (SUC i))) * &(SUC (SUC i)) <= &1 [sufficient46] by REWRITE_TAC [REAL_POS], sufficient47;
              &(SUC i) * inv (&(SUC (SUC i))) * &(SUC (SUC i)) <= &(SUC (SUC i)) * &1 [sufficient45] by MATCH_MP_TAC REAL_LE_MUL2, sufficient46;
              &(SUC i) * inv (&(SUC (SUC i))) * &(SUC (SUC i)) <= &(SUC (SUC i)) [sufficient44] by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID], hyp, sufficient45;
              &(SUC i) / &(SUC (SUC i)) * &(SUC (SUC i)) <= &1 * &(SUC (SUC i)) [sufficient43] by REWRITE_TAC [real_div; REAL_MUL_LID; GSYM REAL_MUL_ASSOC], sufficient44;
            qed by REWRITE_TAC [REAL_OF_NUM_LT; LT_0], sufficient43;
          qed by MATCH_MP_TAC REAL_LE_RCANCEL_IMP, sufficient42;
          &0 <= abs (--x) + &1 / &2 pow n [branch6]
          proof
            &0 < &2 pow n [sufficient54] by REWRITE_TAC [REAL_LT_POW2];
            &0 <= &2 pow n [sufficient53] by MATCH_MP_TAC REAL_LT_IMP_LE, sufficient54;
            &0 <= &1 / &2 pow n [sufficient52] by REWRITE_TAC [real_div; REAL_MUL_LID; REAL_LE_INV_EQ], sufficient53;
            &0 <= abs (--x) /\ &0 <= &1 / &2 pow n [sufficient51] by REWRITE_TAC [REAL_ABS_POS], sufficient52;
          qed by MATCH_MP_TAC REAL_LE_ADD, sufficient51;
          abs (--x) + &1 / &2 pow n <= &1 / &2 + &1 / &4 [branch7]
          proof
            &2 pow 2 <= &2 pow n [sufficient61] by MATCH_MP_TAC REAL_MONO_POW2, hyp;
            &4 <= &2 pow n [sufficient60] by SUBST1_TAC (SYM (REAL_INT_REDUCE_CONV `&2 pow 2`)), hyp, sufficient61;
            true /\ &4 <= &2 pow n [sufficient59] by REWRITE_TAC [], sufficient60;
            &0 < &4 /\ &4 <= &2 pow n [sufficient58] by CONV_TAC (LAND_CONV ((o) EQT_INTRO REAL_ARITH)), hyp, sufficient59;
            inv (&2 pow n) <= inv (&4) [sufficient57] by MATCH_MP_TAC REAL_LE_INV2, sufficient58;
            &1 / &2 pow n <= &1 / &4 [sufficient56] by REWRITE_TAC [real_div; REAL_MUL_LID], sufficient57;
            abs (--x) <= &1 / &2 /\ &1 / &2 pow n <= &1 / &4 [sufficient55] by ASM_REWRITE_TAC [REAL_ABS_NEG], hyp, sufficient56;
          qed by MATCH_MP_TAC REAL_LE_ADD2, sufficient55;
          &0 <= &(SUC i) / &(SUC (SUC i)) /\
          &(SUC i) / &(SUC (SUC i)) <= &1 /\
          &0 <= abs (--x) + &1 / &2 pow n /\
          abs (--x) + &1 / &2 pow n <= &1 / &2 + &1 / &4 [sufficient34] by REPEAT CONJ_TAC, hyp, branch4, branch5, branch6, branch7;
          &(SUC i) / &(SUC (SUC i)) * (abs (--x) + &1 / &2 pow n) <=
          &1 * (&1 / &2 + &1 / &4) [sufficient33] by MATCH_MP_TAC REAL_LE_MUL2, sufficient34;
          &(SUC i) / &(SUC (SUC i)) * (abs (--x) + &1 / &2 pow n) <=
          &1 / &2 + &1 / &4 [sufficient32] by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID], hyp, sufficient33;
          &(SUC i) / &(SUC (SUC i)) * (abs (--x) + &1 / &2 pow n) <=
          &1 / &2 + &1 / &4 /\
          true [sufficient31] by REWRITE_TAC [], sufficient32;
          &(SUC i) / &(SUC (SUC i)) * (abs (--x) + &1 / &2 pow n) <=
          &1 / &2 + &1 / &4 /\
          &0 <= &3 [sufficient30] by CONV_TAC (RAND_CONV ((o) EQT_INTRO REAL_ARITH)), hyp, sufficient31;
          (&(SUC i) / &(SUC (SUC i)) * (abs (--x) + &1 / &2 pow n)) * &3 <=
          (&1 / &2 + &1 / &4) * &3 [sufficient29] by MATCH_MP_TAC REAL_LE_RMUL, sufficient30;
        qed by REWRITE_TAC [REAL_MUL_ASSOC], sufficient29;
        thus &(SUC i) / &(SUC (SUC i)) * abs (--(--x pow SUC i / &(SUC i))) <=
        &1 / &4
        proof
          inv (&(SUC i)) * &(SUC i) = &1 [fact]
          proof
            ~(&(SUC i) = &0) [sufficient28] by REWRITE_TAC [REAL_OF_NUM_EQ; NOT_SUC];
          qed by MATCH_MP_TAC REAL_MUL_LINV, sufficient28;
          inv (&(SUC (SUC i))) <= inv (&2) /\ abs (x pow SUC i) <= inv (&2) [sufficient17]
          proof
            thus inv (&(SUC (SUC i))) <= inv (&2)
            proof
              &0 < &2 /\ &2 <= (&i + &1) + &1 [sufficient27] by (MP_TAC (SPEC `i:num` REAL_POS) THEN REAL_ARITH_TAC), hyp, fact;
              &0 < &2 /\ &2 <= &(SUC (SUC i)) [sufficient26] by REWRITE_TAC [ADD1; GSYM REAL_OF_NUM_ADD], sufficient27;
            qed by MATCH_MP_TAC REAL_LE_INV2, sufficient26;
            thus abs (x pow SUC i) <= inv (&2)
            proof
              abs x <= inv (&2) [branch] by (CONV_TAC (RAND_CONV REAL_RAT_REDUCE_CONV) THEN ASM_REWRITE_TAC []), hyp, fact;
              &0 <= abs x pow i [branch2]
              proof
                &0 <= abs x [sufficient22] by REWRITE_TAC [REAL_ABS_POS];
              qed by MATCH_MP_TAC REAL_POW_LE, sufficient22;
              abs x pow i <= &1 [branch3]
              proof
                exists y. abs x <= y /\ y <= &1 [sufficient25]
                proof
                  take &1 / &2;
                qed by (ASM_REWRITE_TAC [] THEN CONV_TAC REAL_RAT_REDUCE_CONV), hyp, fact;
                abs x <= &1 [sufficient24] by MATCH_MP_TAC REAL_LE_TRANS, sufficient25;
                &0 <= abs x /\ abs x <= &1 [sufficient23] by REWRITE_TAC [REAL_ABS_POS], sufficient24;
              qed by MATCH_MP_TAC REAL_POW_1_LE, sufficient23;
              abs x <= inv (&2) /\ &0 <= abs x pow i /\ abs x pow i <= &1 [sufficient21] by REPEAT CONJ_TAC, hyp, fact, branch, branch2, branch3;
              &0 <= abs x /\
              abs x <= inv (&2) /\
              &0 <= abs x pow i /\
              abs x pow i <= &1 [sufficient20] by REWRITE_TAC [REAL_LE_INV_EQ; REAL_ABS_POS], sufficient21;
              abs x * abs x pow i <= inv (&2) * &1 [sufficient19] by MATCH_MP_TAC REAL_LE_MUL2, sufficient20;
              abs x * abs x pow i <= inv (&2) [sufficient18] by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID], hyp, fact, sufficient19;
            qed by REWRITE_TAC [real_pow; REAL_ABS_POW], sufficient18;
          end;
          &0 <= inv (&(SUC (SUC i))) /\
          inv (&(SUC (SUC i))) <= inv (&2) /\
          &0 <= abs x pow SUC i /\
          abs x pow SUC i <= inv (&2) [sufficient16] by REWRITE_TAC [REAL_POS; REAL_ABS_POS; REAL_LE_INV_EQ; GSYM REAL_ABS_POW], sufficient17;
          inv (&(SUC (SUC i))) * abs x pow SUC i <= inv (&2) * inv (&2) [sufficient15] by MATCH_MP_TAC REAL_LE_MUL2, sufficient16;
          ((inv (&(SUC (SUC i))) * abs x pow SUC i) * inv (&(SUC i))) * &(SUC i) <=
          inv (&2) * inv (&2) [sufficient14] by ASM_REWRITE_TAC [REAL_MUL_RID; GSYM REAL_MUL_ASSOC], hyp, fact, sufficient15;
          ((inv (&(SUC (SUC i))) * abs x pow SUC i) * inv (&(SUC i))) * &(SUC i) <=
          inv (&4) [sufficient13] by GEN_REWRITE_TAC RAND_CONV
            [EQT_ELIM (REAL_RAT_REDUCE_CONV `inv(&4) = inv(&2) * inv(&2)`)], hyp, fact, sufficient14;
          (inv (&(SUC (SUC i))) * abs x pow SUC i * inv (&(SUC i))) * &(SUC i) <=
          inv (&4) [sufficient12] by REWRITE_TAC [REAL_MUL_ASSOC], sufficient13;
          &(SUC i) * inv (&(SUC (SUC i))) * abs x pow SUC i * inv (&(SUC i)) <=
          inv (&4) [sufficient11] by ONCE_REWRITE_TAC [REAL_MUL_SYM], sufficient12;
          (&(SUC i) * inv (&(SUC (SUC i)))) * abs x pow SUC i * inv (&(SUC i)) <=
          inv (&4) [sufficient10] by REWRITE_TAC [GSYM REAL_MUL_ASSOC], sufficient11;
          (&(SUC i) * inv (&(SUC (SUC i)))) *
          abs x pow SUC i *
          inv (abs (&(SUC i))) <=
          inv (&4) [sufficient9] by REWRITE_TAC [REAL_ABS_NUM], sufficient10;
          (&(SUC i) * inv (&(SUC (SUC i)))) *
          abs (--x pow SUC i) *
          inv (abs (&(SUC i))) <=
          &1 * inv (&4) [sufficient8] by REWRITE_TAC [REAL_ABS_POW; REAL_ABS_NEG; REAL_MUL_LID], sufficient9;
        qed by REWRITE_TAC [real_div; REAL_ABS_MUL; REAL_ABS_NEG; REAL_ABS_INV], sufficient8;
      end;
      &(SUC i) / &(SUC (SUC i)) * (abs (--x) + &1 / &2 pow n) * &3 +
      &(SUC i) / &(SUC (SUC i)) * abs (--(--x pow SUC i / &(SUC i))) <=
      (&1 / &2 + &1 / &4) * &3 + &1 / &4 [sufficient6] by MATCH_MP_TAC REAL_LE_ADD2, sufficient7;
      &(SUC i) / &(SUC (SUC i)) * (abs (--x) + &1 / &2 pow n) * &3 +
      &(SUC i) / &(SUC (SUC i)) * abs (--(--x pow SUC i / &(SUC i))) +
      &1 / &2 <=
      (&1 / &2 + &1 / &4) * &3 + &1 / &4 + &1 / &2 [sufficient5] by REWRITE_TAC [REAL_ADD_ASSOC; REAL_LE_RADD], sufficient6;
    qed by GEN_REWRITE_TAC RAND_CONV
      [SYM
         (REAL_RAT_REDUCE_CONV
            `(&1 / &2 + &1 / &4) * &3 + &1 / &4 + &1 / &2`)], hyp, sufficient5;
  end;
  abs
  (u -
   &2 pow n *
   &(SUC i) / &(SUC (SUC i)) *
   --x *
   --(--x pow SUC i / &(SUC i))) <=
  &(SUC i) / &(SUC (SUC i)) * (abs (--x) + &1 / &2 pow n) * &3 +
  &(SUC i) / &(SUC (SUC i)) * abs (--(--x pow SUC i / &(SUC i))) +
  &1 / &2
  ==> abs (u - &2 pow n * --(--x pow SUC (SUC i) / &(SUC (SUC i)))) <= &3 [sufficient3] by MATCH_MP_TAC
    (REAL_ARITH `(a = b) /\ c <= d ==> a <= c ==> b <= d`), sufficient4;
  (&0 < &(SUC i) /\ &0 < &(SUC (SUC i))
   ==> abs
       (u -
        &2 pow n *
        &(SUC i) / &(SUC (SUC i)) *
        --x *
        --(--x pow SUC i / &(SUC i))) <=
       &(SUC i) / &(SUC (SUC i)) * (abs (--x) + &1 / &2 pow n) * &3 +
       &(SUC i) / &(SUC (SUC i)) * abs (--(--x pow SUC i / &(SUC i))) +
       &1 / &2)
  ==> abs (u - &2 pow n * --(--x pow SUC (SUC i) / &(SUC (SUC i)))) <= &3 [sufficient2] by REWRITE_TAC [REAL_OF_NUM_LT; LT_0], sufficient3;
  (&0 < &(SUC i) /\
   &0 < &(SUC (SUC i)) /\
   abs (s - &2 pow n * --x) <= &1 /\
   abs (t - &2 pow n * --(--x pow SUC i / &(SUC i))) <= &3 /\
   &2 * abs (u * &2 pow n * &(SUC (SUC i)) - &(SUC i) * s * t) <=
   &2 pow n * &(SUC (SUC i))
   ==> abs
       (u -
        &2 pow n *
        &(SUC i) / &(SUC (SUC i)) *
        --x *
        --(--x pow SUC i / &(SUC i))) <=
       &(SUC i) / &(SUC (SUC i)) * (abs (--x) + &1 / &2 pow n) * &3 +
       &(SUC i) / &(SUC (SUC i)) *
       &1 *
       abs (--(--x pow SUC i / &(SUC i))) +
       &1 / &2)
  ==> abs (u - &2 pow n * --(--x pow SUC (SUC i) / &(SUC (SUC i)))) <= &3 [sufficient] by ASM_REWRITE_TAC [REAL_LT_01; REAL_MUL_LID], hyp, sufficient2;
qed by MP_TAC
  (SPECL
     [`n:num`;
     `s:real`;
     `t:real`;
     `u:real`;
     `--x`;
     `-- (--x pow (SUC i) / &(SUC i))`;
     `&1`;
     `&3`;
     `&(SUC i)`;
     `&(SUC(SUC i))`] STEP_LEMMA2), hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Expand the "!k. SUC k < r ==> P k" term for given numeral r.              *)
(* ------------------------------------------------------------------------- *)

let EXPAND_RANGE_CONV =
  let pth0 = Miz3_inline.prove
   (`(!k. SUC k < 0 ==> P k) <=> T`,
    ("@binding:Library/calc_real.ml:947:13:__miz3_local_46416:0", {miz|parameter P be num->bool;
(!(k:num). (SUC:num->num) (k:num) < 0 ==> (P:num->bool) (k:num)) =
(T:bool) [1] by REWRITE_TAC [LT];
|miz}))
  and pth1 = Miz3_inline.prove
   (`(!k. k < (SUC m) ==> P k) <=>
     (!k. k < m ==> P k) /\ P m`,
    ("@binding:Library/calc_real.ml:950:13:__miz3_local_46493:0", {miz|parameter P be num->bool;
parameter m be num;
(!(k:num). (k:num) < (SUC:num->num) (m:num) ==> (P:num->bool) (k:num)) =
((!(k:num). (k:num) < (m:num) ==> (P:num->bool) (k:num)) /\
 (P:num->bool) (m:num)) [1]
proof
  (!(k:num).
       (k:num) = (m:num) \/ (k:num) < (m:num) ==> (P:num->bool) (k:num)) =
  ((!(k:num). (k:num) < (m:num) ==> (P:num->bool) (k:num)) /\
   (P:num->bool) (m:num)) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LT]),2;
|miz}))
  and pth2 = Miz3_inline.prove
   (`(!k. k < 0 ==> P k) <=> T`,
    ("@binding:Library/calc_real.ml:954:13:__miz3_local_46619:0", {miz|parameter P be num->bool;
(!(k:num). (k:num) < 0 ==> (P:num->bool) (k:num)) = (T:bool) [1] by REWRITE_TAC [LT];
|miz})) in
  let triv_conv = GEN_REWRITE_CONV I [pth0]
  and trivial_conv = GEN_REWRITE_CONV I [pth2]
  and nontrivial_conv = GEN_REWRITE_CONV I [pth1] in
  let s_tm = `s:real`
  and m_tm = `m:num`
  and n_tm = `n:num` in
  let rec expand_conv tm =
    try trivial_conv tm
    with Failure _ ->
        let mth = num_CONV(rand(lhand(body(rand tm)))) in
        let th1 = BINDER_CONV(LAND_CONV(RAND_CONV(K mth))) tm in
        let th2 = TRANS th1 (nontrivial_conv (rand(concl th1))) in
        let th3 = COMB2_CONV (RAND_CONV expand_conv) (SUBS_CONV[SYM mth])
                             (rand(concl th2)) in
        TRANS th2 th3 in
  let hack_conv =
    triv_conv ORELSEC
    (BINDER_CONV (LAND_CONV
       ((RAND_CONV num_CONV) THENC REWR_CONV LT_SUC)) THENC
     expand_conv) in
  hack_conv;;

(* ------------------------------------------------------------------------- *)
(* Lemmas leading to iterative versions.                                     *)
(* ------------------------------------------------------------------------- *)

let STEP_EXP_THM = Miz3_inline.prove
 (`abs(x) <= &1 /\
   abs(s - &2 pow n * x) < &1 /\
   abs(t(i) - &2 pow n * (x pow i / &(FACT i))) <= k ==>
   &2 * abs(t(SUC i) * &2 pow n * &(SUC i) - s * t(i)) <= &2 pow n * &(SUC i)
   ==> abs(t(SUC i) - &2 pow n * (x pow (SUC i)) / &(FACT(SUC i))) <=
            (&2 / &(SUC i)) * k + &1 / &(FACT(SUC i)) + &1 / &2`,
  ("@binding:Library/calc_real.ml:983:4:STEP_EXP_THM:0", {miz|parameter s x k be real;
parameter t be num->real;
parameter n i be num;
abs x <= &1 /\
abs (s - &2 pow n * x) < &1 /\
abs (t i - &2 pow n * x pow i / &(FACT i)) <= k
==> &2 * abs (t (SUC i) * &2 pow n * &(SUC i) - s * t i) <=
    &2 pow n * &(SUC i)
==> abs (t (SUC i) - &2 pow n * x pow SUC i / &(FACT (SUC i))) <=
    &2 / &(SUC i) * k + &1 / &(FACT (SUC i)) + &1 / &2
proof
  assume abs x <= &1 /\
  abs (s - &2 pow n * x) < &1 /\
  abs (t i - &2 pow n * x pow i / &(FACT i)) <= k [hyp];
  assume &2 * abs (t (SUC i) * &2 pow n * &(SUC i) - s * t i) <=
  &2 pow n * &(SUC i) [hyp2];
  abs (s - &2 pow n * x) <= &1 [sufficient3] by MATCH_MP_TAC REAL_LT_IMP_LE, hyp;
  abs x <= &1 /\
  abs (s - &2 pow n * x) <= &1 /\
  abs (t i - &2 pow n * x pow i / &(FACT i)) <= k /\
  &2 * abs (t (SUC i) * &2 pow n * &(SUC i) - s * t i) <=
  &2 pow n * &(SUC i) [sufficient2] by ASM_REWRITE_TAC [], hyp, hyp2, sufficient3;
  exists s t'.
      abs x <= &1 /\
      abs (s - &2 pow n * x) <= &1 /\
      abs (t' - &2 pow n * x pow i / &(FACT i)) <= k /\
      &2 * abs (t (SUC i) * &2 pow n * &(SUC i) - s * t') <=
      &2 pow n * &(SUC i) [sufficient] by MAP_EVERY EXISTS_TAC [`s:real`; `t(i:num):real`], hyp, hyp2, sufficient2;
qed by MATCH_MP_TAC (GEN_ALL STEP_EXP), sufficient;
|miz}));;

let STEP_EXP_RULE th =
  let th1 = MATCH_MP STEP_EXP_THM th in
  let th2 = UNDISCH(PURE_REWRITE_RULE[ARITH_SUC] th1) in
  let th3 = CONV_RULE(RAND_CONV(ONCE_DEPTH_CONV NUM_FACT_CONV)) th2 in
  let th4 = CONV_RULE(RAND_CONV REAL_RAT_REDUCE_CONV) th3 in
  let th5 = ASSUME(find is_conj (hyp th)) in
  let th6a,th6b = (I F_F CONJUNCT1) (CONJ_PAIR th5) in
  CONJ th6a (CONJ th6b th4);;

let STEP_EXP_0 = (Miz3_inline.undisch_theorem "@binding:Library/calc_real.ml:1004:4:STEP_EXP_0:0" {miz|parameter s x be real;
parameter t be num->real;
parameter n be num;
(real_le:real->real->bool) ((real_abs:real->real) (x:real))
((real_of_num:num->real)1) /\
(real_lt:real->real->bool)
((real_abs:real->real)
((real_sub:real->real->real) (s:real)
((real_mul:real->real->real)
 ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
(x:real))))
((real_of_num:num->real)1) /\
(t:num->real) 0 =
(real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)
==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_of_num:num->real)1) /\
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (s:real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    (x:real))))
    ((real_of_num:num->real)1) /\
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((t:num->real) 0)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) 0)
    ((real_of_num:num->real)((FACT:num->num) 0))))))
    ((real_of_num:num->real)0) [1]
proof
  (t:num->real) 0 =
  (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)
  ==> (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (s:real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      (x:real))))
      ((real_of_num:num->real)1)
  ==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
      ((real_of_num:num->real)1)
  ==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
      ((real_of_num:num->real)1) /\
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (s:real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      (x:real))))
      ((real_of_num:num->real)1) /\
      (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) ((t:num->real) 0)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((real_div:real->real->real)
       ((real_pow:real->num->real) (x:real) 0)
      ((real_of_num:num->real)((FACT:num->num) 0))))))
      ((real_of_num:num->real)0) [2]
  proof
    assume (t:num->real) 0 =
           (real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num) [3];
    assume (real_lt:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (s:real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (n:num))
           (x:real))))
           ((real_of_num:num->real)1) [4];
    assume (real_le:real->real->bool) ((real_abs:real->real) (x:real))
           ((real_of_num:num->real)1) [5];
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))))
    ((real_of_num:num->real)0) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [REAL_SUB_REFL; REAL_ABS_0; REAL_LE_REFL]),5,4,3;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) 0)
    ((real_of_num:num->real)((FACT:num->num) 0))))))
    ((real_of_num:num->real)0) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [real_pow; FACT; real_div; REAL_INV_1; REAL_MUL_RID]),5,4,3,6;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz});;

let STEP_EXP_1 = (Miz3_inline.open_theorem 2 "@binding:Library/calc_real.ml:1015:4:STEP_EXP_1:0" {miz|parameter s x be real;
parameter t be num->real;
parameter n be num;
(real_le:real->real->bool)
((real_mul:real->real->real) ((real_of_num:num->real)2)
((real_abs:real->real)
((real_sub:real->real->real)
 ((real_mul:real->real->real) ((t:num->real) 1)
 ((real_mul:real->real->real)
  ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
 ((real_of_num:num->real)1)))
((real_mul:real->real->real) (s:real) ((t:num->real) 0)))))
((real_mul:real->real->real)
 ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
((real_of_num:num->real)1))
==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_of_num:num->real)1) /\
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (s:real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    (x:real))))
    ((real_of_num:num->real)1) /\
    (t:num->real) 0 =
    (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)
==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_of_num:num->real)1) /\
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (s:real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    (x:real))))
    ((real_of_num:num->real)1) /\
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((t:num->real) 1)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) 1)
    ((real_of_num:num->real)((FACT:num->num) 1))))))
    ((real_div:real->real->real) ((real_of_num:num->real)3)
    ((real_of_num:num->real)2)) [1] by exec_tactic "ACCEPT_TAC (DISCH_ALL (STEP_EXP_RULE STEP_EXP_0))";
|miz});;     (* e(1) = 3/2           *)
let STEP_EXP_2 = (Miz3_inline.open_theorem 3 "@binding:Library/calc_real.ml:1016:4:STEP_EXP_2:0" {miz|parameter s x be real;
parameter t be num->real;
parameter n be num;
(real_le:real->real->bool)
((real_mul:real->real->real) ((real_of_num:num->real)2)
((real_abs:real->real)
((real_sub:real->real->real)
 ((real_mul:real->real->real) ((t:num->real) 1)
 ((real_mul:real->real->real)
  ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
 ((real_of_num:num->real)1)))
((real_mul:real->real->real) (s:real) ((t:num->real) 0)))))
((real_mul:real->real->real)
 ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
((real_of_num:num->real)1))
==> (real_le:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((t:num->real) 2)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)2)))
    ((real_mul:real->real->real) (s:real) ((t:num->real) 1)))))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_of_num:num->real)2))
==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_of_num:num->real)1) /\
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (s:real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    (x:real))))
    ((real_of_num:num->real)1) /\
    (t:num->real) 0 =
    (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)
==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_of_num:num->real)1) /\
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (s:real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    (x:real))))
    ((real_of_num:num->real)1) /\
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((t:num->real) 2)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) 2)
    ((real_of_num:num->real)((FACT:num->num) 2))))))
    ((real_div:real->real->real) ((real_of_num:num->real)5)
    ((real_of_num:num->real)2)) [1] by exec_tactic "ACCEPT_TAC (DISCH_ALL (STEP_EXP_RULE STEP_EXP_1))";
|miz});;     (* e(2) = 5/2           *)
let STEP_EXP_3 = (Miz3_inline.open_theorem 4 "@binding:Library/calc_real.ml:1017:4:STEP_EXP_3:0" {miz|parameter s x be real;
parameter t be num->real;
parameter n be num;
(real_le:real->real->bool)
((real_mul:real->real->real) ((real_of_num:num->real)2)
((real_abs:real->real)
((real_sub:real->real->real)
 ((real_mul:real->real->real) ((t:num->real) 3)
 ((real_mul:real->real->real)
  ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
 ((real_of_num:num->real)3)))
((real_mul:real->real->real) (s:real) ((t:num->real) 2)))))
((real_mul:real->real->real)
 ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
((real_of_num:num->real)3))
==> (real_le:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((t:num->real) 1)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)1)))
    ((real_mul:real->real->real) (s:real) ((t:num->real) 0)))))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_of_num:num->real)1))
==> (real_le:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((t:num->real) 2)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)2)))
    ((real_mul:real->real->real) (s:real) ((t:num->real) 1)))))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_of_num:num->real)2))
==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_of_num:num->real)1) /\
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (s:real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    (x:real))))
    ((real_of_num:num->real)1) /\
    (t:num->real) 0 =
    (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)
==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_of_num:num->real)1) /\
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (s:real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    (x:real))))
    ((real_of_num:num->real)1) /\
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((t:num->real) 3)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) 3)
    ((real_of_num:num->real)((FACT:num->num) 3))))))
    ((real_div:real->real->real) ((real_of_num:num->real)7)
    ((real_of_num:num->real)3)) [1] by exec_tactic "ACCEPT_TAC (DISCH_ALL (STEP_EXP_RULE STEP_EXP_2))";
|miz});;     (* e(3) = 7/3           *)
let STEP_EXP_4 = (Miz3_inline.open_theorem 5 "@binding:Library/calc_real.ml:1018:4:STEP_EXP_4:0" {miz|parameter s x be real;
parameter t be num->real;
parameter n be num;
(real_le:real->real->bool)
((real_mul:real->real->real) ((real_of_num:num->real)2)
((real_abs:real->real)
((real_sub:real->real->real)
 ((real_mul:real->real->real) ((t:num->real) 3)
 ((real_mul:real->real->real)
  ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
 ((real_of_num:num->real)3)))
((real_mul:real->real->real) (s:real) ((t:num->real) 2)))))
((real_mul:real->real->real)
 ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
((real_of_num:num->real)3))
==> (real_le:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((t:num->real) 1)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)1)))
    ((real_mul:real->real->real) (s:real) ((t:num->real) 0)))))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_of_num:num->real)1))
==> (real_le:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((t:num->real) 2)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)2)))
    ((real_mul:real->real->real) (s:real) ((t:num->real) 1)))))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_of_num:num->real)2))
==> (real_le:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((t:num->real) 4)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)4)))
    ((real_mul:real->real->real) (s:real) ((t:num->real) 3)))))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_of_num:num->real)4))
==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_of_num:num->real)1) /\
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (s:real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    (x:real))))
    ((real_of_num:num->real)1) /\
    (t:num->real) 0 =
    (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)
==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_of_num:num->real)1) /\
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (s:real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    (x:real))))
    ((real_of_num:num->real)1) /\
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((t:num->real) 4)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) 4)
    ((real_of_num:num->real)((FACT:num->num) 4))))))
    ((real_div:real->real->real) ((real_of_num:num->real)41)
    ((real_of_num:num->real)24)) [1] by exec_tactic "ACCEPT_TAC (DISCH_ALL (STEP_EXP_RULE STEP_EXP_3))";
|miz});;     (* e(4) = 41/24         *)
let STEP_EXP_5 = (Miz3_inline.open_theorem 6 "@binding:Library/calc_real.ml:1019:4:STEP_EXP_5:0" {miz|parameter s x be real;
parameter t be num->real;
parameter n be num;
(real_le:real->real->bool)
((real_mul:real->real->real) ((real_of_num:num->real)2)
((real_abs:real->real)
((real_sub:real->real->real)
 ((real_mul:real->real->real) ((t:num->real) 3)
 ((real_mul:real->real->real)
  ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
 ((real_of_num:num->real)3)))
((real_mul:real->real->real) (s:real) ((t:num->real) 2)))))
((real_mul:real->real->real)
 ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
((real_of_num:num->real)3))
==> (real_le:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((t:num->real) 5)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)5)))
    ((real_mul:real->real->real) (s:real) ((t:num->real) 4)))))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_of_num:num->real)5))
==> (real_le:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((t:num->real) 1)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)1)))
    ((real_mul:real->real->real) (s:real) ((t:num->real) 0)))))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_of_num:num->real)1))
==> (real_le:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((t:num->real) 2)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)2)))
    ((real_mul:real->real->real) (s:real) ((t:num->real) 1)))))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_of_num:num->real)2))
==> (real_le:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((t:num->real) 4)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)4)))
    ((real_mul:real->real->real) (s:real) ((t:num->real) 3)))))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_of_num:num->real)4))
==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_of_num:num->real)1) /\
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (s:real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    (x:real))))
    ((real_of_num:num->real)1) /\
    (t:num->real) 0 =
    (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)
==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_of_num:num->real)1) /\
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (s:real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    (x:real))))
    ((real_of_num:num->real)1) /\
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((t:num->real) 5)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) 5)
    ((real_of_num:num->real)((FACT:num->num) 5))))))
    ((real_div:real->real->real) ((real_of_num:num->real)143)
    ((real_of_num:num->real)120)) [1] by exec_tactic "ACCEPT_TAC (DISCH_ALL (STEP_EXP_RULE STEP_EXP_4))";
|miz});;     (* e(5) = 143/120       *)

let STEP_EXP_4_PLUS = Miz3_inline.prove
 (`4 <= m /\
   abs(x) <= &1 /\
   abs(s - &2 pow n * x) < &1 /\
   (t(0) = &2 pow n) /\
   (!k. SUC k < SUC m ==>
                &2 * abs(t(SUC k) * &2 pow n * &(SUC k) - s * t(k))
                <= &2 pow n * &(SUC k))
   ==> abs(t m - &2 pow n * x pow m / &(FACT m)) <= &2`,
  ("@binding:Library/calc_real.ml:1021:4:STEP_EXP_4_PLUS:0", {miz|parameter s x be real;
parameter t be num->real;
parameter n m be num;
4 <= (m:num) /\
(real_le:real->real->bool) ((real_abs:real->real) (x:real))
((real_of_num:num->real)1) /\
(real_lt:real->real->bool)
((real_abs:real->real)
((real_sub:real->real->real) (s:real)
((real_mul:real->real->real)
 ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
(x:real))))
((real_of_num:num->real)1) /\
(t:num->real) 0 =
(real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) /\
(!(k:num).
     (SUC:num->num) (k:num) < (SUC:num->num) (m:num)
     ==> (real_le:real->real->bool)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((real_abs:real->real)
         ((real_sub:real->real->real)
          ((real_mul:real->real->real)
           ((t:num->real) ((SUC:num->num) (k:num)))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num))
          ((real_of_num:num->real)((SUC:num->num) (k:num)))))
         ((real_mul:real->real->real) (s:real) ((t:num->real) (k:num))))))
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         ((real_of_num:num->real)((SUC:num->num) (k:num)))))
==> (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((t:num->real) (m:num))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) (m:num))
    ((real_of_num:num->real)((FACT:num->num) (m:num)))))))
    ((real_of_num:num->real)2) [1]
proof
  4 <= (m:num)
  ==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
      ((real_of_num:num->real)1) /\
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (s:real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      (x:real))))
      ((real_of_num:num->real)1) /\
      (t:num->real) 0 =
      (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) /\
      (!(k:num).
           (SUC:num->num) (k:num) < (SUC:num->num) (m:num)
           ==> (real_le:real->real->bool)
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_abs:real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real)
                 ((t:num->real) ((SUC:num->num) (k:num)))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (n:num))
                ((real_of_num:num->real)((SUC:num->num) (k:num)))))
               ((real_mul:real->real->real) (s:real)
               ((t:num->real) (k:num))))))
               ((real_mul:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (n:num))
               ((real_of_num:num->real)((SUC:num->num) (k:num)))))
  ==> (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) ((t:num->real) (m:num))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((real_div:real->real->real)
       ((real_pow:real->num->real) (x:real) (m:num))
      ((real_of_num:num->real)((FACT:num->num) (m:num)))))))
      ((real_of_num:num->real)2) [2]
  proof
    assume 4 <= (m:num) [3];
    !(d:num).
        (real_le:real->real->bool) ((real_abs:real->real) (x:real))
        ((real_of_num:num->real)1) /\
        (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (s:real)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (n:num))
        (x:real))))
        ((real_of_num:num->real)1) /\
        (t:num->real) 0 =
        (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) /\
        (!(k:num).
             (SUC:num->num) (k:num) < (SUC:num->num) (4 + (d:num))
             ==> (real_le:real->real->bool)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)2)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real)
                  ((real_mul:real->real->real)
                   ((t:num->real) ((SUC:num->num) (k:num)))
                  ((real_mul:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)2)
                   (n:num))
                  ((real_of_num:num->real)((SUC:num->num) (k:num)))))
                 ((real_mul:real->real->real) (s:real)
                 ((t:num->real) (k:num))))))
                 ((real_mul:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)2)
                  (n:num))
                 ((real_of_num:num->real)((SUC:num->num) (k:num)))))
        ==> (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real) ((t:num->real) (4 + (d:num)))
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)2)
             (n:num))
            ((real_div:real->real->real)
             ((real_pow:real->num->real) (x:real) (4 + (d:num)))
            ((real_of_num:num->real)((FACT:num->num) (4 + (d:num))))))))
            ((real_of_num:num->real)2) [4]
    proof
      let d be num;
      (real_le:real->real->bool) ((real_abs:real->real) (x:real))
      ((real_of_num:num->real)1)
      ==> (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (s:real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num))
          (x:real))))
          ((real_of_num:num->real)1) /\
          (t:num->real) 0 =
          (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) /\
          (!(k:num).
               (SUC:num->num) (k:num) < (SUC:num->num) (4 + (d:num))
               ==> (real_le:real->real->bool)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real)
                    ((real_mul:real->real->real)
                     ((t:num->real) ((SUC:num->num) (k:num)))
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)2)
                     (n:num))
                    ((real_of_num:num->real)((SUC:num->num) (k:num)))))
                   ((real_mul:real->real->real) (s:real)
                   ((t:num->real) (k:num))))))
                   ((real_mul:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    (n:num))
                   ((real_of_num:num->real)((SUC:num->num) (k:num)))))
      ==> (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) ((t:num->real) (4 + (d:num)))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num))
          ((real_div:real->real->real)
           ((real_pow:real->num->real) (x:real) (4 + (d:num)))
          ((real_of_num:num->real)((FACT:num->num) (4 + (d:num))))))))
          ((real_of_num:num->real)2) [5]
      proof
        assume (real_le:real->real->bool)
               ((real_abs:real->real) (x:real))
               ((real_of_num:num->real)1) [6];
        (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (s:real)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (n:num))
        (x:real))))
        ((real_of_num:num->real)1)
        ==> (t:num->real) 0 =
            (real_pow:real->num->real) ((real_of_num:num->real)2)
            (n:num) /\
            (!(k:num).
                 (SUC:num->num) (k:num) < (SUC:num->num) (4 + (d:num))
                 ==> (real_le:real->real->bool)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)2)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real)
                      ((real_mul:real->real->real)
                       ((t:num->real) ((SUC:num->num) (k:num)))
                      ((real_mul:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_of_num:num->real)2)
                       (n:num))
                      ((real_of_num:num->real)((SUC:num->num) (k:num)))))
                     ((real_mul:real->real->real) (s:real)
                     ((t:num->real) (k:num))))))
                     ((real_mul:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)2)
                      (n:num))
                     ((real_of_num:num->real)((SUC:num->num) (k:num)))))
        ==> (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real) ((t:num->real) (4 + (d:num)))
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)2)
             (n:num))
            ((real_div:real->real->real)
             ((real_pow:real->num->real) (x:real) (4 + (d:num)))
            ((real_of_num:num->real)((FACT:num->num) (4 + (d:num))))))))
            ((real_of_num:num->real)2) [7]
        proof
          assume (real_lt:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (s:real)
                 ((real_mul:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)2)
                  (n:num))
                 (x:real))))
                 ((real_of_num:num->real)1) [8];
          (t:num->real) 0 =
          (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)
          ==> (!(k:num).
                   (SUC:num->num) (k:num) <
                   (SUC:num->num) (4 + (d:num))
                   ==> (real_le:real->real->bool)
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)2)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real)
                        ((real_mul:real->real->real)
                         ((t:num->real) ((SUC:num->num) (k:num)))
                        ((real_mul:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_of_num:num->real)2)
                         (n:num))
                        ((real_of_num:num->real)((SUC:num->num)
                                                (k:num)))))
                       ((real_mul:real->real->real) (s:real)
                       ((t:num->real) (k:num))))))
                       ((real_mul:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_of_num:num->real)2)
                        (n:num))
                       ((real_of_num:num->real)((SUC:num->num) (k:num)))))
          ==> (real_le:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real)
               ((t:num->real) (4 + (d:num)))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_div:real->real->real)
               ((real_pow:real->num->real) (x:real) (4 + (d:num)))
              ((real_of_num:num->real)((FACT:num->num) (4 + (d:num))))))))
              ((real_of_num:num->real)2) [9]
          proof
            assume (t:num->real) 0 =
                   (real_pow:real->num->real)
                   ((real_of_num:num->real)2)
                   (n:num) [10];
            (real_le:real->real->bool)
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_abs:real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real) ((t:num->real) 4)
             ((real_mul:real->real->real)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (n:num))
             ((real_of_num:num->real)4)))
            ((real_mul:real->real->real) (s:real) ((t:num->real) 3)))))
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)2)
             (n:num))
            ((real_of_num:num->real)4))
            ==> (real_le:real->real->bool)
                ((real_mul:real->real->real) ((real_of_num:num->real)2)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((real_mul:real->real->real) ((t:num->real) 3)
                 ((real_mul:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)2)
                  (n:num))
                 ((real_of_num:num->real)3)))
                ((real_mul:real->real->real) (s:real)
                ((t:num->real) 2)))))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (n:num))
                ((real_of_num:num->real)3))
            ==> (real_le:real->real->bool)
                ((real_mul:real->real->real) ((real_of_num:num->real)2)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((real_mul:real->real->real) ((t:num->real) 2)
                 ((real_mul:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)2)
                  (n:num))
                 ((real_of_num:num->real)2)))
                ((real_mul:real->real->real) (s:real)
                ((t:num->real) 1)))))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (n:num))
                ((real_of_num:num->real)2))
            ==> (real_le:real->real->bool)
                ((real_mul:real->real->real) ((real_of_num:num->real)2)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((real_mul:real->real->real) ((t:num->real) 1)
                 ((real_mul:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)2)
                  (n:num))
                 ((real_of_num:num->real)1)))
                ((real_mul:real->real->real) (s:real)
                ((t:num->real) 0)))))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (n:num))
                ((real_of_num:num->real)1))
            ==> (real_le:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real) ((t:num->real) 4)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (n:num))
                ((real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real) 4)
                ((real_of_num:num->real)((FACT:num->num) 4))))))
                ((real_of_num:num->real)2) [11]
            proof
              assume (real_le:real->real->bool)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)2)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real)
                      ((real_mul:real->real->real) ((t:num->real) 4)
                      ((real_mul:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_of_num:num->real)2)
                       (n:num))
                      ((real_of_num:num->real)4)))
                     ((real_mul:real->real->real) (s:real)
                     ((t:num->real) 3)))))
                     ((real_mul:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)2)
                      (n:num))
                     ((real_of_num:num->real)4)) [12];
              assume (real_le:real->real->bool)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)2)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real)
                      ((real_mul:real->real->real) ((t:num->real) 3)
                      ((real_mul:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_of_num:num->real)2)
                       (n:num))
                      ((real_of_num:num->real)3)))
                     ((real_mul:real->real->real) (s:real)
                     ((t:num->real) 2)))))
                     ((real_mul:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)2)
                      (n:num))
                     ((real_of_num:num->real)3)) [13];
              assume (real_le:real->real->bool)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)2)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real)
                      ((real_mul:real->real->real) ((t:num->real) 2)
                      ((real_mul:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_of_num:num->real)2)
                       (n:num))
                      ((real_of_num:num->real)2)))
                     ((real_mul:real->real->real) (s:real)
                     ((t:num->real) 1)))))
                     ((real_mul:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)2)
                      (n:num))
                     ((real_of_num:num->real)2)) [14];
              assume (real_le:real->real->bool)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)2)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real)
                      ((real_mul:real->real->real) ((t:num->real) 1)
                      ((real_mul:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_of_num:num->real)2)
                       (n:num))
                      ((real_of_num:num->real)1)))
                     ((real_mul:real->real->real) (s:real)
                     ((t:num->real) 0)))))
                     ((real_mul:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)2)
                      (n:num))
                     ((real_of_num:num->real)1)) [15];
              (real_le:real->real->bool)
              ((real_div:real->real->real) ((real_of_num:num->real)41)
              ((real_of_num:num->real)24))
              ((real_of_num:num->real)2) [16]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (CONV_TAC REAL_RAT_REDUCE_CONV),6,8,10,15,14,13,12;
              (real_le:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real) ((t:num->real) 4)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_div:real->real->real)
               ((real_pow:real->num->real) (x:real) 4)
              ((real_of_num:num->real)((FACT:num->num) 4))))))
              ((real_div:real->real->real) ((real_of_num:num->real)41)
              ((real_of_num:num->real)24))
              ==> (real_le:real->real->bool)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) ((t:num->real) 4)
                  ((real_mul:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)2)
                   (n:num))
                  ((real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real) 4)
                  ((real_of_num:num->real)((FACT:num->num) 4))))))
                  ((real_of_num:num->real)2) [17]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "b <= c ==> a <= b ==> a <= c"))),6,8,10,15,14,13,12,16;
              ((real_le:real->real->bool)
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_abs:real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real) ((t:num->real) 3)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (n:num))
                ((real_of_num:num->real)3)))
               ((real_mul:real->real->real) (s:real) ((t:num->real) 2)))))
               ((real_mul:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (n:num))
               ((real_of_num:num->real)3))
               ==> (real_le:real->real->bool)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real)
                    ((real_mul:real->real->real) ((t:num->real) 1)
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)2)
                     (n:num))
                    ((real_of_num:num->real)1)))
                   ((real_mul:real->real->real) (s:real)
                   ((t:num->real) 0)))))
                   ((real_mul:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    (n:num))
                   ((real_of_num:num->real)1))
               ==> (real_le:real->real->bool)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real)
                    ((real_mul:real->real->real) ((t:num->real) 2)
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)2)
                     (n:num))
                    ((real_of_num:num->real)2)))
                   ((real_mul:real->real->real) (s:real)
                   ((t:num->real) 1)))))
                   ((real_mul:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    (n:num))
                   ((real_of_num:num->real)2))
               ==> (real_le:real->real->bool)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real)
                    ((real_mul:real->real->real) ((t:num->real) 4)
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)2)
                     (n:num))
                    ((real_of_num:num->real)4)))
                   ((real_mul:real->real->real) (s:real)
                   ((t:num->real) 3)))))
                   ((real_mul:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    (n:num))
                   ((real_of_num:num->real)4))
               ==> (real_le:real->real->bool)
                   ((real_abs:real->real) (x:real))
                   ((real_of_num:num->real)1) /\
                   (real_lt:real->real->bool)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real) (s:real)
                   ((real_mul:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    (n:num))
                   (x:real))))
                   ((real_of_num:num->real)1) /\
                   (t:num->real) 0 =
                   (real_pow:real->num->real)
                   ((real_of_num:num->real)2)
                   (n:num)
               ==> (real_le:real->real->bool)
                   ((real_abs:real->real) (x:real))
                   ((real_of_num:num->real)1) /\
                   (real_lt:real->real->bool)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real) (s:real)
                   ((real_mul:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    (n:num))
                   (x:real))))
                   ((real_of_num:num->real)1) /\
                   (real_le:real->real->bool)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real) ((t:num->real) 4)
                   ((real_mul:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    (n:num))
                   ((real_div:real->real->real)
                    ((real_pow:real->num->real) (x:real) 4)
                   ((real_of_num:num->real)((FACT:num->num) 4))))))
                   ((real_div:real->real->real)
                    ((real_of_num:num->real)41)
                   ((real_of_num:num->real)24)))
              ==> (real_le:real->real->bool)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) ((t:num->real) 4)
                  ((real_mul:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)2)
                   (n:num))
                  ((real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real) 4)
                  ((real_of_num:num->real)((FACT:num->num) 4))))))
                  ((real_of_num:num->real)2) [18]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,8,10,15,14,13,12,17;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (DISCH_ALL STEP_EXP_4)),6,8,10,15,14,13,12,18;
            (((real_le:real->real->bool)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_abs:real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real) ((t:num->real) 1)
               ((real_mul:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (n:num))
               ((real_of_num:num->real)1)))
              ((real_mul:real->real->real) (s:real) ((t:num->real) 0)))))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_of_num:num->real)1)) /\
              (real_le:real->real->bool)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_abs:real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real) ((t:num->real) 2)
               ((real_mul:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (n:num))
               ((real_of_num:num->real)2)))
              ((real_mul:real->real->real) (s:real) ((t:num->real) 1)))))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_of_num:num->real)2))) /\
             (real_le:real->real->bool)
             ((real_mul:real->real->real) ((real_of_num:num->real)2)
             ((real_abs:real->real)
             ((real_sub:real->real->real)
              ((real_mul:real->real->real) ((t:num->real) 3)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_of_num:num->real)3)))
             ((real_mul:real->real->real) (s:real) ((t:num->real) 2)))))
             ((real_mul:real->real->real)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (n:num))
             ((real_of_num:num->real)3))) /\
            (real_le:real->real->bool)
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_abs:real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real) ((t:num->real) 4)
             ((real_mul:real->real->real)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (n:num))
             ((real_of_num:num->real)4)))
            ((real_mul:real->real->real) (s:real) ((t:num->real) 3)))))
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)2)
             (n:num))
            ((real_of_num:num->real)4))
            ==> (real_le:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real) ((t:num->real) 4)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (n:num))
                ((real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real) 4)
                ((real_of_num:num->real)((FACT:num->num) 4))))))
                ((real_of_num:num->real)2) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),6,8,10,11;
            ((((!(k:num).
                    (k:num) < 0
                    ==> (real_le:real->real->bool)
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)2)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real)
                         ((real_mul:real->real->real)
                          ((t:num->real) ((SUC:num->num) (k:num)))
                         ((real_mul:real->real->real)
                          ((real_pow:real->num->real)
                           ((real_of_num:num->real)2)
                          (n:num))
                         ((real_of_num:num->real)((SUC:num->num)
                                                 (k:num)))))
                        ((real_mul:real->real->real) (s:real)
                        ((t:num->real) (k:num))))))
                        ((real_mul:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_of_num:num->real)2)
                         (n:num))
                        ((real_of_num:num->real)((SUC:num->num)
                                                (k:num))))) /\
               (real_le:real->real->bool)
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_abs:real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real) ((t:num->real) 1)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (n:num))
                ((real_of_num:num->real)1)))
               ((real_mul:real->real->real) (s:real) ((t:num->real) 0)))))
               ((real_mul:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (n:num))
               ((real_of_num:num->real)1))) /\
              (real_le:real->real->bool)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_abs:real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real) ((t:num->real) 2)
               ((real_mul:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (n:num))
               ((real_of_num:num->real)2)))
              ((real_mul:real->real->real) (s:real) ((t:num->real) 1)))))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_of_num:num->real)2))) /\
             (real_le:real->real->bool)
             ((real_mul:real->real->real) ((real_of_num:num->real)2)
             ((real_abs:real->real)
             ((real_sub:real->real->real)
              ((real_mul:real->real->real) ((t:num->real) 3)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_of_num:num->real)3)))
             ((real_mul:real->real->real) (s:real) ((t:num->real) 2)))))
             ((real_mul:real->real->real)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (n:num))
             ((real_of_num:num->real)3))) /\
            (real_le:real->real->bool)
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_abs:real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real) ((t:num->real) 4)
             ((real_mul:real->real->real)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (n:num))
             ((real_of_num:num->real)4)))
            ((real_mul:real->real->real) (s:real) ((t:num->real) 3)))))
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)2)
             (n:num))
            ((real_of_num:num->real)4))
            ==> (real_le:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real) ((t:num->real) 4)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (n:num))
                ((real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real) 4)
                ((real_of_num:num->real)((FACT:num->num) 4))))))
                ((real_of_num:num->real)2) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LT]),6,8,10,19;
            ((((!(k:num).
                    (k:num) < 0
                    ==> (real_le:real->real->bool)
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)2)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real)
                         ((real_mul:real->real->real)
                          ((t:num->real) ((SUC:num->num) (k:num)))
                         ((real_mul:real->real->real)
                          ((real_pow:real->num->real)
                           ((real_of_num:num->real)2)
                          (n:num))
                         ((real_of_num:num->real)((SUC:num->num)
                                                 (k:num)))))
                        ((real_mul:real->real->real) (s:real)
                        ((t:num->real) (k:num))))))
                        ((real_mul:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_of_num:num->real)2)
                         (n:num))
                        ((real_of_num:num->real)((SUC:num->num)
                                                (k:num))))) /\
               (real_le:real->real->bool)
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_abs:real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real)
                 ((t:num->real) ((SUC:num->num) 0))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (n:num))
                ((real_of_num:num->real)((SUC:num->num) 0))))
               ((real_mul:real->real->real) (s:real) ((t:num->real) 0)))))
               ((real_mul:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (n:num))
               ((real_of_num:num->real)((SUC:num->num) 0)))) /\
              (real_le:real->real->bool)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_abs:real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real)
                ((t:num->real) ((SUC:num->num) ((SUC:num->num) 0)))
               ((real_mul:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (n:num))
               ((real_of_num:num->real)((SUC:num->num)
                                       ((SUC:num->num) 0)))))
              ((real_mul:real->real->real) (s:real)
              ((t:num->real) ((SUC:num->num) 0))))))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_of_num:num->real)((SUC:num->num)
                                      ((SUC:num->num) 0))))) /\
             (real_le:real->real->bool)
             ((real_mul:real->real->real) ((real_of_num:num->real)2)
             ((real_abs:real->real)
             ((real_sub:real->real->real)
              ((real_mul:real->real->real)
               ((t:num->real)
               ((SUC:num->num) ((SUC:num->num) ((SUC:num->num) 0))))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_of_num:num->real)((SUC:num->num)
                                      ((SUC:num->num)
                                      ((SUC:num->num) 0))))))
             ((real_mul:real->real->real) (s:real)
             ((t:num->real) ((SUC:num->num) ((SUC:num->num) 0)))))))
             ((real_mul:real->real->real)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (n:num))
             ((real_of_num:num->real)((SUC:num->num)
                                     ((SUC:num->num)
                                     ((SUC:num->num) 0)))))) /\
            (real_le:real->real->bool)
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_abs:real->real)
            ((real_sub:real->real->real)
             ((real_mul:real->real->real)
              ((t:num->real)
              ((SUC:num->num)
              ((SUC:num->num) ((SUC:num->num) ((SUC:num->num) 0)))))
             ((real_mul:real->real->real)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (n:num))
             ((real_of_num:num->real)((SUC:num->num)
                                     ((SUC:num->num)
                                     ((SUC:num->num)
                                     ((SUC:num->num) 0)))))))
            ((real_mul:real->real->real) (s:real)
            ((t:num->real)
            ((SUC:num->num) ((SUC:num->num) ((SUC:num->num) 0))))))))
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)2)
             (n:num))
            ((real_of_num:num->real)((SUC:num->num)
                                    ((SUC:num->num)
                                    ((SUC:num->num) ((SUC:num->num) 0))))))
            ==> (real_le:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((t:num->real)
                 ((SUC:num->num)
                 ((SUC:num->num) ((SUC:num->num) ((SUC:num->num) 0)))))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (n:num))
                ((real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real)
                 ((SUC:num->num)
                 ((SUC:num->num) ((SUC:num->num) ((SUC:num->num) 0)))))
                ((real_of_num:num->real)((FACT:num->num)
                                        ((SUC:num->num)
                                        ((SUC:num->num)
                                        ((SUC:num->num)
                                        ((SUC:num->num) 0))))))))))
                ((real_of_num:num->real)2) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ARITH_SUC]),6,8,10,20;
            (!(k:num).
                 (k:num) <
                 (SUC:num->num)
                 ((SUC:num->num) ((SUC:num->num) ((SUC:num->num) 0)))
                 ==> (real_le:real->real->bool)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)2)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real)
                      ((real_mul:real->real->real)
                       ((t:num->real) ((SUC:num->num) (k:num)))
                      ((real_mul:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_of_num:num->real)2)
                       (n:num))
                      ((real_of_num:num->real)((SUC:num->num) (k:num)))))
                     ((real_mul:real->real->real) (s:real)
                     ((t:num->real) (k:num))))))
                     ((real_mul:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)2)
                      (n:num))
                     ((real_of_num:num->real)((SUC:num->num) (k:num)))))
            ==> (real_le:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((t:num->real)
                 ((SUC:num->num)
                 ((SUC:num->num) ((SUC:num->num) ((SUC:num->num) 0)))))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (n:num))
                ((real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real)
                 ((SUC:num->num)
                 ((SUC:num->num) ((SUC:num->num) ((SUC:num->num) 0)))))
                ((real_of_num:num->real)((FACT:num->num)
                                        ((SUC:num->num)
                                        ((SUC:num->num)
                                        ((SUC:num->num)
                                        ((SUC:num->num) 0))))))))))
                ((real_of_num:num->real)2) [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"(!k. k < (SUC m) ==> P k) <=>\\n     (!k. k < m ==> P k) /\\\\ P m\"),\n      (then_ (REWRITE_TAC [LT]) (MESON_TAC []))) in\nREWRITE_TAC [lemma]"),6,8,10,21;
            (!(k:num).
                 (k:num) < 4
                 ==> (real_le:real->real->bool)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)2)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real)
                      ((real_mul:real->real->real)
                       ((t:num->real) ((SUC:num->num) (k:num)))
                      ((real_mul:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_of_num:num->real)2)
                       (n:num))
                      ((real_of_num:num->real)((SUC:num->num) (k:num)))))
                     ((real_mul:real->real->real) (s:real)
                     ((t:num->real) (k:num))))))
                     ((real_mul:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)2)
                      (n:num))
                     ((real_of_num:num->real)((SUC:num->num) (k:num)))))
            ==> (real_le:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real) ((t:num->real) 4)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (n:num))
                ((real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real) 4)
                ((real_of_num:num->real)((FACT:num->num) 4))))))
                ((real_of_num:num->real)2) [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBST1_TAC (TOP_DEPTH_CONV num_CONV (parse_term "4"))),6,8,10,22;
            (!(k:num).
                 (k:num) < 4 + 0
                 ==> (real_le:real->real->bool)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)2)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real)
                      ((real_mul:real->real->real)
                       ((t:num->real) ((SUC:num->num) (k:num)))
                      ((real_mul:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_of_num:num->real)2)
                       (n:num))
                      ((real_of_num:num->real)((SUC:num->num) (k:num)))))
                     ((real_mul:real->real->real) (s:real)
                     ((t:num->real) (k:num))))))
                     ((real_mul:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)2)
                      (n:num))
                     ((real_of_num:num->real)((SUC:num->num) (k:num)))))
            ==> (real_le:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real) ((t:num->real) (4 + 0))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (n:num))
                ((real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real) (4 + 0))
                ((real_of_num:num->real)((FACT:num->num) (4 + 0)))))))
                ((real_of_num:num->real)2) [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES]),6,8,10,23;
            !(d:num).
                ((!(k:num).
                      (k:num) < 4 + (d:num)
                      ==> (real_le:real->real->bool)
                          ((real_mul:real->real->real)
                           ((real_of_num:num->real)2)
                          ((real_abs:real->real)
                          ((real_sub:real->real->real)
                           ((real_mul:real->real->real)
                            ((t:num->real) ((SUC:num->num) (k:num)))
                           ((real_mul:real->real->real)
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)2)
                            (n:num))
                           ((real_of_num:num->real)((SUC:num->num)
                                                   (k:num)))))
                          ((real_mul:real->real->real) (s:real)
                          ((t:num->real) (k:num))))))
                          ((real_mul:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_of_num:num->real)2)
                           (n:num))
                          ((real_of_num:num->real)((SUC:num->num)
                                                  (k:num)))))
                 ==> (real_le:real->real->bool)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real)
                      ((t:num->real) (4 + (d:num)))
                     ((real_mul:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)2)
                      (n:num))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real)
                      (4 + (d:num)))
                     ((real_of_num:num->real)((FACT:num->num)
                                             (4 + (d:num))))))))
                     ((real_of_num:num->real)2))
                ==> (!(k:num).
                         (k:num) < 4 + (SUC:num->num) (d:num)
                         ==> (real_le:real->real->bool)
                             ((real_mul:real->real->real)
                              ((real_of_num:num->real)2)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real)
                              ((real_mul:real->real->real)
                               ((t:num->real) ((SUC:num->num) (k:num)))
                              ((real_mul:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)2)
                               (n:num))
                              ((real_of_num:num->real)(
                                                      (SUC:num->num)
                                                      (k:num)))))
                             ((real_mul:real->real->real) (s:real)
                             ((t:num->real) (k:num))))))
                             ((real_mul:real->real->real)
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)2)
                              (n:num))
                             ((real_of_num:num->real)((SUC:num->num)
                                                     (k:num)))))
                ==> (real_le:real->real->bool)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real)
                     ((t:num->real) (4 + (SUC:num->num) (d:num)))
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)2)
                     (n:num))
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (4 + (SUC:num->num) (d:num)))
                    ((real_of_num:num->real)((FACT:num->num)
                                            (4 +
                                             (SUC:num->num) (d:num))))))))
                    ((real_of_num:num->real)2) [25]
            proof
              let d be num;
              assume (!(k:num).
                          (k:num) < 4 + (d:num)
                          ==> (real_le:real->real->bool)
                              ((real_mul:real->real->real)
                               ((real_of_num:num->real)2)
                              ((real_abs:real->real)
                              ((real_sub:real->real->real)
                               ((real_mul:real->real->real)
                                ((t:num->real)
                                ((SUC:num->num) (k:num)))
                               ((real_mul:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_of_num:num->real)2)
                                (n:num))
                               ((real_of_num:num->real)((SUC:num->num)
                                                       (k:num)))))
                              ((real_mul:real->real->real) (s:real)
                              ((t:num->real) (k:num))))))
                              ((real_mul:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)2)
                               (n:num))
                              ((real_of_num:num->real)((SUC:num->num)
                                                      (k:num)))))
                     ==> (real_le:real->real->bool)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real)
                          ((t:num->real) (4 + (d:num)))
                         ((real_mul:real->real->real)
                          ((real_pow:real->num->real)
                           ((real_of_num:num->real)2)
                          (n:num))
                         ((real_div:real->real->real)
                          ((real_pow:real->num->real) (x:real)
                          (4 + (d:num)))
                         ((real_of_num:num->real)((FACT:num->num)
                                                 (4 + (d:num))))))))
                         ((real_of_num:num->real)2) [26];
              (real_le:real->real->bool)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_abs:real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real)
                ((t:num->real) ((SUC:num->num) (4 + (d:num))))
               ((real_mul:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (n:num))
               ((real_of_num:num->real)((SUC:num->num) (4 + (d:num))))))
              ((real_mul:real->real->real) (s:real)
              ((t:num->real) (4 + (d:num)))))))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_of_num:num->real)((SUC:num->num) (4 + (d:num)))))
              ==> (!(k:num).
                       (k:num) < 4 + (d:num)
                       ==> (real_le:real->real->bool)
                           ((real_mul:real->real->real)
                            ((real_of_num:num->real)2)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real)
                            ((real_mul:real->real->real)
                             ((t:num->real) ((SUC:num->num) (k:num)))
                            ((real_mul:real->real->real)
                             ((real_pow:real->num->real)
                              ((real_of_num:num->real)2)
                             (n:num))
                            ((real_of_num:num->real)((SUC:num->num)
                                                    (k:num)))))
                           ((real_mul:real->real->real) (s:real)
                           ((t:num->real) (k:num))))))
                           ((real_mul:real->real->real)
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)2)
                            (n:num))
                           ((real_of_num:num->real)((SUC:num->num)
                                                   (k:num)))))
              ==> (real_le:real->real->bool)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real)
                   ((t:num->real) ((SUC:num->num) (4 + (d:num))))
                  ((real_mul:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)2)
                   (n:num))
                  ((real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   ((SUC:num->num) (4 + (d:num))))
                  ((real_of_num:num->real)((FACT:num->num)
                                          ((SUC:num->num)
                                          (4 + (d:num)))))))))
                  ((real_of_num:num->real)2) [27]
              proof
                assume (real_le:real->real->bool)
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)2)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real)
                        ((real_mul:real->real->real)
                         ((t:num->real) ((SUC:num->num) (4 + (d:num))))
                        ((real_mul:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_of_num:num->real)2)
                         (n:num))
                        ((real_of_num:num->real)((SUC:num->num)
                                                (4 + (d:num))))))
                       ((real_mul:real->real->real) (s:real)
                       ((t:num->real) (4 + (d:num)))))))
                       ((real_mul:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_of_num:num->real)2)
                        (n:num))
                       ((real_of_num:num->real)((SUC:num->num)
                                               (4 + (d:num))))) [28];
                assume !(k:num).
                           (k:num) < 4 + (d:num)
                           ==> (real_le:real->real->bool)
                               ((real_mul:real->real->real)
                                ((real_of_num:num->real)2)
                               ((real_abs:real->real)
                               ((real_sub:real->real->real)
                                ((real_mul:real->real->real)
                                 ((t:num->real)
                                 ((SUC:num->num) (k:num)))
                                ((real_mul:real->real->real)
                                 ((real_pow:real->num->real)
                                  ((real_of_num:num->real)2)
                                 (n:num))
                                ((real_of_num:num->real)((SUC:num->num)
                                                        (k:num)))))
                               ((real_mul:real->real->real) (s:real)
                               ((t:num->real) (k:num))))))
                               ((real_mul:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_of_num:num->real)2)
                                (n:num))
                               ((real_of_num:num->real)((SUC:num->num)
                                                       (k:num)))) [29];
                (real_le:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real) (s:real)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (n:num))
                (x:real))))
                ((real_of_num:num->real)1) [30]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_IMP_LE),6,8,10,26,29,28,8;
                (real_le:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((t:num->real) (4 + (d:num)))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (n:num))
                ((real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real) (4 + (d:num)))
                ((real_of_num:num->real)((FACT:num->num) (4 + (d:num))))))))
                ((real_of_num:num->real)2) [31]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),6,8,10,26,29,28,29;
                (real_le:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real) (s:real)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (n:num))
                (x:real))))
                ((real_of_num:num->real)1) /\
                (real_le:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((t:num->real) (4 + (d:num)))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (n:num))
                ((real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real) (4 + (d:num)))
                ((real_of_num:num->real)((FACT:num->num) (4 + (d:num))))))))
                ((real_of_num:num->real)2) [32]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,8,10,26,29,28,30,31;
                (real_le:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real) (s:real)
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (n:num))
                (x:real))))
                ((real_of_num:num->real)1) /\
                (real_le:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((t:num->real) (4 + (d:num)))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (n:num))
                ((real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real) (4 + (d:num)))
                ((real_of_num:num->real)((FACT:num->num) (4 + (d:num))))))))
                ((real_of_num:num->real)2) /\
                (real_le:real->real->bool)
                ((real_mul:real->real->real) ((real_of_num:num->real)2)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((real_mul:real->real->real)
                  ((t:num->real) ((SUC:num->num) (4 + (d:num))))
                 ((real_mul:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)2)
                  (n:num))
                 ((real_of_num:num->real)((SUC:num->num) (4 + (d:num))))))
                ((real_mul:real->real->real) (s:real)
                ((t:num->real) (4 + (d:num)))))))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (n:num))
                ((real_of_num:num->real)((SUC:num->num) (4 + (d:num))))) [33]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,8,10,26,29,28,32;
                ?(t':real).
                    (real_le:real->real->bool)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (s:real)
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)2)
                     (n:num))
                    (x:real))))
                    ((real_of_num:num->real)1) /\
                    (real_le:real->real->bool)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (t':real)
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)2)
                     (n:num))
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (4 + (d:num)))
                    ((real_of_num:num->real)((FACT:num->num)
                                            (4 + (d:num))))))))
                    ((real_of_num:num->real)2) /\
                    (real_le:real->real->bool)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)2)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((t:num->real) ((SUC:num->num) (4 + (d:num))))
                     ((real_mul:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)2)
                      (n:num))
                     ((real_of_num:num->real)((SUC:num->num)
                                             (4 + (d:num))))))
                    ((real_mul:real->real->real) (s:real) (t':real)))))
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)2)
                     (n:num))
                    ((real_of_num:num->real)((SUC:num->num)
                                            (4 + (d:num))))) [34]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "t(4 + d):real")),6,8,10,26,29,28,33;
                ?(s:real) (t':real).
                    (real_le:real->real->bool)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (s:real)
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)2)
                     (n:num))
                    (x:real))))
                    ((real_of_num:num->real)1) /\
                    (real_le:real->real->bool)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (t':real)
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)2)
                     (n:num))
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (4 + (d:num)))
                    ((real_of_num:num->real)((FACT:num->num)
                                            (4 + (d:num))))))))
                    ((real_of_num:num->real)2) /\
                    (real_le:real->real->bool)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)2)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((t:num->real) ((SUC:num->num) (4 + (d:num))))
                     ((real_mul:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)2)
                      (n:num))
                     ((real_of_num:num->real)((SUC:num->num)
                                             (4 + (d:num))))))
                    ((real_mul:real->real->real) (s:real) (t':real)))))
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)2)
                     (n:num))
                    ((real_of_num:num->real)((SUC:num->num)
                                            (4 + (d:num))))) [35]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "s:real")),6,8,10,26,29,28,34;
                ?(s:real) (t':real).
                    (real_le:real->real->bool)
                    ((real_abs:real->real) (x:real))
                    ((real_of_num:num->real)1) /\
                    (real_le:real->real->bool)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (s:real)
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)2)
                     (n:num))
                    (x:real))))
                    ((real_of_num:num->real)1) /\
                    (real_le:real->real->bool)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (t':real)
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)2)
                     (n:num))
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (4 + (d:num)))
                    ((real_of_num:num->real)((FACT:num->num)
                                            (4 + (d:num))))))))
                    ((real_of_num:num->real)2) /\
                    (real_le:real->real->bool)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)2)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real)
                     ((real_mul:real->real->real)
                      ((t:num->real) ((SUC:num->num) (4 + (d:num))))
                     ((real_mul:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)2)
                      (n:num))
                     ((real_of_num:num->real)((SUC:num->num)
                                             (4 + (d:num))))))
                    ((real_mul:real->real->real) (s:real) (t':real)))))
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)2)
                     (n:num))
                    ((real_of_num:num->real)((SUC:num->num)
                                            (4 + (d:num))))) [36]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,8,10,26,29,28,35;
                (real_le:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((t:num->real) ((SUC:num->num) (4 + (d:num))))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (n:num))
                ((real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real)
                 ((SUC:num->num) (4 + (d:num))))
                ((real_of_num:num->real)((FACT:num->num)
                                        ((SUC:num->num) (4 + (d:num)))))))))
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)2)
                  ((real_of_num:num->real)((SUC:num->num)
                                          (4 + (d:num)))))
                 ((real_of_num:num->real)2))
                ((real_add:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)((FACT:num->num)
                                         ((SUC:num->num) (4 + (d:num))))))
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)2)))) [37]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (GEN_ALL STEP_EXP)),6,8,10,26,29,28,36;
                !(d':num).
                    (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_of_num:num->real)(d':num))
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_of_num:num->real)5) /\
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)5)
                        ((real_add:real->real->real)
                         ((real_add:real->real->real)
                          ((real_of_num:num->real)4)
                         ((real_of_num:num->real)(d:num)))
                        ((real_of_num:num->real)1)) [38]
                proof
                  let d' be num;
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),6,8,10,26,29,28;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_of_num:num->real)5) /\
                (real_le:real->real->bool) ((real_of_num:num->real)5)
                ((real_add:real->real->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)4)
                 ((real_of_num:num->real)(d:num)))
                ((real_of_num:num->real)1)) [39]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "d':num") REAL_POS)),6,8,10,26,29,28,38;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_of_num:num->real)5) /\
                (real_le:real->real->bool) ((real_of_num:num->real)5)
                ((real_of_num:num->real)((SUC:num->num) (4 + (d:num)))) [40]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD1; GSYM REAL_OF_NUM_ADD]),6,8,10,26,29,28,39;
                (real_le:real->real->bool)
                ((real_inv:real->real)
                ((real_of_num:num->real)((SUC:num->num) (4 + (d:num)))))
                ((real_inv:real->real) ((real_of_num:num->real)5)) [41]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),6,8,10,26,29,28,40;
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((real_of_num:num->real)4) /\
                (real_le:real->real->bool)
                ((real_inv:real->real)
                ((real_of_num:num->real)((SUC:num->num) (4 + (d:num)))))
                ((real_inv:real->real) ((real_of_num:num->real)5)) [42]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "&0 <= &4")]),6,8,10,26,29,28,41;
                (real_le:real->real->bool)
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((real_inv:real->real)
                ((real_of_num:num->real)((SUC:num->num) (4 + (d:num))))))
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((real_inv:real->real) ((real_of_num:num->real)5))) [43]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),6,8,10,26,29,28,42;
                (real_le:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)2)
                 ((real_of_num:num->real)2))
                ((real_inv:real->real)
                ((real_of_num:num->real)((SUC:num->num) (4 + (d:num))))))
                ((real_mul:real->real->real) ((real_of_num:num->real)4)
                ((real_inv:real->real) ((real_of_num:num->real)5))) [44]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "&2 * &2 = &4")]),6,8,10,26,29,28,43;
                (real_le:real->real->bool)
                ((real_mul:real->real->real) ((real_of_num:num->real)2)
                ((real_div:real->real->real) ((real_of_num:num->real)2)
                ((real_of_num:num->real)((SUC:num->num) (4 + (d:num))))))
                ((real_div:real->real->real) ((real_of_num:num->real)4)
                ((real_of_num:num->real)5)) [45]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; REAL_MUL_ASSOC]),6,8,10,26,29,28,44;
                (real_le:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)2)
                 ((real_of_num:num->real)((SUC:num->num) (4 + (d:num)))))
                ((real_of_num:num->real)2))
                ((real_div:real->real->real) ((real_of_num:num->real)4)
                ((real_of_num:num->real)5)) [46]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),6,8,10,26,29,28,45;
                5 <= (SUC:num->num) (4 + (d:num)) [47]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [num_CONV (parse_term "5"); LE_SUC; LE_ADD]),6,8,10,26,29,28;
                (FACT:num->num) 5 <=
                (FACT:num->num) ((SUC:num->num) (4 + (d:num))) [48]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FACT_MONO),6,8,10,26,29,28,47;
                (real_le:real->real->bool)
                ((real_of_num:num->real)((FACT:num->num) 5))
                ((real_of_num:num->real)((FACT:num->num)
                                        ((SUC:num->num) (4 + (d:num))))) [49]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_LE]),6,8,10,26,29,28,48;
                (real_le:real->real->bool) ((real_of_num:num->real)120)
                ((real_of_num:num->real)((FACT:num->num)
                                        ((SUC:num->num) (4 + (d:num))))) [50]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SUBST1_TAC (SYM (NUM_FACT_CONV (parse_term "FACT 5")))),6,8,10,26,29,28,49;
                (T:bool) /\
                (real_le:real->real->bool) ((real_of_num:num->real)120)
                ((real_of_num:num->real)((FACT:num->num)
                                        ((SUC:num->num) (4 + (d:num))))) [51]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),6,8,10,26,29,28,50;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_of_num:num->real)120) /\
                (real_le:real->real->bool) ((real_of_num:num->real)120)
                ((real_of_num:num->real)((FACT:num->num)
                                        ((SUC:num->num) (4 + (d:num))))) [52]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (CONV_TAC (LAND_CONV ((o) EQT_INTRO REAL_ARITH))),6,8,10,26,29,28,51;
                (real_le:real->real->bool)
                ((real_inv:real->real)
                ((real_of_num:num->real)((FACT:num->num)
                                        ((SUC:num->num) (4 + (d:num))))))
                ((real_inv:real->real) ((real_of_num:num->real)120)) [53]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),6,8,10,26,29,28,52;
                (real_le:real->real->bool)
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)((FACT:num->num)
                                        ((SUC:num->num) (4 + (d:num))))))
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)120)) [54]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; REAL_MUL_LID]),6,8,10,26,29,28,53;
                (real_le:real->real->bool)
                ((real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)2)
                 ((real_of_num:num->real)((SUC:num->num) (4 + (d:num)))))
                ((real_of_num:num->real)2))
                ((real_div:real->real->real) ((real_of_num:num->real)4)
                ((real_of_num:num->real)5)) /\
                (real_le:real->real->bool)
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)((FACT:num->num)
                                        ((SUC:num->num) (4 + (d:num))))))
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)120)) [55]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,8,10,26,29,28,46,54;
                (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)2)
                  ((real_of_num:num->real)((SUC:num->num)
                                          (4 + (d:num)))))
                 ((real_of_num:num->real)2))
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)((FACT:num->num)
                                        ((SUC:num->num) (4 + (d:num)))))))
                ((real_add:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)4)
                 ((real_of_num:num->real)5))
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)120))) [56]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_ADD2),6,8,10,26,29,28,55;
                (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)2)
                  ((real_of_num:num->real)((SUC:num->num)
                                          (4 + (d:num)))))
                 ((real_of_num:num->real)2))
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)((FACT:num->num)
                                        ((SUC:num->num) (4 + (d:num)))))))
                ((real_add:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)4)
                 ((real_of_num:num->real)5))
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)120))) /\
                (T:bool) [57]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),6,8,10,26,29,28,56;
                (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)2)
                  ((real_of_num:num->real)((SUC:num->num)
                                          (4 + (d:num)))))
                 ((real_of_num:num->real)2))
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)((FACT:num->num)
                                        ((SUC:num->num) (4 + (d:num)))))))
                ((real_add:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)4)
                 ((real_of_num:num->real)5))
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)120))) /\
                (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)4)
                 ((real_of_num:num->real)5))
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)120)))
                ((real_div:real->real->real) ((real_of_num:num->real)3)
                ((real_of_num:num->real)2)) [58]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (CONV_TAC (RAND_CONV REAL_RAT_REDUCE_CONV)),6,8,10,26,29,28,57;
                ?(y:real).
                    (real_le:real->real->bool)
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_div:real->real->real)
                       ((real_of_num:num->real)2)
                      ((real_of_num:num->real)((SUC:num->num)
                                              (4 + (d:num)))))
                     ((real_of_num:num->real)2))
                    ((real_div:real->real->real)
                     ((real_of_num:num->real)1)
                    ((real_of_num:num->real)((FACT:num->num)
                                            ((SUC:num->num)
                                            (4 + (d:num)))))))
                    (y:real) /\
                    (real_le:real->real->bool) (y:real)
                    ((real_div:real->real->real)
                     ((real_of_num:num->real)3)
                    ((real_of_num:num->real)2)) [59]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&4 / &5 + &1 / &120")),6,8,10,26,29,28,58;
                (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)2)
                  ((real_of_num:num->real)((SUC:num->num)
                                          (4 + (d:num)))))
                 ((real_of_num:num->real)2))
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)((FACT:num->num)
                                        ((SUC:num->num) (4 + (d:num)))))))
                ((real_div:real->real->real) ((real_of_num:num->real)3)
                ((real_of_num:num->real)2)) [60]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),6,8,10,26,29,28,59;
                (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)2)
                  ((real_of_num:num->real)((SUC:num->num)
                                          (4 + (d:num)))))
                 ((real_of_num:num->real)2))
                ((real_add:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)((FACT:num->num)
                                         ((SUC:num->num) (4 + (d:num))))))
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)2))))
                ((real_add:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)3)
                 ((real_of_num:num->real)2))
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)2))) [61]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_LE_RADD; REAL_ADD_ASSOC]),6,8,10,26,29,28,60;
                (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)2)
                  ((real_of_num:num->real)((SUC:num->num)
                                          (4 + (d:num)))))
                 ((real_of_num:num->real)2))
                ((real_add:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)((FACT:num->num)
                                         ((SUC:num->num) (4 + (d:num))))))
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)2))))
                ((real_of_num:num->real)2) [62]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV
  [SYM (REAL_RAT_REDUCE_CONV (parse_term "&3 / &2 + &1 / &2"))]),6,8,10,26,29,28,61;
                (real_le:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((t:num->real) ((SUC:num->num) (4 + (d:num))))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (n:num))
                ((real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real)
                 ((SUC:num->num) (4 + (d:num))))
                ((real_of_num:num->real)((FACT:num->num)
                                        ((SUC:num->num) (4 + (d:num)))))))))
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)2)
                  ((real_of_num:num->real)((SUC:num->num)
                                          (4 + (d:num)))))
                 ((real_of_num:num->real)2))
                ((real_add:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)((FACT:num->num)
                                         ((SUC:num->num) (4 + (d:num))))))
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)2)))) /\
                (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)2)
                  ((real_of_num:num->real)((SUC:num->num)
                                          (4 + (d:num)))))
                 ((real_of_num:num->real)2))
                ((real_add:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)((FACT:num->num)
                                         ((SUC:num->num) (4 + (d:num))))))
                ((real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)2))))
                ((real_of_num:num->real)2) [63]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,8,10,26,29,28,37,62;
                ?(y:real).
                    (real_le:real->real->bool)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real)
                     ((t:num->real) ((SUC:num->num) (4 + (d:num))))
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)2)
                     (n:num))
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     ((SUC:num->num) (4 + (d:num))))
                    ((real_of_num:num->real)((FACT:num->num)
                                            ((SUC:num->num)
                                            (4 + (d:num)))))))))
                    (y:real) /\
                    (real_le:real->real->bool) (y:real)
                    ((real_of_num:num->real)2) [64]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "&2 / &(SUC(4 + d)) * &2 +\n                &1 / &(FACT(SUC(4 + d))) + &1 / &2")),6,8,10,26,29,28,63;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),6,8,10,26,29,28,64;
              (!(k:num).
                   (k:num) < 4 + (d:num)
                   ==> (real_le:real->real->bool)
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)2)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real)
                        ((real_mul:real->real->real)
                         ((t:num->real) ((SUC:num->num) (k:num)))
                        ((real_mul:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_of_num:num->real)2)
                         (n:num))
                        ((real_of_num:num->real)((SUC:num->num)
                                                (k:num)))))
                       ((real_mul:real->real->real) (s:real)
                       ((t:num->real) (k:num))))))
                       ((real_mul:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_of_num:num->real)2)
                        (n:num))
                       ((real_of_num:num->real)((SUC:num->num) (k:num))))) /\
              (real_le:real->real->bool)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_abs:real->real)
              ((real_sub:real->real->real)
               ((real_mul:real->real->real)
                ((t:num->real) ((SUC:num->num) (4 + (d:num))))
               ((real_mul:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (n:num))
               ((real_of_num:num->real)((SUC:num->num) (4 + (d:num))))))
              ((real_mul:real->real->real) (s:real)
              ((t:num->real) (4 + (d:num)))))))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n:num))
              ((real_of_num:num->real)((SUC:num->num) (4 + (d:num)))))
              ==> (real_le:real->real->bool)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real)
                   ((t:num->real) ((SUC:num->num) (4 + (d:num))))
                  ((real_mul:real->real->real)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)2)
                   (n:num))
                  ((real_div:real->real->real)
                   ((real_pow:real->num->real) (x:real)
                   ((SUC:num->num) (4 + (d:num))))
                  ((real_of_num:num->real)((FACT:num->num)
                                          ((SUC:num->num)
                                          (4 + (d:num)))))))))
                  ((real_of_num:num->real)2) [65]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),6,8,10,26,27;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"(!k. k < (SUC m) ==> P k) <=>\\n     (!k. k < m ==> P k) /\\\\ P m\"),\n      (then_ (REWRITE_TAC [LT]) (MESON_TAC []))) in\nREWRITE_TAC [ADD_CLAUSES; lemma]"),6,8,10,26,65;
            !(d:num).
                (!(k:num).
                     (k:num) < 4 + (d:num)
                     ==> (real_le:real->real->bool)
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)2)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real)
                          ((real_mul:real->real->real)
                           ((t:num->real) ((SUC:num->num) (k:num)))
                          ((real_mul:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_of_num:num->real)2)
                           (n:num))
                          ((real_of_num:num->real)((SUC:num->num)
                                                  (k:num)))))
                         ((real_mul:real->real->real) (s:real)
                         ((t:num->real) (k:num))))))
                         ((real_mul:real->real->real)
                          ((real_pow:real->num->real)
                           ((real_of_num:num->real)2)
                          (n:num))
                         ((real_of_num:num->real)((SUC:num->num)
                                                 (k:num)))))
                ==> (real_le:real->real->bool)
                    ((real_abs:real->real)
                    ((real_sub:real->real->real)
                     ((t:num->real) (4 + (d:num)))
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)2)
                     (n:num))
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (4 + (d:num)))
                    ((real_of_num:num->real)((FACT:num->num)
                                            (4 + (d:num))))))))
                    ((real_of_num:num->real)2) [66]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (INDUCT_TAC),6,8,10,24,25;
            (!(k:num).
                 (k:num) < 4 + (d:num)
                 ==> (real_le:real->real->bool)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)2)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real)
                      ((real_mul:real->real->real)
                       ((t:num->real) ((SUC:num->num) (k:num)))
                      ((real_mul:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_of_num:num->real)2)
                       (n:num))
                      ((real_of_num:num->real)((SUC:num->num) (k:num)))))
                     ((real_mul:real->real->real) (s:real)
                     ((t:num->real) (k:num))))))
                     ((real_mul:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)2)
                      (n:num))
                     ((real_of_num:num->real)((SUC:num->num) (k:num)))))
            ==> (real_le:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((t:num->real) (4 + (d:num)))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (n:num))
                ((real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real) (4 + (d:num)))
                ((real_of_num:num->real)((FACT:num->num) (4 + (d:num))))))))
                ((real_of_num:num->real)2) [67]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC ((parse_term "d:num"), (parse_term "d:num"))),6,8,10,66;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LT_SUC]),6,8,10,67;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),6,8,9;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),6,7;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)
     (REWRITE_RULE [LE_EXISTS]))),3,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),2;
|miz}));;

let STEPS_EXP_0 = Miz3_inline.prove
 (`abs(x) <= &1 /\
   abs(s - &2 pow n * x) < &1 /\
   (t(0) = &2 pow n) /\
   (!k. SUC k < 0 ==>
                &2 * abs(t(SUC k) * &2 pow n * &(SUC k) - s * t(k))
                <= &2 pow n * &(SUC k))
   ==> abs(sum(0,0) t -
           &2 pow n * sum(0,0) (\i. x pow i / &(FACT i))) <= &2 * &0`,
  ("@binding:Library/calc_real.ml:1079:4:STEPS_EXP_0:0", {miz|parameter s x be real;
parameter t be num->real;
parameter n be num;
abs x <= &1 /\
abs (s - &2 pow n * x) < &1 /\
t 0 = &2 pow n /\
(forall k.
     SUC k < 0
     ==> &2 * abs (t (SUC k) * &2 pow n * &(SUC k) - s * t k) <=
         &2 pow n * &(SUC k))
==> abs (sum (0,0) t - &2 pow n * sum (0,0) (\i. x pow i / &(FACT i))) <=
    &2 * &0
proof
  assume abs x <= &1 /\
  abs (s - &2 pow n * x) < &1 /\
  t 0 = &2 pow n /\
  (forall k.
       SUC k < 0
       ==> &2 * abs (t (SUC k) * &2 pow n * &(SUC k) - s * t k) <=
           &2 pow n * &(SUC k)) [hyp];
qed by (ASM_REWRITE_TAC [sum] THEN REWRITE_TAC [REAL_MUL_RZERO; REAL_ABS_0; REAL_SUB_REFL; REAL_LE_REFL]), hyp;
|miz}));;

let STEPS_EXP_1 = Miz3_inline.prove
 (`abs(x) <= &1 /\
   abs(s - &2 pow n * x) < &1 /\
   (t(0) = &2 pow n) /\
   (!k. SUC k < 1 ==>
                &2 * abs(t(SUC k) * &2 pow n * &(SUC k) - s * t(k))
                <= &2 pow n * &(SUC k))
   ==> abs(sum(0,1) t - &2 pow n * sum(0,1)(\i. x pow i / &(FACT i)))
         <= &2 * &1`,
  ("@binding:Library/calc_real.ml:1091:4:STEPS_EXP_1:0", {miz|parameter s x be real;
parameter t be num->real;
parameter n be num;
(real_le:real->real->bool) ((real_abs:real->real) (x:real))
((real_of_num:num->real)1) /\
(real_lt:real->real->bool)
((real_abs:real->real)
((real_sub:real->real->real) (s:real)
((real_mul:real->real->real)
 ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
(x:real))))
((real_of_num:num->real)1) /\
(t:num->real) 0 =
(real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) /\
(!(k:num).
     (SUC:num->num) (k:num) < 1
     ==> (real_le:real->real->bool)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((real_abs:real->real)
         ((real_sub:real->real->real)
          ((real_mul:real->real->real)
           ((t:num->real) ((SUC:num->num) (k:num)))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num))
          ((real_of_num:num->real)((SUC:num->num) (k:num)))))
         ((real_mul:real->real->real) (s:real) ((t:num->real) (k:num))))))
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         ((real_of_num:num->real)((SUC:num->num) (k:num)))))
==> (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((psum:num#num->(num->real)->real) (0,1) (t:num->real))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((psum:num#num->(num->real)->real) (0,1)
    (\(i:num).
         (real_div:real->real->real)
         ((real_pow:real->num->real) (x:real) (i:num))
         ((real_of_num:num->real)((FACT:num->num) (i:num))))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)1)) [1]
proof
  (t:num->real) 0 =
  (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)
  ==> (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (s:real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      (x:real))))
      ((real_of_num:num->real)1)
  ==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
      ((real_of_num:num->real)1)
  ==> (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((psum:num#num->(num->real)->real) (0,1) (t:num->real))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((psum:num#num->(num->real)->real) (0,1)
      (\(i:num).
           (real_div:real->real->real)
           ((real_pow:real->num->real) (x:real) (i:num))
           ((real_of_num:num->real)((FACT:num->num) (i:num))))))))
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)1)) [2]
  proof
    assume (t:num->real) 0 =
           (real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num) [3];
    assume (real_lt:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (s:real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (n:num))
           (x:real))))
           ((real_of_num:num->real)1) [4];
    assume (real_le:real->real->bool) ((real_abs:real->real) (x:real))
           ((real_of_num:num->real)1) [5];
    ((real_le:real->real->bool) ((real_abs:real->real) (x:real))
     ((real_of_num:num->real)1) /\
     (real_lt:real->real->bool)
     ((real_abs:real->real)
     ((real_sub:real->real->real) (s:real)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     (x:real))))
     ((real_of_num:num->real)1) /\
     (t:num->real) 0 =
     (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)
     ==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
         ((real_of_num:num->real)1) /\
         (real_lt:real->real->bool)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (s:real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         (x:real))))
         ((real_of_num:num->real)1) /\
         (real_le:real->real->bool)
         ((real_abs:real->real)
         ((real_sub:real->real->real) ((t:num->real) 0)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 0)
         ((real_of_num:num->real)((FACT:num->num) 0))))))
         ((real_of_num:num->real)0))
    ==> (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((t:num->real) 0)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (n:num))
        ((real_div:real->real->real)
         ((real_pow:real->num->real) (x:real) 0)
        ((real_of_num:num->real)((FACT:num->num) 0))))))
        ((real_of_num:num->real)0) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),5,4,3;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((t:num->real) 0)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) 0)
    ((real_of_num:num->real)((FACT:num->num) 0))))))
    ((real_of_num:num->real)0) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (DISCH_ALL STEP_EXP_0)),5,4,3,6;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((t:num->real) 0)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((\(i:num).
          (real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) (i:num))
          ((real_of_num:num->real)((FACT:num->num) (i:num))))
    0))))
    ((real_of_num:num->real)0) /\
    (T:bool) [8]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [])),5,4,3,7;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((t:num->real) 0)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((\(i:num).
          (real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) (i:num))
          ((real_of_num:num->real)((FACT:num->num) (i:num))))
    0))))
    ((real_of_num:num->real)0) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)1)) [9]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC (RAND_CONV REAL_RAT_REDUCE_CONV))),5,4,3,8;
    ?(y:real).
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((t:num->real) 0)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (n:num))
        ((\(i:num).
              (real_div:real->real->real)
              ((real_pow:real->num->real) (x:real) (i:num))
              ((real_of_num:num->real)((FACT:num->num) (i:num))))
        0))))
        (y:real) /\
        (real_le:real->real->bool) (y:real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_of_num:num->real)1)) [10]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "&0"))),5,4,3,9;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((t:num->real) 0)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((\(i:num).
          (real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) (i:num))
          ((real_of_num:num->real)((FACT:num->num) (i:num))))
    0))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)1)) [11]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS)),5,4,3,10;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV REAL_SUM_CONV)),5,4,3,11;
  (real_le:real->real->bool) ((real_abs:real->real) (x:real))
  ((real_of_num:num->real)1) /\
  (real_lt:real->real->bool)
  ((real_abs:real->real)
  ((real_sub:real->real->real) (s:real)
  ((real_mul:real->real->real)
   ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
  (x:real))))
  ((real_of_num:num->real)1) /\
  (t:num->real) 0 =
  (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)
  ==> (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((psum:num#num->(num->real)->real) (0,1) (t:num->real))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((psum:num#num->(num->real)->real) (0,1)
      (\(i:num).
           (real_div:real->real->real)
           ((real_pow:real->num->real) (x:real) (i:num))
           ((real_of_num:num->real)((FACT:num->num) (i:num))))))))
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)1)) [12]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
  (real_le:real->real->bool) ((real_abs:real->real) (x:real))
  ((real_of_num:num->real)1) /\
  (real_lt:real->real->bool)
  ((real_abs:real->real)
  ((real_sub:real->real->real) (s:real)
  ((real_mul:real->real->real)
   ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
  (x:real))))
  ((real_of_num:num->real)1) /\
  (t:num->real) 0 =
  (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) /\
  (T:bool)
  ==> (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((psum:num#num->(num->real)->real) (0,1) (t:num->real))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((psum:num#num->(num->real)->real) (0,1)
      (\(i:num).
           (real_div:real->real->real)
           ((real_pow:real->num->real) (x:real) (i:num))
           ((real_of_num:num->real)((FACT:num->num) (i:num))))))))
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)1)) [13]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC []),12;
qed
  by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (ONCE_DEPTH_CONV EXPAND_RANGE_CONV)),13;
|miz}));;

let STEPS_EXP_2 = Miz3_inline.prove
 (`abs(x) <= &1 /\
   abs(s - &2 pow n * x) < &1 /\
   (t(0) = &2 pow n) /\
   (!k. SUC k < 2 ==>
                &2 * abs(t(SUC k) * &2 pow n * &(SUC k) - s * t(k))
                <= &2 pow n * &(SUC k))
   ==> abs(sum(0,2) t - &2 pow n * sum(0,2) (\i. x pow i / &(FACT i)))
       <= &2 * &2`,
  ("@binding:Library/calc_real.ml:1106:4:STEPS_EXP_2:0", {miz|parameter s x be real;
parameter t be num->real;
parameter n be num;
(real_le:real->real->bool) ((real_abs:real->real) (x:real))
((real_of_num:num->real)1) /\
(real_lt:real->real->bool)
((real_abs:real->real)
((real_sub:real->real->real) (s:real)
((real_mul:real->real->real)
 ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
(x:real))))
((real_of_num:num->real)1) /\
(t:num->real) 0 =
(real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) /\
(!(k:num).
     (SUC:num->num) (k:num) < 2
     ==> (real_le:real->real->bool)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((real_abs:real->real)
         ((real_sub:real->real->real)
          ((real_mul:real->real->real)
           ((t:num->real) ((SUC:num->num) (k:num)))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num))
          ((real_of_num:num->real)((SUC:num->num) (k:num)))))
         ((real_mul:real->real->real) (s:real) ((t:num->real) (k:num))))))
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         ((real_of_num:num->real)((SUC:num->num) (k:num)))))
==> (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((psum:num#num->(num->real)->real) (0,2) (t:num->real))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((psum:num#num->(num->real)->real) (0,2)
    (\(i:num).
         (real_div:real->real->real)
         ((real_pow:real->num->real) (x:real) (i:num))
         ((real_of_num:num->real)((FACT:num->num) (i:num))))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)2)) [1]
proof
  (real_le:real->real->bool)
  ((real_mul:real->real->real) ((real_of_num:num->real)2)
  ((real_abs:real->real)
  ((real_sub:real->real->real)
   ((real_mul:real->real->real) ((t:num->real) 1)
   ((real_mul:real->real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
   ((real_of_num:num->real)1)))
  ((real_mul:real->real->real) (s:real) ((t:num->real) 0)))))
  ((real_mul:real->real->real)
   ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
  ((real_of_num:num->real)1))
  ==> (t:num->real) 0 =
      (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)
  ==> (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (s:real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      (x:real))))
      ((real_of_num:num->real)1)
  ==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
      ((real_of_num:num->real)1)
  ==> (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((psum:num#num->(num->real)->real) (0,2) (t:num->real))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((psum:num#num->(num->real)->real) (0,2)
      (\(i:num).
           (real_div:real->real->real)
           ((real_pow:real->num->real) (x:real) (i:num))
           ((real_of_num:num->real)((FACT:num->num) (i:num))))))))
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)2)) [2]
  proof
    assume (real_le:real->real->bool)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_abs:real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((t:num->real) 1)
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)2)
             (n:num))
            ((real_of_num:num->real)1)))
           ((real_mul:real->real->real) (s:real) ((t:num->real) 0)))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (n:num))
           ((real_of_num:num->real)1)) [3];
    assume (t:num->real) 0 =
           (real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num) [4];
    assume (real_lt:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (s:real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (n:num))
           (x:real))))
           ((real_of_num:num->real)1) [5];
    assume (real_le:real->real->bool) ((real_abs:real->real) (x:real))
           ((real_of_num:num->real)1) [6];
    ((real_le:real->real->bool) ((real_abs:real->real) (x:real))
     ((real_of_num:num->real)1) /\
     (real_lt:real->real->bool)
     ((real_abs:real->real)
     ((real_sub:real->real->real) (s:real)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     (x:real))))
     ((real_of_num:num->real)1) /\
     (t:num->real) 0 =
     (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)
     ==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
         ((real_of_num:num->real)1) /\
         (real_lt:real->real->bool)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (s:real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         (x:real))))
         ((real_of_num:num->real)1) /\
         (real_le:real->real->bool)
         ((real_abs:real->real)
         ((real_sub:real->real->real) ((t:num->real) 0)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 0)
         ((real_of_num:num->real)((FACT:num->num) 0))))))
         ((real_of_num:num->real)0))
    ==> (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((t:num->real) 0)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (n:num))
        ((real_div:real->real->real)
         ((real_pow:real->num->real) (x:real) 0)
        ((real_of_num:num->real)((FACT:num->num) 0))))))
        ((real_of_num:num->real)0) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((t:num->real) 0)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) 0)
    ((real_of_num:num->real)((FACT:num->num) 0))))))
    ((real_of_num:num->real)0) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (DISCH_ALL STEP_EXP_0)),6,5,4,3,7;
    ((real_le:real->real->bool)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_abs:real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real) ((t:num->real) 1)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((real_of_num:num->real)1)))
     ((real_mul:real->real->real) (s:real) ((t:num->real) 0)))))
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)1))
     ==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
         ((real_of_num:num->real)1) /\
         (real_lt:real->real->bool)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (s:real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         (x:real))))
         ((real_of_num:num->real)1) /\
         (t:num->real) 0 =
         (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)
     ==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
         ((real_of_num:num->real)1) /\
         (real_lt:real->real->bool)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (s:real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         (x:real))))
         ((real_of_num:num->real)1) /\
         (real_le:real->real->bool)
         ((real_abs:real->real)
         ((real_sub:real->real->real) ((t:num->real) 1)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 1)
         ((real_of_num:num->real)((FACT:num->num) 1))))))
         ((real_div:real->real->real) ((real_of_num:num->real)3)
         ((real_of_num:num->real)2)))
    ==> (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((t:num->real) (0 + 1))
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (n:num))
        ((real_div:real->real->real)
         ((real_pow:real->num->real) (x:real) (0 + 1))
        ((real_of_num:num->real)((FACT:num->num) (0 + 1)))))))
        ((real_div:real->real->real) ((real_of_num:num->real)3)
        ((real_of_num:num->real)2)) [9]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [ADD_CLAUSES]),6,5,4,3;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((t:num->real) (0 + 1))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) (0 + 1))
    ((real_of_num:num->real)((FACT:num->num) (0 + 1)))))))
    ((real_div:real->real->real) ((real_of_num:num->real)3)
    ((real_of_num:num->real)2)) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (DISCH_ALL STEP_EXP_1)),6,5,4,3,9;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((t:num->real) 0)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) 0)
    ((real_of_num:num->real)((FACT:num->num) 0))))))
    ((real_of_num:num->real)0) /\
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((t:num->real) (0 + 1))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) (0 + 1))
    ((real_of_num:num->real)((FACT:num->num) (0 + 1)))))))
    ((real_div:real->real->real) ((real_of_num:num->real)3)
    ((real_of_num:num->real)2)) [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,8,10;
    (real_le:real->real->bool)
    ((real_add:real->real->real)
     ((real_abs:real->real)
     ((real_sub:real->real->real) ((t:num->real) 0)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) 0)
     ((real_of_num:num->real)((FACT:num->num) 0))))))
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((t:num->real) (0 + 1))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) (0 + 1))
    ((real_of_num:num->real)((FACT:num->num) (0 + 1))))))))
    ((real_add:real->real->real) ((real_of_num:num->real)0)
    ((real_div:real->real->real) ((real_of_num:num->real)3)
    ((real_of_num:num->real)2))) [12]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_ADD2),6,5,4,3,11;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_add:real->real->real)
     ((real_sub:real->real->real) ((t:num->real) 0)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) 0)
     ((real_of_num:num->real)((FACT:num->num) 0)))))
    ((real_sub:real->real->real) ((t:num->real) (0 + 1))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) (0 + 1))
    ((real_of_num:num->real)((FACT:num->num) (0 + 1))))))))
    ((real_add:real->real->real) ((real_of_num:num->real)0)
    ((real_div:real->real->real) ((real_of_num:num->real)3)
    ((real_of_num:num->real)2))) [13]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_LE_IMP (REAL_ARITH (parse_term "abs(a + b) <= abs(a) + abs(b)")))),6,5,4,3,12;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_add:real->real->real)
     ((real_sub:real->real->real) ((t:num->real) 0)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) 0)
     ((real_of_num:num->real)((FACT:num->num) 0)))))
    ((real_sub:real->real->real) ((t:num->real) (0 + 1))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) (0 + 1))
    ((real_of_num:num->real)((FACT:num->num) (0 + 1))))))))
    ((real_add:real->real->real) ((real_of_num:num->real)0)
    ((real_div:real->real->real) ((real_of_num:num->real)3)
    ((real_of_num:num->real)2))) /\
    (T:bool) [14]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC []),6,5,4,3,13;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_add:real->real->real)
     ((real_sub:real->real->real) ((t:num->real) 0)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) 0)
     ((real_of_num:num->real)((FACT:num->num) 0)))))
    ((real_sub:real->real->real) ((t:num->real) (0 + 1))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) (0 + 1))
    ((real_of_num:num->real)((FACT:num->num) (0 + 1))))))))
    ((real_add:real->real->real) ((real_of_num:num->real)0)
    ((real_div:real->real->real) ((real_of_num:num->real)3)
    ((real_of_num:num->real)2))) /\
    (real_le:real->real->bool)
    ((real_add:real->real->real) ((real_of_num:num->real)0)
    ((real_div:real->real->real) ((real_of_num:num->real)3)
    ((real_of_num:num->real)2)))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)2)) [15]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC (RAND_CONV REAL_RAT_REDUCE_CONV)),6,5,4,3,14;
    ?(y:real).
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_add:real->real->real)
         ((real_sub:real->real->real) ((t:num->real) 0)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 0)
         ((real_of_num:num->real)((FACT:num->num) 0)))))
        ((real_sub:real->real->real) ((t:num->real) (0 + 1))
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (n:num))
        ((real_div:real->real->real)
         ((real_pow:real->num->real) (x:real) (0 + 1))
        ((real_of_num:num->real)((FACT:num->num) (0 + 1))))))))
        (y:real) /\
        (real_le:real->real->bool) (y:real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_of_num:num->real)2)) [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&0 + &3 / &2")),6,5,4,3,15;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_add:real->real->real)
     ((real_sub:real->real->real) ((t:num->real) 0)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) 0)
     ((real_of_num:num->real)((FACT:num->num) 0)))))
    ((real_sub:real->real->real) ((t:num->real) (0 + 1))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) (0 + 1))
    ((real_of_num:num->real)((FACT:num->num) (0 + 1))))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)2)) [17]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),6,5,4,3,16;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_add:real->real->real) ((t:num->real) 0)
     ((t:num->real) (0 + 1)))
    ((real_add:real->real->real)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) 0)
     ((real_of_num:num->real)((FACT:num->num) 0))))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) (0 + 1))
    ((real_of_num:num->real)((FACT:num->num) (0 + 1))))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)2)) [18]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "(a + b) - (c + d) = (a - c) + (b - d)")]),6,5,4,3,17;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_add:real->real->real) ((t:num->real) 0)
     ((t:num->real) (0 + 1)))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_add:real->real->real)
     ((\(i:num).
           (real_div:real->real->real)
           ((real_pow:real->num->real) (x:real) (i:num))
           ((real_of_num:num->real)((FACT:num->num) (i:num))))
     0)
    ((\(i:num).
          (real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) (i:num))
          ((real_of_num:num->real)((FACT:num->num) (i:num))))
    (0 + 1))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)2)) [19]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ADD_LDISTRIB])),6,5,4,3,18;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV REAL_SUM_CONV)),6,5,4,3,19;
  (real_le:real->real->bool) ((real_abs:real->real) (x:real))
  ((real_of_num:num->real)1) /\
  (real_lt:real->real->bool)
  ((real_abs:real->real)
  ((real_sub:real->real->real) (s:real)
  ((real_mul:real->real->real)
   ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
  (x:real))))
  ((real_of_num:num->real)1) /\
  (t:num->real) 0 =
  (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) /\
  (real_le:real->real->bool)
  ((real_mul:real->real->real) ((real_of_num:num->real)2)
  ((real_abs:real->real)
  ((real_sub:real->real->real)
   ((real_mul:real->real->real) ((t:num->real) 1)
   ((real_mul:real->real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
   ((real_of_num:num->real)1)))
  ((real_mul:real->real->real) (s:real) ((t:num->real) 0)))))
  ((real_mul:real->real->real)
   ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
  ((real_of_num:num->real)1))
  ==> (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((psum:num#num->(num->real)->real) (0,2) (t:num->real))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((psum:num#num->(num->real)->real) (0,2)
      (\(i:num).
           (real_div:real->real->real)
           ((real_pow:real->num->real) (x:real) (i:num))
           ((real_of_num:num->real)((FACT:num->num) (i:num))))))))
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)2)) [20]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
  (real_le:real->real->bool) ((real_abs:real->real) (x:real))
  ((real_of_num:num->real)1) /\
  (real_lt:real->real->bool)
  ((real_abs:real->real)
  ((real_sub:real->real->real) (s:real)
  ((real_mul:real->real->real)
   ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
  (x:real))))
  ((real_of_num:num->real)1) /\
  (t:num->real) 0 =
  (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) /\
  (T:bool) /\
  (real_le:real->real->bool)
  ((real_mul:real->real->real) ((real_of_num:num->real)2)
  ((real_abs:real->real)
  ((real_sub:real->real->real)
   ((real_mul:real->real->real) ((t:num->real) 1)
   ((real_mul:real->real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
   ((real_of_num:num->real)1)))
  ((real_mul:real->real->real) (s:real) ((t:num->real) 0)))))
  ((real_mul:real->real->real)
   ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
  ((real_of_num:num->real)1))
  ==> (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((psum:num#num->(num->real)->real) (0,2) (t:num->real))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((psum:num#num->(num->real)->real) (0,2)
      (\(i:num).
           (real_div:real->real->real)
           ((real_pow:real->num->real) (x:real) (i:num))
           ((real_of_num:num->real)((FACT:num->num) (i:num))))))))
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)2)) [21]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC []),20;
qed
  by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (ONCE_DEPTH_CONV EXPAND_RANGE_CONV)),21;
|miz}));;

let STEPS_EXP_3 = Miz3_inline.prove
 (`abs(x) <= &1 /\
   abs(s - &2 pow n * x) < &1 /\
   (t(0) = &2 pow n) /\
   (!k. SUC k < 3 ==>
                &2 * abs(t(SUC k) * &2 pow n * &(SUC k) - s * t(k))
                <= &2 pow n * &(SUC k))
   ==> abs(sum(0,3) t - &2 pow n * sum(0,3) (\i. x pow i / &(FACT i)))
       <= &2 * &3`,
  ("@binding:Library/calc_real.ml:1127:4:STEPS_EXP_3:0", {miz|parameter s x be real;
parameter t be num->real;
parameter n be num;
(real_le:real->real->bool) ((real_abs:real->real) (x:real))
((real_of_num:num->real)1) /\
(real_lt:real->real->bool)
((real_abs:real->real)
((real_sub:real->real->real) (s:real)
((real_mul:real->real->real)
 ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
(x:real))))
((real_of_num:num->real)1) /\
(t:num->real) 0 =
(real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) /\
(!(k:num).
     (SUC:num->num) (k:num) < 3
     ==> (real_le:real->real->bool)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((real_abs:real->real)
         ((real_sub:real->real->real)
          ((real_mul:real->real->real)
           ((t:num->real) ((SUC:num->num) (k:num)))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num))
          ((real_of_num:num->real)((SUC:num->num) (k:num)))))
         ((real_mul:real->real->real) (s:real) ((t:num->real) (k:num))))))
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         ((real_of_num:num->real)((SUC:num->num) (k:num)))))
==> (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((psum:num#num->(num->real)->real) (0,3) (t:num->real))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((psum:num#num->(num->real)->real) (0,3)
    (\(i:num).
         (real_div:real->real->real)
         ((real_pow:real->num->real) (x:real) (i:num))
         ((real_of_num:num->real)((FACT:num->num) (i:num))))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)3)) [1]
proof
  (real_le:real->real->bool)
  ((real_mul:real->real->real) ((real_of_num:num->real)2)
  ((real_abs:real->real)
  ((real_sub:real->real->real)
   ((real_mul:real->real->real) ((t:num->real) 2)
   ((real_mul:real->real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
   ((real_of_num:num->real)2)))
  ((real_mul:real->real->real) (s:real) ((t:num->real) 1)))))
  ((real_mul:real->real->real)
   ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
  ((real_of_num:num->real)2))
  ==> (real_le:real->real->bool)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((t:num->real) 1)
       ((real_mul:real->real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
       ((real_of_num:num->real)1)))
      ((real_mul:real->real->real) (s:real) ((t:num->real) 0)))))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((real_of_num:num->real)1))
  ==> (t:num->real) 0 =
      (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)
  ==> (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (s:real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      (x:real))))
      ((real_of_num:num->real)1)
  ==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
      ((real_of_num:num->real)1)
  ==> (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((psum:num#num->(num->real)->real) (0,3) (t:num->real))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((psum:num#num->(num->real)->real) (0,3)
      (\(i:num).
           (real_div:real->real->real)
           ((real_pow:real->num->real) (x:real) (i:num))
           ((real_of_num:num->real)((FACT:num->num) (i:num))))))))
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)3)) [2]
  proof
    assume (real_le:real->real->bool)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_abs:real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((t:num->real) 2)
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)2)
             (n:num))
            ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) (s:real) ((t:num->real) 1)))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (n:num))
           ((real_of_num:num->real)2)) [3];
    assume (real_le:real->real->bool)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_abs:real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((t:num->real) 1)
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)2)
             (n:num))
            ((real_of_num:num->real)1)))
           ((real_mul:real->real->real) (s:real) ((t:num->real) 0)))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (n:num))
           ((real_of_num:num->real)1)) [4];
    assume (t:num->real) 0 =
           (real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num) [5];
    assume (real_lt:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (s:real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (n:num))
           (x:real))))
           ((real_of_num:num->real)1) [6];
    assume (real_le:real->real->bool) ((real_abs:real->real) (x:real))
           ((real_of_num:num->real)1) [7];
    ((real_le:real->real->bool) ((real_abs:real->real) (x:real))
     ((real_of_num:num->real)1) /\
     (real_lt:real->real->bool)
     ((real_abs:real->real)
     ((real_sub:real->real->real) (s:real)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     (x:real))))
     ((real_of_num:num->real)1) /\
     (t:num->real) 0 =
     (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)
     ==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
         ((real_of_num:num->real)1) /\
         (real_lt:real->real->bool)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (s:real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         (x:real))))
         ((real_of_num:num->real)1) /\
         (real_le:real->real->bool)
         ((real_abs:real->real)
         ((real_sub:real->real->real) ((t:num->real) 0)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 0)
         ((real_of_num:num->real)((FACT:num->num) 0))))))
         ((real_of_num:num->real)0))
    ==> (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((t:num->real) 0)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (n:num))
        ((real_div:real->real->real)
         ((real_pow:real->num->real) (x:real) 0)
        ((real_of_num:num->real)((FACT:num->num) 0))))))
        ((real_of_num:num->real)0) [8]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,5,4,3;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((t:num->real) 0)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) 0)
    ((real_of_num:num->real)((FACT:num->num) 0))))))
    ((real_of_num:num->real)0) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC (DISCH_ALL STEP_EXP_0)),7,6,5,4,3,8;
    ((real_le:real->real->bool)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_abs:real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real) ((t:num->real) 1)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((real_of_num:num->real)1)))
     ((real_mul:real->real->real) (s:real) ((t:num->real) 0)))))
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)1))
     ==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
         ((real_of_num:num->real)1) /\
         (real_lt:real->real->bool)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (s:real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         (x:real))))
         ((real_of_num:num->real)1) /\
         (t:num->real) 0 =
         (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)
     ==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
         ((real_of_num:num->real)1) /\
         (real_lt:real->real->bool)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (s:real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         (x:real))))
         ((real_of_num:num->real)1) /\
         (real_le:real->real->bool)
         ((real_abs:real->real)
         ((real_sub:real->real->real) ((t:num->real) 1)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 1)
         ((real_of_num:num->real)((FACT:num->num) 1))))))
         ((real_div:real->real->real) ((real_of_num:num->real)3)
         ((real_of_num:num->real)2)))
    ==> (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((t:num->real) (0 + 1))
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (n:num))
        ((real_div:real->real->real)
         ((real_pow:real->num->real) (x:real) (0 + 1))
        ((real_of_num:num->real)((FACT:num->num) (0 + 1)))))))
        ((real_div:real->real->real) ((real_of_num:num->real)3)
        ((real_of_num:num->real)2)) [10]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ADD_CLAUSES]),7,6,5,4,3;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((t:num->real) (0 + 1))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) (0 + 1))
    ((real_of_num:num->real)((FACT:num->num) (0 + 1)))))))
    ((real_div:real->real->real) ((real_of_num:num->real)3)
    ((real_of_num:num->real)2)) [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC (DISCH_ALL STEP_EXP_1)),7,6,5,4,3,10;
    ((real_le:real->real->bool)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_abs:real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real) ((t:num->real) 1)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((real_of_num:num->real)1)))
     ((real_mul:real->real->real) (s:real) ((t:num->real) 0)))))
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)1))
     ==> (real_le:real->real->bool)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((real_abs:real->real)
         ((real_sub:real->real->real)
          ((real_mul:real->real->real) ((t:num->real) 2)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num))
          ((real_of_num:num->real)2)))
         ((real_mul:real->real->real) (s:real) ((t:num->real) 1)))))
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         ((real_of_num:num->real)2))
     ==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
         ((real_of_num:num->real)1) /\
         (real_lt:real->real->bool)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (s:real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         (x:real))))
         ((real_of_num:num->real)1) /\
         (t:num->real) 0 =
         (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)
     ==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
         ((real_of_num:num->real)1) /\
         (real_lt:real->real->bool)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (s:real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         (x:real))))
         ((real_of_num:num->real)1) /\
         (real_le:real->real->bool)
         ((real_abs:real->real)
         ((real_sub:real->real->real) ((t:num->real) 2)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 2)
         ((real_of_num:num->real)((FACT:num->num) 2))))))
         ((real_div:real->real->real) ((real_of_num:num->real)5)
         ((real_of_num:num->real)2)))
    ==> (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((t:num->real) (0 + 2))
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (n:num))
        ((real_div:real->real->real)
         ((real_pow:real->num->real) (x:real) (0 + 2))
        ((real_of_num:num->real)((FACT:num->num) (0 + 2)))))))
        ((real_div:real->real->real) ((real_of_num:num->real)5)
        ((real_of_num:num->real)2)) [12]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ADD_CLAUSES]),7,6,5,4,3;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((t:num->real) (0 + 2))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) (0 + 2))
    ((real_of_num:num->real)((FACT:num->num) (0 + 2)))))))
    ((real_div:real->real->real) ((real_of_num:num->real)5)
    ((real_of_num:num->real)2)) [13]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC (DISCH_ALL STEP_EXP_2)),7,6,5,4,3,12;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_add:real->real->real)
     ((real_sub:real->real->real) ((t:num->real) 0)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) 0)
     ((real_of_num:num->real)((FACT:num->num) 0)))))
    ((real_add:real->real->real)
     ((real_sub:real->real->real) ((t:num->real) (0 + 1))
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) (0 + 1))
     ((real_of_num:num->real)((FACT:num->num) (0 + 1))))))
    ((real_sub:real->real->real) ((t:num->real) (0 + 2))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) (0 + 2))
    ((real_of_num:num->real)((FACT:num->num) (0 + 2)))))))))
    ((real_add:real->real->real) ((real_of_num:num->real)0)
    ((real_add:real->real->real)
     ((real_div:real->real->real) ((real_of_num:num->real)3)
     ((real_of_num:num->real)2))
    ((real_div:real->real->real) ((real_of_num:num->real)5)
    ((real_of_num:num->real)2)))) [14] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 3 (REPEAT
  (then_
     (then_
        (MATCH_MP_TAC
           (REAL_LE_IMP
              (REAL_ARITH (parse_term "abs(a + b) <= abs(a) + abs(b)"))))
        (MATCH_MP_TAC REAL_LE_ADD2)) CONJ_TAC)),7,6,5,4,3,9,11,13;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_add:real->real->real)
     ((real_sub:real->real->real) ((t:num->real) 0)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) 0)
     ((real_of_num:num->real)((FACT:num->num) 0)))))
    ((real_add:real->real->real)
     ((real_sub:real->real->real) ((t:num->real) (0 + 1))
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) (0 + 1))
     ((real_of_num:num->real)((FACT:num->num) (0 + 1))))))
    ((real_sub:real->real->real) ((t:num->real) (0 + 2))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) (0 + 2))
    ((real_of_num:num->real)((FACT:num->num) (0 + 2)))))))))
    ((real_add:real->real->real) ((real_of_num:num->real)0)
    ((real_add:real->real->real)
     ((real_div:real->real->real) ((real_of_num:num->real)3)
     ((real_of_num:num->real)2))
    ((real_div:real->real->real) ((real_of_num:num->real)5)
    ((real_of_num:num->real)2)))) /\
    (T:bool) [15]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC []),7,6,5,4,3,14;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_add:real->real->real)
     ((real_sub:real->real->real) ((t:num->real) 0)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) 0)
     ((real_of_num:num->real)((FACT:num->num) 0)))))
    ((real_add:real->real->real)
     ((real_sub:real->real->real) ((t:num->real) (0 + 1))
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) (0 + 1))
     ((real_of_num:num->real)((FACT:num->num) (0 + 1))))))
    ((real_sub:real->real->real) ((t:num->real) (0 + 2))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) (0 + 2))
    ((real_of_num:num->real)((FACT:num->num) (0 + 2)))))))))
    ((real_add:real->real->real) ((real_of_num:num->real)0)
    ((real_add:real->real->real)
     ((real_div:real->real->real) ((real_of_num:num->real)3)
     ((real_of_num:num->real)2))
    ((real_div:real->real->real) ((real_of_num:num->real)5)
    ((real_of_num:num->real)2)))) /\
    (real_le:real->real->bool)
    ((real_add:real->real->real) ((real_of_num:num->real)0)
    ((real_add:real->real->real)
     ((real_div:real->real->real) ((real_of_num:num->real)3)
     ((real_of_num:num->real)2))
    ((real_div:real->real->real) ((real_of_num:num->real)5)
    ((real_of_num:num->real)2))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)3)) [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (CONV_TAC (RAND_CONV REAL_RAT_REDUCE_CONV)),7,6,5,4,3,15;
    ?(y:real).
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_add:real->real->real)
         ((real_sub:real->real->real) ((t:num->real) 0)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 0)
         ((real_of_num:num->real)((FACT:num->num) 0)))))
        ((real_add:real->real->real)
         ((real_sub:real->real->real) ((t:num->real) (0 + 1))
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) (0 + 1))
         ((real_of_num:num->real)((FACT:num->num) (0 + 1))))))
        ((real_sub:real->real->real) ((t:num->real) (0 + 2))
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (n:num))
        ((real_div:real->real->real)
         ((real_pow:real->num->real) (x:real) (0 + 2))
        ((real_of_num:num->real)((FACT:num->num) (0 + 2)))))))))
        (y:real) /\
        (real_le:real->real->bool) (y:real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_of_num:num->real)3)) [17]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&0 + &3 / &2 + &5 / &2")),7,6,5,4,3,16;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_add:real->real->real)
     ((real_sub:real->real->real) ((t:num->real) 0)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) 0)
     ((real_of_num:num->real)((FACT:num->num) 0)))))
    ((real_add:real->real->real)
     ((real_sub:real->real->real) ((t:num->real) (0 + 1))
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) (0 + 1))
     ((real_of_num:num->real)((FACT:num->num) (0 + 1))))))
    ((real_sub:real->real->real) ((t:num->real) (0 + 2))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) (0 + 2))
    ((real_of_num:num->real)((FACT:num->num) (0 + 2)))))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)3)) [18]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),7,6,5,4,3,17;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_add:real->real->real)
     ((real_add:real->real->real)
      ((real_sub:real->real->real) ((t:num->real) 0)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((real_div:real->real->real)
       ((real_pow:real->num->real) (x:real) 0)
      ((real_of_num:num->real)((FACT:num->num) 0)))))
     ((real_sub:real->real->real) ((t:num->real) (0 + 1))
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) (0 + 1))
     ((real_of_num:num->real)((FACT:num->num) (0 + 1)))))))
    ((real_sub:real->real->real) ((t:num->real) (0 + 2))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) (0 + 2))
    ((real_of_num:num->real)((FACT:num->num) (0 + 2))))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)3)) [19]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_ADD_ASSOC]),7,6,5,4,3,18;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_add:real->real->real)
      ((real_add:real->real->real) ((t:num->real) 0)
      ((t:num->real) (0 + 1)))
     ((t:num->real) (0 + 2)))
    ((real_add:real->real->real)
     ((real_add:real->real->real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((real_div:real->real->real)
       ((real_pow:real->num->real) (x:real) 0)
      ((real_of_num:num->real)((FACT:num->num) 0))))
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) (0 + 1))
     ((real_of_num:num->real)((FACT:num->num) (0 + 1))))))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) (0 + 2))
    ((real_of_num:num->real)((FACT:num->num) (0 + 2))))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)3)) [20]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "(a + b) - (c + d) = (a - c) + (b - d)")]),7,6,5,4,3,19;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_add:real->real->real)
      ((real_add:real->real->real) ((t:num->real) 0)
      ((t:num->real) (0 + 1)))
     ((t:num->real) (0 + 2)))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_add:real->real->real)
     ((real_add:real->real->real)
      ((\(i:num).
            (real_div:real->real->real)
            ((real_pow:real->num->real) (x:real) (i:num))
            ((real_of_num:num->real)((FACT:num->num) (i:num))))
      0)
     ((\(i:num).
           (real_div:real->real->real)
           ((real_pow:real->num->real) (x:real) (i:num))
           ((real_of_num:num->real)((FACT:num->num) (i:num))))
     (0 + 1)))
    ((\(i:num).
          (real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) (i:num))
          ((real_of_num:num->real)((FACT:num->num) (i:num))))
    (0 + 2))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)3)) [21]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ADD_LDISTRIB])),7,6,5,4,3,20;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV REAL_SUM_CONV)),7,6,5,4,3,21;
  (real_le:real->real->bool) ((real_abs:real->real) (x:real))
  ((real_of_num:num->real)1) /\
  (real_lt:real->real->bool)
  ((real_abs:real->real)
  ((real_sub:real->real->real) (s:real)
  ((real_mul:real->real->real)
   ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
  (x:real))))
  ((real_of_num:num->real)1) /\
  (t:num->real) 0 =
  (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) /\
  (real_le:real->real->bool)
  ((real_mul:real->real->real) ((real_of_num:num->real)2)
  ((real_abs:real->real)
  ((real_sub:real->real->real)
   ((real_mul:real->real->real) ((t:num->real) 1)
   ((real_mul:real->real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
   ((real_of_num:num->real)1)))
  ((real_mul:real->real->real) (s:real) ((t:num->real) 0)))))
  ((real_mul:real->real->real)
   ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
  ((real_of_num:num->real)1)) /\
  (real_le:real->real->bool)
  ((real_mul:real->real->real) ((real_of_num:num->real)2)
  ((real_abs:real->real)
  ((real_sub:real->real->real)
   ((real_mul:real->real->real) ((t:num->real) 2)
   ((real_mul:real->real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
   ((real_of_num:num->real)2)))
  ((real_mul:real->real->real) (s:real) ((t:num->real) 1)))))
  ((real_mul:real->real->real)
   ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
  ((real_of_num:num->real)2))
  ==> (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((psum:num#num->(num->real)->real) (0,3) (t:num->real))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((psum:num#num->(num->real)->real) (0,3)
      (\(i:num).
           (real_div:real->real->real)
           ((real_pow:real->num->real) (x:real) (i:num))
           ((real_of_num:num->real)((FACT:num->num) (i:num))))))))
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)3)) [22]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
  (real_le:real->real->bool) ((real_abs:real->real) (x:real))
  ((real_of_num:num->real)1) /\
  (real_lt:real->real->bool)
  ((real_abs:real->real)
  ((real_sub:real->real->real) (s:real)
  ((real_mul:real->real->real)
   ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
  (x:real))))
  ((real_of_num:num->real)1) /\
  (t:num->real) 0 =
  (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) /\
  ((T:bool) /\
   (real_le:real->real->bool)
   ((real_mul:real->real->real) ((real_of_num:num->real)2)
   ((real_abs:real->real)
   ((real_sub:real->real->real)
    ((real_mul:real->real->real) ((t:num->real) 1)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_of_num:num->real)1)))
   ((real_mul:real->real->real) (s:real) ((t:num->real) 0)))))
   ((real_mul:real->real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
   ((real_of_num:num->real)1))) /\
  (real_le:real->real->bool)
  ((real_mul:real->real->real) ((real_of_num:num->real)2)
  ((real_abs:real->real)
  ((real_sub:real->real->real)
   ((real_mul:real->real->real) ((t:num->real) 2)
   ((real_mul:real->real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
   ((real_of_num:num->real)2)))
  ((real_mul:real->real->real) (s:real) ((t:num->real) 1)))))
  ((real_mul:real->real->real)
   ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
  ((real_of_num:num->real)2))
  ==> (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((psum:num#num->(num->real)->real) (0,3) (t:num->real))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((psum:num#num->(num->real)->real) (0,3)
      (\(i:num).
           (real_div:real->real->real)
           ((real_pow:real->num->real) (x:real) (i:num))
           ((real_of_num:num->real)((FACT:num->num) (i:num))))))))
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)3)) [23]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC []),22;
qed
  by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (ONCE_DEPTH_CONV EXPAND_RANGE_CONV)),23;
|miz}));;

let STEPS_EXP_4 = Miz3_inline.prove
 (`abs(x) <= &1 /\
   abs(s - &2 pow n * x) < &1 /\
   (t(0) = &2 pow n) /\
   (!k. SUC k < 4 ==>
                &2 * abs(t(SUC k) * &2 pow n * &(SUC k) - s * t(k))
                <= &2 pow n * &(SUC k))
   ==> abs(sum(0,4) t - &2 pow n * sum(0,4) (\i. x pow i / &(FACT i)))
       <= &2 * &4`,
  ("@binding:Library/calc_real.ml:1151:4:STEPS_EXP_4:0", {miz|parameter s x be real;
parameter t be num->real;
parameter n be num;
(real_le:real->real->bool) ((real_abs:real->real) (x:real))
((real_of_num:num->real)1) /\
(real_lt:real->real->bool)
((real_abs:real->real)
((real_sub:real->real->real) (s:real)
((real_mul:real->real->real)
 ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
(x:real))))
((real_of_num:num->real)1) /\
(t:num->real) 0 =
(real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) /\
(!(k:num).
     (SUC:num->num) (k:num) < 4
     ==> (real_le:real->real->bool)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((real_abs:real->real)
         ((real_sub:real->real->real)
          ((real_mul:real->real->real)
           ((t:num->real) ((SUC:num->num) (k:num)))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num))
          ((real_of_num:num->real)((SUC:num->num) (k:num)))))
         ((real_mul:real->real->real) (s:real) ((t:num->real) (k:num))))))
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         ((real_of_num:num->real)((SUC:num->num) (k:num)))))
==> (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((psum:num#num->(num->real)->real) (0,4) (t:num->real))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((psum:num#num->(num->real)->real) (0,4)
    (\(i:num).
         (real_div:real->real->real)
         ((real_pow:real->num->real) (x:real) (i:num))
         ((real_of_num:num->real)((FACT:num->num) (i:num))))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)4)) [1]
proof
  (real_le:real->real->bool)
  ((real_mul:real->real->real) ((real_of_num:num->real)2)
  ((real_abs:real->real)
  ((real_sub:real->real->real)
   ((real_mul:real->real->real) ((t:num->real) 3)
   ((real_mul:real->real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
   ((real_of_num:num->real)3)))
  ((real_mul:real->real->real) (s:real) ((t:num->real) 2)))))
  ((real_mul:real->real->real)
   ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
  ((real_of_num:num->real)3))
  ==> (real_le:real->real->bool)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((t:num->real) 2)
       ((real_mul:real->real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
       ((real_of_num:num->real)2)))
      ((real_mul:real->real->real) (s:real) ((t:num->real) 1)))))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((real_of_num:num->real)2))
  ==> (real_le:real->real->bool)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((real_mul:real->real->real) ((t:num->real) 1)
       ((real_mul:real->real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
       ((real_of_num:num->real)1)))
      ((real_mul:real->real->real) (s:real) ((t:num->real) 0)))))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((real_of_num:num->real)1))
  ==> (t:num->real) 0 =
      (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)
  ==> (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (s:real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      (x:real))))
      ((real_of_num:num->real)1)
  ==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
      ((real_of_num:num->real)1)
  ==> (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((psum:num#num->(num->real)->real) (0,4) (t:num->real))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((psum:num#num->(num->real)->real) (0,4)
      (\(i:num).
           (real_div:real->real->real)
           ((real_pow:real->num->real) (x:real) (i:num))
           ((real_of_num:num->real)((FACT:num->num) (i:num))))))))
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)4)) [2]
  proof
    assume (real_le:real->real->bool)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_abs:real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((t:num->real) 3)
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)2)
             (n:num))
            ((real_of_num:num->real)3)))
           ((real_mul:real->real->real) (s:real) ((t:num->real) 2)))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (n:num))
           ((real_of_num:num->real)3)) [3];
    assume (real_le:real->real->bool)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_abs:real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((t:num->real) 2)
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)2)
             (n:num))
            ((real_of_num:num->real)2)))
           ((real_mul:real->real->real) (s:real) ((t:num->real) 1)))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (n:num))
           ((real_of_num:num->real)2)) [4];
    assume (real_le:real->real->bool)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_abs:real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) ((t:num->real) 1)
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)2)
             (n:num))
            ((real_of_num:num->real)1)))
           ((real_mul:real->real->real) (s:real) ((t:num->real) 0)))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (n:num))
           ((real_of_num:num->real)1)) [5];
    assume (t:num->real) 0 =
           (real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num) [6];
    assume (real_lt:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (s:real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (n:num))
           (x:real))))
           ((real_of_num:num->real)1) [7];
    assume (real_le:real->real->bool) ((real_abs:real->real) (x:real))
           ((real_of_num:num->real)1) [8];
    ((real_le:real->real->bool) ((real_abs:real->real) (x:real))
     ((real_of_num:num->real)1) /\
     (real_lt:real->real->bool)
     ((real_abs:real->real)
     ((real_sub:real->real->real) (s:real)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     (x:real))))
     ((real_of_num:num->real)1) /\
     (t:num->real) 0 =
     (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)
     ==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
         ((real_of_num:num->real)1) /\
         (real_lt:real->real->bool)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (s:real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         (x:real))))
         ((real_of_num:num->real)1) /\
         (real_le:real->real->bool)
         ((real_abs:real->real)
         ((real_sub:real->real->real) ((t:num->real) 0)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 0)
         ((real_of_num:num->real)((FACT:num->num) 0))))))
         ((real_of_num:num->real)0))
    ==> (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((t:num->real) 0)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (n:num))
        ((real_div:real->real->real)
         ((real_pow:real->num->real) (x:real) 0)
        ((real_of_num:num->real)((FACT:num->num) 0))))))
        ((real_of_num:num->real)0) [9]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,6,5,4,3;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((t:num->real) 0)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) 0)
    ((real_of_num:num->real)((FACT:num->num) 0))))))
    ((real_of_num:num->real)0) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC (DISCH_ALL STEP_EXP_0)),8,7,6,5,4,3,9;
    ((real_le:real->real->bool)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_abs:real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real) ((t:num->real) 1)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((real_of_num:num->real)1)))
     ((real_mul:real->real->real) (s:real) ((t:num->real) 0)))))
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)1))
     ==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
         ((real_of_num:num->real)1) /\
         (real_lt:real->real->bool)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (s:real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         (x:real))))
         ((real_of_num:num->real)1) /\
         (t:num->real) 0 =
         (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)
     ==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
         ((real_of_num:num->real)1) /\
         (real_lt:real->real->bool)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (s:real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         (x:real))))
         ((real_of_num:num->real)1) /\
         (real_le:real->real->bool)
         ((real_abs:real->real)
         ((real_sub:real->real->real) ((t:num->real) 1)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 1)
         ((real_of_num:num->real)((FACT:num->num) 1))))))
         ((real_div:real->real->real) ((real_of_num:num->real)3)
         ((real_of_num:num->real)2)))
    ==> (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((t:num->real) (0 + 1))
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (n:num))
        ((real_div:real->real->real)
         ((real_pow:real->num->real) (x:real) (0 + 1))
        ((real_of_num:num->real)((FACT:num->num) (0 + 1)))))))
        ((real_div:real->real->real) ((real_of_num:num->real)3)
        ((real_of_num:num->real)2)) [11]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ADD_CLAUSES]),8,7,6,5,4,3;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((t:num->real) (0 + 1))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) (0 + 1))
    ((real_of_num:num->real)((FACT:num->num) (0 + 1)))))))
    ((real_div:real->real->real) ((real_of_num:num->real)3)
    ((real_of_num:num->real)2)) [12]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC (DISCH_ALL STEP_EXP_1)),8,7,6,5,4,3,11;
    ((real_le:real->real->bool)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_abs:real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real) ((t:num->real) 1)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((real_of_num:num->real)1)))
     ((real_mul:real->real->real) (s:real) ((t:num->real) 0)))))
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)1))
     ==> (real_le:real->real->bool)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((real_abs:real->real)
         ((real_sub:real->real->real)
          ((real_mul:real->real->real) ((t:num->real) 2)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num))
          ((real_of_num:num->real)2)))
         ((real_mul:real->real->real) (s:real) ((t:num->real) 1)))))
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         ((real_of_num:num->real)2))
     ==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
         ((real_of_num:num->real)1) /\
         (real_lt:real->real->bool)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (s:real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         (x:real))))
         ((real_of_num:num->real)1) /\
         (t:num->real) 0 =
         (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)
     ==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
         ((real_of_num:num->real)1) /\
         (real_lt:real->real->bool)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (s:real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         (x:real))))
         ((real_of_num:num->real)1) /\
         (real_le:real->real->bool)
         ((real_abs:real->real)
         ((real_sub:real->real->real) ((t:num->real) 2)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 2)
         ((real_of_num:num->real)((FACT:num->num) 2))))))
         ((real_div:real->real->real) ((real_of_num:num->real)5)
         ((real_of_num:num->real)2)))
    ==> (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((t:num->real) (0 + 2))
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (n:num))
        ((real_div:real->real->real)
         ((real_pow:real->num->real) (x:real) (0 + 2))
        ((real_of_num:num->real)((FACT:num->num) (0 + 2)))))))
        ((real_div:real->real->real) ((real_of_num:num->real)5)
        ((real_of_num:num->real)2)) [13]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ADD_CLAUSES]),8,7,6,5,4,3;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((t:num->real) (0 + 2))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) (0 + 2))
    ((real_of_num:num->real)((FACT:num->num) (0 + 2)))))))
    ((real_div:real->real->real) ((real_of_num:num->real)5)
    ((real_of_num:num->real)2)) [14]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC (DISCH_ALL STEP_EXP_2)),8,7,6,5,4,3,13;
    ((real_le:real->real->bool)
     ((real_mul:real->real->real) ((real_of_num:num->real)2)
     ((real_abs:real->real)
     ((real_sub:real->real->real)
      ((real_mul:real->real->real) ((t:num->real) 3)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((real_of_num:num->real)3)))
     ((real_mul:real->real->real) (s:real) ((t:num->real) 2)))))
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)3))
     ==> (real_le:real->real->bool)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((real_abs:real->real)
         ((real_sub:real->real->real)
          ((real_mul:real->real->real) ((t:num->real) 1)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num))
          ((real_of_num:num->real)1)))
         ((real_mul:real->real->real) (s:real) ((t:num->real) 0)))))
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         ((real_of_num:num->real)1))
     ==> (real_le:real->real->bool)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((real_abs:real->real)
         ((real_sub:real->real->real)
          ((real_mul:real->real->real) ((t:num->real) 2)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (n:num))
          ((real_of_num:num->real)2)))
         ((real_mul:real->real->real) (s:real) ((t:num->real) 1)))))
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         ((real_of_num:num->real)2))
     ==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
         ((real_of_num:num->real)1) /\
         (real_lt:real->real->bool)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (s:real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         (x:real))))
         ((real_of_num:num->real)1) /\
         (t:num->real) 0 =
         (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)
     ==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
         ((real_of_num:num->real)1) /\
         (real_lt:real->real->bool)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (s:real)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         (x:real))))
         ((real_of_num:num->real)1) /\
         (real_le:real->real->bool)
         ((real_abs:real->real)
         ((real_sub:real->real->real) ((t:num->real) 3)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 3)
         ((real_of_num:num->real)((FACT:num->num) 3))))))
         ((real_div:real->real->real) ((real_of_num:num->real)7)
         ((real_of_num:num->real)3)))
    ==> (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((t:num->real) (0 + 3))
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (n:num))
        ((real_div:real->real->real)
         ((real_pow:real->num->real) (x:real) (0 + 3))
        ((real_of_num:num->real)((FACT:num->num) (0 + 3)))))))
        ((real_div:real->real->real) ((real_of_num:num->real)7)
        ((real_of_num:num->real)3)) [15]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ADD_CLAUSES]),8,7,6,5,4,3;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((t:num->real) (0 + 3))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) (0 + 3))
    ((real_of_num:num->real)((FACT:num->num) (0 + 3)))))))
    ((real_div:real->real->real) ((real_of_num:num->real)7)
    ((real_of_num:num->real)3)) [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC (DISCH_ALL STEP_EXP_3)),8,7,6,5,4,3,15;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_add:real->real->real)
     ((real_sub:real->real->real) ((t:num->real) 0)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) 0)
     ((real_of_num:num->real)((FACT:num->num) 0)))))
    ((real_add:real->real->real)
     ((real_sub:real->real->real) ((t:num->real) (0 + 1))
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) (0 + 1))
     ((real_of_num:num->real)((FACT:num->num) (0 + 1))))))
    ((real_add:real->real->real)
     ((real_sub:real->real->real) ((t:num->real) (0 + 2))
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) (0 + 2))
     ((real_of_num:num->real)((FACT:num->num) (0 + 2))))))
    ((real_sub:real->real->real) ((t:num->real) (0 + 3))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) (0 + 3))
    ((real_of_num:num->real)((FACT:num->num) (0 + 3))))))))))
    ((real_add:real->real->real) ((real_of_num:num->real)0)
    ((real_add:real->real->real)
     ((real_div:real->real->real) ((real_of_num:num->real)3)
     ((real_of_num:num->real)2))
    ((real_add:real->real->real)
     ((real_div:real->real->real) ((real_of_num:num->real)5)
     ((real_of_num:num->real)2))
    ((real_div:real->real->real) ((real_of_num:num->real)7)
    ((real_of_num:num->real)3))))) [17] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 4 (REPEAT
  (then_
     (then_
        (MATCH_MP_TAC
           (REAL_LE_IMP
              (REAL_ARITH (parse_term "abs(a + b) <= abs(a) + abs(b)"))))
        (MATCH_MP_TAC REAL_LE_ADD2)) CONJ_TAC)),8,7,6,5,4,3,10,12,14,16;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_add:real->real->real)
     ((real_sub:real->real->real) ((t:num->real) 0)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) 0)
     ((real_of_num:num->real)((FACT:num->num) 0)))))
    ((real_add:real->real->real)
     ((real_sub:real->real->real) ((t:num->real) (0 + 1))
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) (0 + 1))
     ((real_of_num:num->real)((FACT:num->num) (0 + 1))))))
    ((real_add:real->real->real)
     ((real_sub:real->real->real) ((t:num->real) (0 + 2))
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) (0 + 2))
     ((real_of_num:num->real)((FACT:num->num) (0 + 2))))))
    ((real_sub:real->real->real) ((t:num->real) (0 + 3))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) (0 + 3))
    ((real_of_num:num->real)((FACT:num->num) (0 + 3))))))))))
    ((real_add:real->real->real) ((real_of_num:num->real)0)
    ((real_add:real->real->real)
     ((real_div:real->real->real) ((real_of_num:num->real)3)
     ((real_of_num:num->real)2))
    ((real_add:real->real->real)
     ((real_div:real->real->real) ((real_of_num:num->real)5)
     ((real_of_num:num->real)2))
    ((real_div:real->real->real) ((real_of_num:num->real)7)
    ((real_of_num:num->real)3))))) /\
    (T:bool) [18]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),8,7,6,5,4,3,17;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_add:real->real->real)
     ((real_sub:real->real->real) ((t:num->real) 0)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) 0)
     ((real_of_num:num->real)((FACT:num->num) 0)))))
    ((real_add:real->real->real)
     ((real_sub:real->real->real) ((t:num->real) (0 + 1))
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) (0 + 1))
     ((real_of_num:num->real)((FACT:num->num) (0 + 1))))))
    ((real_add:real->real->real)
     ((real_sub:real->real->real) ((t:num->real) (0 + 2))
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) (0 + 2))
     ((real_of_num:num->real)((FACT:num->num) (0 + 2))))))
    ((real_sub:real->real->real) ((t:num->real) (0 + 3))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) (0 + 3))
    ((real_of_num:num->real)((FACT:num->num) (0 + 3))))))))))
    ((real_add:real->real->real) ((real_of_num:num->real)0)
    ((real_add:real->real->real)
     ((real_div:real->real->real) ((real_of_num:num->real)3)
     ((real_of_num:num->real)2))
    ((real_add:real->real->real)
     ((real_div:real->real->real) ((real_of_num:num->real)5)
     ((real_of_num:num->real)2))
    ((real_div:real->real->real) ((real_of_num:num->real)7)
    ((real_of_num:num->real)3))))) /\
    (real_le:real->real->bool)
    ((real_add:real->real->real) ((real_of_num:num->real)0)
    ((real_add:real->real->real)
     ((real_div:real->real->real) ((real_of_num:num->real)3)
     ((real_of_num:num->real)2))
    ((real_add:real->real->real)
     ((real_div:real->real->real) ((real_of_num:num->real)5)
     ((real_of_num:num->real)2))
    ((real_div:real->real->real) ((real_of_num:num->real)7)
    ((real_of_num:num->real)3)))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)4)) [19]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (CONV_TAC (RAND_CONV REAL_RAT_REDUCE_CONV)),8,7,6,5,4,3,18;
    ?(y:real).
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_add:real->real->real)
         ((real_sub:real->real->real) ((t:num->real) 0)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) 0)
         ((real_of_num:num->real)((FACT:num->num) 0)))))
        ((real_add:real->real->real)
         ((real_sub:real->real->real) ((t:num->real) (0 + 1))
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) (0 + 1))
         ((real_of_num:num->real)((FACT:num->num) (0 + 1))))))
        ((real_add:real->real->real)
         ((real_sub:real->real->real) ((t:num->real) (0 + 2))
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num))
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) (0 + 2))
         ((real_of_num:num->real)((FACT:num->num) (0 + 2))))))
        ((real_sub:real->real->real) ((t:num->real) (0 + 3))
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (n:num))
        ((real_div:real->real->real)
         ((real_pow:real->num->real) (x:real) (0 + 3))
        ((real_of_num:num->real)((FACT:num->num) (0 + 3))))))))))
        (y:real) /\
        (real_le:real->real->bool) (y:real)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_of_num:num->real)4)) [20]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&0 + &3 / &2 + &5 / &2 + &7 / &3")),8,7,6,5,4,3,19;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_add:real->real->real)
     ((real_sub:real->real->real) ((t:num->real) 0)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) 0)
     ((real_of_num:num->real)((FACT:num->num) 0)))))
    ((real_add:real->real->real)
     ((real_sub:real->real->real) ((t:num->real) (0 + 1))
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) (0 + 1))
     ((real_of_num:num->real)((FACT:num->num) (0 + 1))))))
    ((real_add:real->real->real)
     ((real_sub:real->real->real) ((t:num->real) (0 + 2))
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) (0 + 2))
     ((real_of_num:num->real)((FACT:num->num) (0 + 2))))))
    ((real_sub:real->real->real) ((t:num->real) (0 + 3))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) (0 + 3))
    ((real_of_num:num->real)((FACT:num->num) (0 + 3))))))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)4)) [21]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),8,7,6,5,4,3,20;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_add:real->real->real)
     ((real_add:real->real->real)
      ((real_add:real->real->real)
       ((real_sub:real->real->real) ((t:num->real) 0)
       ((real_mul:real->real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
       ((real_div:real->real->real)
        ((real_pow:real->num->real) (x:real) 0)
       ((real_of_num:num->real)((FACT:num->num) 0)))))
      ((real_sub:real->real->real) ((t:num->real) (0 + 1))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((real_div:real->real->real)
       ((real_pow:real->num->real) (x:real) (0 + 1))
      ((real_of_num:num->real)((FACT:num->num) (0 + 1)))))))
     ((real_sub:real->real->real) ((t:num->real) (0 + 2))
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) (0 + 2))
     ((real_of_num:num->real)((FACT:num->num) (0 + 2)))))))
    ((real_sub:real->real->real) ((t:num->real) (0 + 3))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) (0 + 3))
    ((real_of_num:num->real)((FACT:num->num) (0 + 3))))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)4)) [22]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_ADD_ASSOC]),8,7,6,5,4,3,21;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_add:real->real->real)
      ((real_add:real->real->real)
       ((real_add:real->real->real) ((t:num->real) 0)
       ((t:num->real) (0 + 1)))
      ((t:num->real) (0 + 2)))
     ((t:num->real) (0 + 3)))
    ((real_add:real->real->real)
     ((real_add:real->real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
       ((real_div:real->real->real)
        ((real_pow:real->num->real) (x:real) 0)
       ((real_of_num:num->real)((FACT:num->num) 0))))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((real_div:real->real->real)
       ((real_pow:real->num->real) (x:real) (0 + 1))
      ((real_of_num:num->real)((FACT:num->num) (0 + 1))))))
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_div:real->real->real)
      ((real_pow:real->num->real) (x:real) (0 + 2))
     ((real_of_num:num->real)((FACT:num->num) (0 + 2))))))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_div:real->real->real)
     ((real_pow:real->num->real) (x:real) (0 + 3))
    ((real_of_num:num->real)((FACT:num->num) (0 + 3))))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)4)) [23]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "(a + b) - (c + d) = (a - c) + (b - d)")]),8,7,6,5,4,3,22;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_add:real->real->real)
      ((real_add:real->real->real)
       ((real_add:real->real->real) ((t:num->real) 0)
       ((t:num->real) (0 + 1)))
      ((t:num->real) (0 + 2)))
     ((t:num->real) (0 + 3)))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_add:real->real->real)
     ((real_add:real->real->real)
      ((real_add:real->real->real)
       ((\(i:num).
             (real_div:real->real->real)
             ((real_pow:real->num->real) (x:real) (i:num))
             ((real_of_num:num->real)((FACT:num->num) (i:num))))
       0)
      ((\(i:num).
            (real_div:real->real->real)
            ((real_pow:real->num->real) (x:real) (i:num))
            ((real_of_num:num->real)((FACT:num->num) (i:num))))
      (0 + 1)))
     ((\(i:num).
           (real_div:real->real->real)
           ((real_pow:real->num->real) (x:real) (i:num))
           ((real_of_num:num->real)((FACT:num->num) (i:num))))
     (0 + 2)))
    ((\(i:num).
          (real_div:real->real->real)
          ((real_pow:real->num->real) (x:real) (i:num))
          ((real_of_num:num->real)((FACT:num->num) (i:num))))
    (0 + 3))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)4)) [24]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ADD_LDISTRIB])),8,7,6,5,4,3,23;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV REAL_SUM_CONV)),8,7,6,5,4,3,24;
  (real_le:real->real->bool) ((real_abs:real->real) (x:real))
  ((real_of_num:num->real)1) /\
  (real_lt:real->real->bool)
  ((real_abs:real->real)
  ((real_sub:real->real->real) (s:real)
  ((real_mul:real->real->real)
   ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
  (x:real))))
  ((real_of_num:num->real)1) /\
  (t:num->real) 0 =
  (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) /\
  ((real_le:real->real->bool)
   ((real_mul:real->real->real) ((real_of_num:num->real)2)
   ((real_abs:real->real)
   ((real_sub:real->real->real)
    ((real_mul:real->real->real) ((t:num->real) 1)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_of_num:num->real)1)))
   ((real_mul:real->real->real) (s:real) ((t:num->real) 0)))))
   ((real_mul:real->real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
   ((real_of_num:num->real)1)) /\
   (real_le:real->real->bool)
   ((real_mul:real->real->real) ((real_of_num:num->real)2)
   ((real_abs:real->real)
   ((real_sub:real->real->real)
    ((real_mul:real->real->real) ((t:num->real) 2)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_of_num:num->real)2)))
   ((real_mul:real->real->real) (s:real) ((t:num->real) 1)))))
   ((real_mul:real->real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
   ((real_of_num:num->real)2))) /\
  (real_le:real->real->bool)
  ((real_mul:real->real->real) ((real_of_num:num->real)2)
  ((real_abs:real->real)
  ((real_sub:real->real->real)
   ((real_mul:real->real->real) ((t:num->real) 3)
   ((real_mul:real->real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
   ((real_of_num:num->real)3)))
  ((real_mul:real->real->real) (s:real) ((t:num->real) 2)))))
  ((real_mul:real->real->real)
   ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
  ((real_of_num:num->real)3))
  ==> (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((psum:num#num->(num->real)->real) (0,4) (t:num->real))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((psum:num#num->(num->real)->real) (0,4)
      (\(i:num).
           (real_div:real->real->real)
           ((real_pow:real->num->real) (x:real) (i:num))
           ((real_of_num:num->real)((FACT:num->num) (i:num))))))))
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)4)) [25]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
  (real_le:real->real->bool) ((real_abs:real->real) (x:real))
  ((real_of_num:num->real)1) /\
  (real_lt:real->real->bool)
  ((real_abs:real->real)
  ((real_sub:real->real->real) (s:real)
  ((real_mul:real->real->real)
   ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
  (x:real))))
  ((real_of_num:num->real)1) /\
  (t:num->real) 0 =
  (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) /\
  (((T:bool) /\
    (real_le:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) ((t:num->real) 1)
     ((real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
     ((real_of_num:num->real)1)))
    ((real_mul:real->real->real) (s:real) ((t:num->real) 0)))))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_of_num:num->real)1))) /\
   (real_le:real->real->bool)
   ((real_mul:real->real->real) ((real_of_num:num->real)2)
   ((real_abs:real->real)
   ((real_sub:real->real->real)
    ((real_mul:real->real->real) ((t:num->real) 2)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((real_of_num:num->real)2)))
   ((real_mul:real->real->real) (s:real) ((t:num->real) 1)))))
   ((real_mul:real->real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
   ((real_of_num:num->real)2))) /\
  (real_le:real->real->bool)
  ((real_mul:real->real->real) ((real_of_num:num->real)2)
  ((real_abs:real->real)
  ((real_sub:real->real->real)
   ((real_mul:real->real->real) ((t:num->real) 3)
   ((real_mul:real->real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
   ((real_of_num:num->real)3)))
  ((real_mul:real->real->real) (s:real) ((t:num->real) 2)))))
  ((real_mul:real->real->real)
   ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
  ((real_of_num:num->real)3))
  ==> (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((psum:num#num->(num->real)->real) (0,4) (t:num->real))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((psum:num#num->(num->real)->real) (0,4)
      (\(i:num).
           (real_div:real->real->real)
           ((real_pow:real->num->real) (x:real) (i:num))
           ((real_of_num:num->real)((FACT:num->num) (i:num))))))))
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)4)) [26]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC []),25;
qed
  by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (ONCE_DEPTH_CONV EXPAND_RANGE_CONV)),26;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Iterated versions.                                                        *)
(* ------------------------------------------------------------------------- *)

let STEPS_EXP_LEMMA = Miz3_inline.prove
 (`(!k. P(SUC k) ==> P(k)) /\
   (P(0) ==> (abs(sum(0,0) z) <= &2 * &0)) /\
   (P(1) ==> (abs(sum(0,1) z) <= &2 * &1)) /\
   (P(2) ==> (abs(sum(0,2) z) <= &2 * &2)) /\
   (P(3) ==> (abs(sum(0,3) z) <= &2 * &3)) /\
   (P(4) ==> (abs(sum(0,4) z) <= &2 * &4)) /\
   (!m. 4 <= m /\ P(SUC m) ==> (abs(z m) <= &2))
   ==> !m. P(m) ==> (abs(sum(0,m) z) <= &2 * &m)`,
  ("@binding:Library/calc_real.ml:1181:4:STEPS_EXP_LEMMA:0", {miz|parameter P be num->bool;
parameter z be num->real;
(forall k. P (SUC k) ==> P k) /\
(P 0 ==> abs (sum (0,0) z) <= &2 * &0) /\
(P 1 ==> abs (sum (0,1) z) <= &2 * &1) /\
(P 2 ==> abs (sum (0,2) z) <= &2 * &2) /\
(P 3 ==> abs (sum (0,3) z) <= &2 * &3) /\
(P 4 ==> abs (sum (0,4) z) <= &2 * &4) /\
(forall m. 4 <= m /\ P (SUC m) ==> abs (z m) <= &2)
==> (forall m. P m ==> abs (sum (0,m) z) <= &2 * &m)
proof
  assume (forall k. P (SUC k) ==> P k) /\
  (P 0 ==> abs (sum (0,0) z) <= &2 * &0) /\
  (P 1 ==> abs (sum (0,1) z) <= &2 * &1) /\
  (P 2 ==> abs (sum (0,2) z) <= &2 * &2) /\
  (P 3 ==> abs (sum (0,3) z) <= &2 * &3) /\
  (P 4 ==> abs (sum (0,4) z) <= &2 * &4) /\
  (forall m. 4 <= m /\ P (SUC m) ==> abs (z m) <= &2) [hyp];
  forall k. P (SUC k) ==> P k [part] by MESON_TAC, hyp;
  P 0 ==> abs (sum (0,0) z) <= &2 * &0 [part2] by MESON_TAC, hyp;
  P 1 ==> abs (sum (0,1) z) <= &2 * &1 [part3] by MESON_TAC, hyp;
  P 2 ==> abs (sum (0,2) z) <= &2 * &2 [part4] by MESON_TAC, hyp;
  P 3 ==> abs (sum (0,3) z) <= &2 * &3 [part5] by MESON_TAC, hyp;
  P 4 ==> abs (sum (0,4) z) <= &2 * &4 [part6] by MESON_TAC, hyp;
  forall m. 4 <= m /\ P (SUC m) ==> abs (z m) <= &2 [part7] by MESON_TAC, hyp;
  forall d. P (d + 4) ==> abs (sum (0,d + 4) z) <= &2 * &(d + 4) [fact]
  proof
    P (0 + 4) ==> abs (sum (0,0 + 4) z) <= &2 * &(0 + 4) [base] by ASM_REWRITE_TAC [ADD_CLAUSES], part, part2, part3, part4, part5, part6, part7;
    now [step]
      let d be num;
      assume P (d + 4) ==> abs (sum (0,d + 4) z) <= &2 * &(d + 4) [hyp2];
      thus P (SUC d + 4) ==> abs (sum (0,SUC d + 4) z) <= &2 * &(SUC d + 4)
      proof
        P (SUC (d + 4)) ==> abs (sum (0,SUC (d + 4)) z) <= &2 * &(SUC (d + 4)) [sufficient5]
        proof
          assume P (SUC (d + 4)) [hyp3];
          abs (sum (0,d + 4) z) <= &2 * &(d + 4) /\
          abs (z (0 + d + 4)) <= &2 * &1 [sufficient10]
          proof
            thus abs (sum (0,d + 4) z) <= &2 * &(d + 4)
            proof
              P (d + 4) [sufficient14] by (FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []), part, part2, part3, part4, part5, part6, part7, hyp2, hyp3;
            qed by FIRST_ASSUM MATCH_MP_TAC, part, part2, part3, part4, part5, part6, part7, hyp2, hyp3, sufficient14;
            thus abs (z (0 + d + 4)) <= &2 * &1
            proof
              4 <= d + 4 [sufficient13] by (ONCE_REWRITE_TAC [ADD_SYM] THEN REWRITE_TAC [LE_ADD]), part, part2, part3, part4, part5, part6, part7, hyp2, hyp3;
              4 <= 0 + d + 4 /\ P (SUC (0 + d + 4)) [sufficient12] by ASM_REWRITE_TAC [ADD_CLAUSES], part, part2, part3, part4, part5, part6, part7, hyp2, hyp3, sufficient13;
              abs (z (0 + d + 4)) <= &2 [sufficient11] by FIRST_ASSUM MATCH_MP_TAC, part, part2, part3, part4, part5, part6, part7, hyp2, hyp3, sufficient12;
            qed by REWRITE_TAC [REAL_MUL_RID], sufficient11;
          end;
          abs (sum (0,d + 4) z) + abs (z (0 + d + 4)) <= &2 * &(d + 4) + &2 * &1 [sufficient9] by MATCH_MP_TAC REAL_LE_ADD2, sufficient10;
          abs (sum (0,d + 4) z + z (0 + d + 4)) <= &2 * &(d + 4) + &2 * &1 [sufficient8] by MATCH_MP_TAC
            (REAL_LE_IMP (REAL_ARITH `abs(a + b) <= abs(a) + abs(b)`)), sufficient9;
          abs (sum (0,d + 4) z + z (0 + d + 4)) <= &2 * (&(d + 4) + &1) [sufficient7] by REWRITE_TAC [REAL_ADD_LDISTRIB], sufficient8;
          abs (sum (0,d + 4) z + z (0 + d + 4)) <= &2 * &((d + 4) + 1) [sufficient6] by ONCE_REWRITE_TAC [GSYM REAL_OF_NUM_ADD], sufficient7;
        qed by REWRITE_TAC [sum; ADD1], sufficient6;
      qed by ASM_REWRITE_TAC [ADD_CLAUSES], part, part2, part3, part4, part5, part6, part7, hyp2, sufficient5;
    end;
  qed by INDUCT_TAC, base, step;
  let m be num;
  4 <= m ==> P m ==> abs (sum (0,m) z) <= &2 * &m [first]
  proof
    now [sufficient]
      let d be num;
      thus P (4 + d) ==> abs (sum (0,4 + d) z) <= &2 * &(4 + d) by (ONCE_REWRITE_TAC [ADD_SYM] THEN ASM_REWRITE_TAC []), part, part2, part3, part4, part5, part6, part7, fact;
    end;
  qed by DISCH_THEN ((o) (CHOOSE_THEN SUBST1_TAC) (REWRITE_RULE [LE_EXISTS])), part, part2, part3, part4, part5, part6, part7, fact, sufficient;
  m <= 4 ==> P m ==> abs (sum (0,m) z) <= &2 * &m [second]
  proof
    m = 4 \/ m = 3 \/ m = 2 \/ m = 1 \/ m = 0
    ==> P m
    ==> abs (sum (0,m) z) <= &2 * &m [sufficient4] by DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC), part, part2, part3, part4, part5, part6, part7, fact, part6, part5, part4, part3, part2;
    m = SUC (SUC (SUC (SUC 0))) \/
    m = SUC (SUC (SUC 0)) \/
    m = SUC (SUC 0) \/
    m = SUC 0 \/
    m = 0
    ==> P m
    ==> abs (sum (0,m) z) <= &2 * &m [sufficient3] by REWRITE_TAC [ARITH_SUC], sufficient4;
    m <= SUC (SUC (SUC (SUC 0))) ==> P m ==> abs (sum (0,m) z) <= &2 * &m [sufficient2] by REWRITE_TAC [LE], sufficient3;
  qed by SUBST1_TAC (TOP_DEPTH_CONV num_CONV `4`), part, part2, part3, part4, part5, part6, part7, fact, sufficient2;
qed by DISJ_CASES_THEN MP_TAC (SPECL [`4`; `m:num`] LE_CASES), part, part2, part3, part4, part5, part6, part7, fact, first, second;
|miz}));;

let STEPS_EXP = Miz3_inline.prove
 (`abs(x) <= &1 /\
   abs(s - &2 pow n * x) < &1 /\
   (t(0) = &2 pow n) /\
   (!k. SUC k < m ==>
                &2 * abs(t(SUC k) * &2 pow n * &(SUC k) - s * t(k))
                <= &2 pow n * &(SUC k))
   ==> abs(sum(0,m) t - &2 pow n * sum(0,m) (\i. x pow i / &(FACT i)))
       <= &2 * &m`,
  ("@binding:Library/calc_real.ml:1214:4:STEPS_EXP:0", {miz|parameter s x be real;
parameter t be num->real;
parameter n m be num;
abs x <= &1 /\
abs (s - &2 pow n * x) < &1 /\
t 0 = &2 pow n /\
(forall k.
     SUC k < m
     ==> &2 * abs (t (SUC k) * &2 pow n * &(SUC k) - s * t k) <=
         &2 pow n * &(SUC k))
==> abs (sum (0,m) t - &2 pow n * sum (0,m) (\i. x pow i / &(FACT i))) <=
    &2 * &m
proof
  forall k.
      abs x <= &1 /\
      abs (s - &2 pow n * x) < &1 /\
      t 0 = &2 pow n /\
      (forall k'.
           SUC k' < SUC k
           ==> &2 * abs (t (SUC k') * &2 pow n * &(SUC k') - s * t k') <=
               &2 pow n * &(SUC k'))
      ==> abs x <= &1 /\
          abs (s - &2 pow n * x) < &1 /\
          t 0 = &2 pow n /\
          (forall k'.
               SUC k' < k
               ==> &2 *
                   abs (t (SUC k') * &2 pow n * &(SUC k') - s * t k') <=
                   &2 pow n * &(SUC k')) [sufficient6]
  proof
    let k be num;
    assume abs x <= &1 /\
    abs (s - &2 pow n * x) < &1 /\
    t 0 = &2 pow n /\
    (forall k'.
         SUC k' < SUC k
         ==> &2 * abs (t (SUC k') * &2 pow n * &(SUC k') - s * t k') <=
             &2 pow n * &(SUC k')) [hyp];
    abs x <= &1 [part] by MESON_TAC, hyp;
    abs (s - &2 pow n * x) < &1 [part2] by MESON_TAC, hyp;
    t 0 = &2 pow n [part3] by MESON_TAC, hyp;
    forall k'.
        SUC k' < SUC k
        ==> &2 * abs (t (SUC k') * &2 pow n * &(SUC k') - s * t k') <=
            &2 pow n * &(SUC k') [part4] by MESON_TAC, hyp;
    forall k'.
        SUC k' < k
        ==> &2 * abs (t (SUC k') * &2 pow n * &(SUC k') - s * t k') <=
            &2 pow n * &(SUC k') [sufficient7]
    proof
      let k' be num;
      assume SUC k' < k [hyp2];
      exists n. SUC k' < n /\ n < SUC k [sufficient9]
      proof
        take k;
      qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [LT]), part, part2, part3, part4, hyp2;
      SUC k' < SUC k [sufficient8] by MATCH_MP_TAC LT_TRANS, sufficient9;
    qed by FIRST_ASSUM MATCH_MP_TAC, part, part2, part3, part4, hyp2, sufficient8;
  qed by ASM_REWRITE_TAC [], part, part2, part3, part4, sufficient7;
  (forall k.
       abs x <= &1 /\
       abs (s - &2 pow n * x) < &1 /\
       t 0 = &2 pow n /\
       (forall k'.
            SUC k' < SUC k
            ==> &2 * abs (t (SUC k') * &2 pow n * &(SUC k') - s * t k') <=
                &2 pow n * &(SUC k'))
       ==> abs x <= &1 /\
           abs (s - &2 pow n * x) < &1 /\
           t 0 = &2 pow n /\
           (forall k'.
                SUC k' < k
                ==> &2 *
                    abs (t (SUC k') * &2 pow n * &(SUC k') - s * t k') <=
                    &2 pow n * &(SUC k'))) /\
  (abs x <= &1 /\
   abs (s - &2 pow n * x) < &1 /\
   t 0 = &2 pow n /\
   (forall k.
        SUC k < 4
        ==> &2 * abs (t (SUC k) * &2 pow n * &(SUC k) - s * t k) <=
            &2 pow n * &(SUC k))
   ==> abs (sum (0,4) t - &2 pow n * sum (0,4) (\i. x pow i / &(FACT i))) <=
       &2 * &4) /\
  (forall m.
       4 <= m /\
       abs x <= &1 /\
       abs (s - &2 pow n * x) < &1 /\
       t 0 = &2 pow n /\
       (forall k.
            SUC k < SUC m
            ==> &2 * abs (t (SUC k) * &2 pow n * &(SUC k) - s * t k) <=
                &2 pow n * &(SUC k))
       ==> abs (t m - &2 pow n * x pow m / &(FACT m)) <= &2) [sufficient5] by REWRITE_TAC [STEPS_EXP_4; STEP_EXP_4_PLUS], sufficient6;
  (forall k.
       abs x <= &1 /\
       abs (s - &2 pow n * x) < &1 /\
       t 0 = &2 pow n /\
       (forall k'.
            SUC k' < SUC k
            ==> &2 * abs (t (SUC k') * &2 pow n * &(SUC k') - s * t k') <=
                &2 pow n * &(SUC k'))
       ==> abs x <= &1 /\
           abs (s - &2 pow n * x) < &1 /\
           t 0 = &2 pow n /\
           (forall k'.
                SUC k' < k
                ==> &2 *
                    abs (t (SUC k') * &2 pow n * &(SUC k') - s * t k') <=
                    &2 pow n * &(SUC k'))) /\
  (abs x <= &1 /\
   abs (s - &2 pow n * x) < &1 /\
   t 0 = &2 pow n /\
   (forall k.
        SUC k < 0
        ==> &2 * abs (t (SUC k) * &2 pow n * &(SUC k) - s * t k) <=
            &2 pow n * &(SUC k))
   ==> abs (sum (0,0) t - &2 pow n * sum (0,0) (\i. x pow i / &(FACT i))) <=
       &2 * &0) /\
  (abs x <= &1 /\
   abs (s - &2 pow n * x) < &1 /\
   t 0 = &2 pow n /\
   (forall k.
        SUC k < 1
        ==> &2 * abs (t (SUC k) * &2 pow n * &(SUC k) - s * t k) <=
            &2 pow n * &(SUC k))
   ==> abs (sum (0,1) t - &2 pow n * sum (0,1) (\i. x pow i / &(FACT i))) <=
       &2 * &1) /\
  (abs x <= &1 /\
   abs (s - &2 pow n * x) < &1 /\
   t 0 = &2 pow n /\
   (forall k.
        SUC k < 2
        ==> &2 * abs (t (SUC k) * &2 pow n * &(SUC k) - s * t k) <=
            &2 pow n * &(SUC k))
   ==> abs (sum (0,2) t - &2 pow n * sum (0,2) (\i. x pow i / &(FACT i))) <=
       &2 * &2) /\
  (abs x <= &1 /\
   abs (s - &2 pow n * x) < &1 /\
   t 0 = &2 pow n /\
   (forall k.
        SUC k < 3
        ==> &2 * abs (t (SUC k) * &2 pow n * &(SUC k) - s * t k) <=
            &2 pow n * &(SUC k))
   ==> abs (sum (0,3) t - &2 pow n * sum (0,3) (\i. x pow i / &(FACT i))) <=
       &2 * &3) /\
  (abs x <= &1 /\
   abs (s - &2 pow n * x) < &1 /\
   t 0 = &2 pow n /\
   (forall k.
        SUC k < 4
        ==> &2 * abs (t (SUC k) * &2 pow n * &(SUC k) - s * t k) <=
            &2 pow n * &(SUC k))
   ==> abs (sum (0,4) t - &2 pow n * sum (0,4) (\i. x pow i / &(FACT i))) <=
       &2 * &4) /\
  (forall m.
       4 <= m /\
       abs x <= &1 /\
       abs (s - &2 pow n * x) < &1 /\
       t 0 = &2 pow n /\
       (forall k.
            SUC k < SUC m
            ==> &2 * abs (t (SUC k) * &2 pow n * &(SUC k) - s * t k) <=
                &2 pow n * &(SUC k))
       ==> abs (t m - &2 pow n * x pow m / &(FACT m)) <= &2) [sufficient4] by REWRITE_TAC [STEPS_EXP_0; STEPS_EXP_1; STEPS_EXP_2; STEPS_EXP_3], sufficient5;
  (forall k.
       abs x <= &1 /\
       abs (s - &2 pow n * x) < &1 /\
       t 0 = &2 pow n /\
       (forall k'.
            SUC k' < SUC k
            ==> &2 * abs (t (SUC k') * &2 pow n * &(SUC k') - s * t k') <=
                &2 pow n * &(SUC k'))
       ==> abs x <= &1 /\
           abs (s - &2 pow n * x) < &1 /\
           t 0 = &2 pow n /\
           (forall k'.
                SUC k' < k
                ==> &2 *
                    abs (t (SUC k') * &2 pow n * &(SUC k') - s * t k') <=
                    &2 pow n * &(SUC k'))) /\
  (abs x <= &1 /\
   abs (s - &2 pow n * x) < &1 /\
   t 0 = &2 pow n /\
   (forall k.
        SUC k < 0
        ==> &2 * abs (t (SUC k) * &2 pow n * &(SUC k) - s * t k) <=
            &2 pow n * &(SUC k))
   ==> abs (sum (0,0) (\i. t i - &2 pow n * x pow i / &(FACT i))) <=
       &2 * &0) /\
  (abs x <= &1 /\
   abs (s - &2 pow n * x) < &1 /\
   t 0 = &2 pow n /\
   (forall k.
        SUC k < 1
        ==> &2 * abs (t (SUC k) * &2 pow n * &(SUC k) - s * t k) <=
            &2 pow n * &(SUC k))
   ==> abs (sum (0,1) (\i. t i - &2 pow n * x pow i / &(FACT i))) <=
       &2 * &1) /\
  (abs x <= &1 /\
   abs (s - &2 pow n * x) < &1 /\
   t 0 = &2 pow n /\
   (forall k.
        SUC k < 2
        ==> &2 * abs (t (SUC k) * &2 pow n * &(SUC k) - s * t k) <=
            &2 pow n * &(SUC k))
   ==> abs (sum (0,2) (\i. t i - &2 pow n * x pow i / &(FACT i))) <=
       &2 * &2) /\
  (abs x <= &1 /\
   abs (s - &2 pow n * x) < &1 /\
   t 0 = &2 pow n /\
   (forall k.
        SUC k < 3
        ==> &2 * abs (t (SUC k) * &2 pow n * &(SUC k) - s * t k) <=
            &2 pow n * &(SUC k))
   ==> abs (sum (0,3) (\i. t i - &2 pow n * x pow i / &(FACT i))) <=
       &2 * &3) /\
  (abs x <= &1 /\
   abs (s - &2 pow n * x) < &1 /\
   t 0 = &2 pow n /\
   (forall k.
        SUC k < 4
        ==> &2 * abs (t (SUC k) * &2 pow n * &(SUC k) - s * t k) <=
            &2 pow n * &(SUC k))
   ==> abs (sum (0,4) (\i. t i - &2 pow n * x pow i / &(FACT i))) <=
       &2 * &4) /\
  (forall m.
       4 <= m /\
       abs x <= &1 /\
       abs (s - &2 pow n * x) < &1 /\
       t 0 = &2 pow n /\
       (forall k.
            SUC k < SUC m
            ==> &2 * abs (t (SUC k) * &2 pow n * &(SUC k) - s * t k) <=
                &2 pow n * &(SUC k))
       ==> abs ((\i. t i - &2 pow n * x pow i / &(FACT i)) m) <= &2) [sufficient3] by REWRITE_TAC [GSYM REAL_SUB_SUM0; GSYM REAL_MUL_RSUM0], sufficient4;
  forall m.
      abs x <= &1 /\
      abs (s - &2 pow n * x) < &1 /\
      t 0 = &2 pow n /\
      (forall k.
           SUC k < m
           ==> &2 * abs (t (SUC k) * &2 pow n * &(SUC k) - s * t k) <=
               &2 pow n * &(SUC k))
      ==> abs (sum (0,m) (\i. t i - &2 pow n * x pow i / &(FACT i))) <=
          &2 * &m [sufficient2] by MATCH_MP_TAC STEPS_EXP_LEMMA, sufficient3;
  abs x <= &1 /\
  abs (s - &2 pow n * x) < &1 /\
  t 0 = &2 pow n /\
  (forall k.
       SUC k < m
       ==> &2 * abs (t (SUC k) * &2 pow n * &(SUC k) - s * t k) <=
           &2 pow n * &(SUC k))
  ==> abs (sum (0,m) (\i. t i - &2 pow n * x pow i / &(FACT i))) <=
      &2 * &m [sufficient] by SPEC_TAC (`m:num`, `m:num`), sufficient2;
qed by REWRITE_TAC [REAL_MUL_RSUM0; REAL_SUB_SUM0], sufficient;
|miz}));;

let STEPS_LN = Miz3_inline.prove
 (`2 <= n /\
   abs(x) <= &1 / &2 /\
   abs(s - &2 pow n * --x) < &1 /\
   (t(0) = --s) /\
   (!k. SUC k < m ==>
                &2 * abs(t(SUC k) * &2 pow n * &(SUC(SUC k))
                         - &(SUC k) * s * t(k))
                <= &2 pow n * &(SUC(SUC k)))
   ==> abs(sum(0,m) t - &2 pow n * sum(0,m)
                (\i. (--(&1)) pow i * x pow (SUC i) / &(SUC i))) <= &3 * &m`,
  ("@binding:Library/calc_real.ml:1233:4:STEPS_LN:0", {miz|parameter s x be real;
parameter t be num->real;
parameter n m be num;
2 <= n /\
abs x <= &1 / &2 /\
abs (s - &2 pow n * --x) < &1 /\
t 0 = --s /\
(forall k.
     SUC k < m
     ==> &2 *
         abs
         (t (SUC k) * &2 pow n * &(SUC (SUC k)) - &(SUC k) * s * t k) <=
         &2 pow n * &(SUC (SUC k)))
==> abs
    (sum (0,m) t -
     &2 pow n * sum (0,m) (\i. -- &1 pow i * x pow SUC i / &(SUC i))) <=
    &3 * &m
proof
  2 <= n /\
  abs x <= &1 / &2 /\
  abs (s - &2 pow n * --x) < &1 /\
  t 0 = --s /\
  (forall k.
       SUC k < m
       ==> &2 *
           abs
           (t (SUC k) * &2 pow n * &(SUC (SUC k)) - &(SUC k) * s * t k) <=
           &2 pow n * &(SUC (SUC k)))
  ==> abs
      (sum (0,m)
      (\i. t i - &2 pow n * -- &1 pow i * x pow SUC i / &(SUC i))) <=
      &3 * &m [sufficient]
  proof
    assume 2 <= n /\
    abs x <= &1 / &2 /\
    abs (s - &2 pow n * --x) < &1 /\
    t 0 = --s /\
    (forall k.
         SUC k < m
         ==> &2 *
             abs
             (t (SUC k) * &2 pow n * &(SUC (SUC k)) - &(SUC k) * s * t k) <=
             &2 pow n * &(SUC (SUC k))) [hyp];
    2 <= n [part] by MESON_TAC, hyp;
    abs x <= &1 / &2 [part2] by MESON_TAC, hyp;
    abs (s - &2 pow n * --x) < &1 [part3] by MESON_TAC, hyp;
    t 0 = --s [part4] by MESON_TAC, hyp;
    forall k.
        SUC k < m
        ==> &2 *
            abs
            (t (SUC k) * &2 pow n * &(SUC (SUC k)) - &(SUC k) * s * t k) <=
            &2 pow n * &(SUC (SUC k)) [part5] by MESON_TAC, hyp;
    0 < m
    ==> abs (t 0 - &2 pow n * -- &1 pow 0 * x pow SUC 0 / &(SUC 0)) <= &3 [base]
    proof
      0 < m ==> abs (t 0 - &2 pow n * x) <= &3 [sufficient6]
      proof
        assume 0 < m [hyp2];
        exists y. abs (--(s - &2 pow n * --x)) <= y /\ y <= &3 [sufficient9]
        proof
          take &1;
        qed by ASM_SIMP_TAC [REAL_ABS_NEG; REAL_LT_IMP_LE; REAL_OF_NUM_LE; ARITH], part, part2, part3, part4, part5, hyp2;
        abs (--(s - &2 pow n * --x)) <= &3 [sufficient8] by MATCH_MP_TAC REAL_LE_TRANS, sufficient9;
        abs (--s - &2 pow n * x) <= &3 [sufficient7] by REWRITE_TAC [REAL_ARITH `-- a - b * c = --(a - b * --c)`], sufficient8;
      qed by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, hyp2, sufficient7;
    qed by REWRITE_TAC [real_pow; ARITH; REAL_DIV_1; REAL_MUL_LID; REAL_MUL_RID], sufficient6;
    now [step]
      let p be num;
      assume p < m
      ==> abs (t p - &2 pow n * -- &1 pow p * x pow SUC p / &(SUC p)) <= &3 [hyp3];
      thus SUC p < m
      ==> abs
          (t (SUC p) -
           &2 pow n * -- &1 pow SUC p * x pow SUC (SUC p) / &(SUC (SUC p))) <=
          &3
      proof
        now [sufficient10]
          assume SUC p < m [hyp4];
          thus SUC p < m
          ==> abs
              (t (SUC p) -
               &2 pow n * -- &1 pow SUC p * x pow SUC (SUC p) / &(SUC (SUC p))) <=
              &3
          proof
            p < m [first]
            proof
              SUC p < m ==> p < m [sufficient12] by ARITH_TAC, part, part2, part3, part4, part5, hyp3;
            qed by MATCH_MP_TAC, sufficient12, hyp4;
            abs (t p - &2 pow n * -- &1 pow p * x pow SUC p / &(SUC p)) <= &3
            ==> &2 *
                abs (t (SUC p) * &2 pow n * &(SUC (SUC p)) - &(SUC p) * s * t p) <=
                &2 pow n * &(SUC (SUC p))
            ==> abs
                (t (SUC p) -
                 &2 pow n * -- &1 pow SUC p * x pow SUC (SUC p) / &(SUC (SUC p))) <=
                &3 [second]
            proof
              assume abs (t p - &2 pow n * -- &1 pow p * x pow SUC p / &(SUC p)) <= &3 [hyp5];
              assume &2 * abs (t (SUC p) * &2 pow n * &(SUC (SUC p)) - &(SUC p) * s * t p) <=
              &2 pow n * &(SUC (SUC p)) [hyp6];
              exists y.
                  abs (t (SUC p) - y) +
                  abs
                  (y -
                   &2 pow n * -- &1 pow SUC p * x pow SUC (SUC p) / &(SUC (SUC p))) <=
                  &3 [sufficient13]
              proof
                take &(SUC p) * s * t p / (&2 pow n * &(SUC (SUC p)));
                abs (t (SUC p) - &(SUC p) * s * t p / (&2 pow n * &(SUC (SUC p)))) <=
                &1 / &2 /\
                abs
                (&(SUC p) * s * t p / (&2 pow n * &(SUC (SUC p))) -
                 &2 pow n * -- &1 pow SUC p * x pow SUC (SUC p) / &(SUC (SUC p))) <=
                &5 / &2 [sufficient15]
                proof
                  thus abs (t (SUC p) - &(SUC p) * s * t p / (&2 pow n * &(SUC (SUC p)))) <=
                  &1 / &2
                  proof
                    exists z.
                        &0 < z /\
                        abs (t (SUC p) - &(SUC p) * s * t p / (&2 pow n * &(SUC (SUC p)))) *
                        z <=
                        &1 / &2 * z [sufficient87]
                    proof
                      take &2 pow n * &(SUC (SUC p));
                      &0 < &2 pow n * &(SUC (SUC p)) [fact]
                      proof
                        &0 < &2 pow n /\ &0 < &(SUC (SUC p)) [sufficient98] by SIMP_TAC [REAL_POW_LT; REAL_OF_NUM_LT; LT_0; ARITH];
                      qed by MATCH_MP_TAC REAL_LT_MUL, sufficient98;
                      forall x y. &0 < y ==> abs x * y = abs (x * y) [first4]
                      proof
                        now [sufficient89]
                          let x' y be real;
                          assume &0 < y [hyp7];
                          thus abs x' * y = abs (x' * y)
                          proof
                            y = abs y [sufficient91] by ASM_SIMP_TAC [real_abs; REAL_LT_IMP_LE], part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6, fact, hyp7;
                            abs x' * y = abs x' * abs y [sufficient90] by AP_TERM_TAC, sufficient91;
                          qed by REWRITE_TAC [REAL_ABS_MUL], sufficient90;
                        end;
                      qed by REPEAT STRIP_TAC, part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6, fact, sufficient89;
                      abs
                      ((t (SUC p) - &(SUC p) * s * t p / (&2 pow n * &(SUC (SUC p)))) *
                       &2 pow n *
                       &(SUC (SUC p))) <=
                      &1 / &2 * &2 pow n * &(SUC (SUC p)) [second4]
                      proof
                        exists x.
                            &0 < x /\
                            x *
                            abs
                            ((t (SUC p) - &(SUC p) * s * t p / (&2 pow n * &(SUC (SUC p)))) *
                             &2 pow n *
                             &(SUC (SUC p))) <=
                            x * &1 / &2 * &2 pow n * &(SUC (SUC p)) [sufficient92]
                        proof
                          take &2;
                          forall a b c d. &0 < a ==> (b * c * d / a) * a = b * c * d [sufficient97] by SIMP_TAC
                            [real_div;
                            GSYM REAL_MUL_ASSOC;
                            REAL_MUL_LINV;
                            REAL_MUL_RID;
                            REAL_LT_IMP_NZ];
                          &2 *
                          abs
                          (t (SUC p) * &2 pow n * &(SUC (SUC p)) -
                           (&(SUC p) * s * t p / (&2 pow n * &(SUC (SUC p)))) *
                           &2 pow n *
                           &(SUC (SUC p))) <=
                          &2 pow n * &(SUC (SUC p)) [sufficient96] by SUBGOAL_THEN
                            `!a b c d. &0 < a ==> ((b * c * d / a) * a = b * c * d)`
                            (fun th -> ASM_SIMP_TAC [th]), part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6, fact, sufficient97;
                          &2 *
                          abs
                          ((t (SUC p) - &(SUC p) * s * t p / (&2 pow n * &(SUC (SUC p)))) *
                           &2 pow n *
                           &(SUC (SUC p))) <=
                          &2 pow n * &(SUC (SUC p)) [sufficient95] by REWRITE_TAC [REAL_SUB_RDISTRIB], sufficient96;
                          &2 *
                          abs
                          (((t (SUC p) - (&(SUC p) * s) * t p / (&2 pow n * &(SUC (SUC p)))) *
                            &2 pow n) *
                           &(SUC (SUC p))) <=
                          (&1 * &2 pow n) * &(SUC (SUC p)) [sufficient94] by REWRITE_TAC [GSYM REAL_MUL_ASSOC; REAL_MUL_LID], sufficient95;
                          &0 < &2 /\
                          &2 *
                          abs
                          (((t (SUC p) - (&(SUC p) * s) * t p / (&2 pow n * &(SUC (SUC p)))) *
                            &2 pow n) *
                           &(SUC (SUC p))) <=
                          ((&2 * &1 / &2) * &2 pow n) * &(SUC (SUC p)) [sufficient93] by CONV_TAC REAL_RAT_REDUCE_CONV, part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6, fact, sufficient94;
                        qed by REWRITE_TAC [REAL_MUL_ASSOC], sufficient93;
                      qed by MATCH_MP_TAC REAL_LE_LCANCEL_IMP, sufficient92;
                      abs (t (SUC p) - &(SUC p) * s * t p / (&2 pow n * &(SUC (SUC p)))) *
                      &2 pow n *
                      &(SUC (SUC p)) <=
                      &1 / &2 * &2 pow n * &(SUC (SUC p)) [sufficient88] by SUBGOAL_THEN `!x y. &0 < y ==> (abs(x) * y = abs(x * y))`
                        (fun th -> ASM_SIMP_TAC [th]), part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6, fact, first4, second4;
                    qed by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6, fact, sufficient88;
                  qed by MATCH_MP_TAC REAL_LE_RCANCEL_IMP, sufficient87;
                  thus abs
                  (&(SUC p) * s * t p / (&2 pow n * &(SUC (SUC p))) -
                   &2 pow n * -- &1 pow SUC p * x pow SUC (SUC p) / &(SUC (SUC p))) <=
                  &5 / &2
                  proof
                    exists y.
                        abs (&(SUC p) * s * t p / (&2 pow n * &(SUC (SUC p))) - y) +
                        abs
                        (y -
                         &2 pow n * -- &1 pow SUC p * x pow SUC (SUC p) / &(SUC (SUC p))) <=
                        &5 / &2 [sufficient16]
                    proof
                      take -- &1 pow p * s * x pow SUC p / &(SUC (SUC p));
                      abs
                      (&(SUC p) * s * t p / (&2 pow n * &(SUC (SUC p))) -
                       -- &1 pow p * s * x pow SUC p / &(SUC (SUC p))) <=
                      &9 / &4 /\
                      abs
                      (-- &1 pow p * s * x pow SUC p / &(SUC (SUC p)) -
                       &2 pow n * -- &1 pow SUC p * x pow SUC (SUC p) / &(SUC (SUC p))) <=
                      &1 / &4 [sufficient18]
                      proof
                        thus abs
                        (&(SUC p) * s * t p / (&2 pow n * &(SUC (SUC p))) -
                         -- &1 pow p * s * x pow SUC p / &(SUC (SUC p))) <=
                        &9 / &4
                        proof
                          -- &1 pow p * s * x pow SUC p / &(SUC (SUC p)) =
                          &(SUC p) *
                          s *
                          (&2 pow n * -- &1 pow p * x pow SUC p / &(SUC p)) /
                          (&2 pow n * &(SUC (SUC p))) [first3]
                          proof
                            -- &1 pow p * s * x pow SUC p * inv (&(SUC (SUC p))) =
                            -- &1 pow p *
                            s *
                            x pow SUC p *
                            inv (&(SUC (SUC p))) *
                            (inv (&2 pow n) * &2 pow n) *
                            inv (&(SUC p)) *
                            &(SUC p) [sufficient36] by (SIMP_TAC [REAL_MUL_LINV; REAL_POW_EQ_0; REAL_OF_NUM_EQ; ARITH; NOT_SUC] THEN REWRITE_TAC [REAL_MUL_RID]), part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6;
                            -- &1 pow p * s * x pow SUC p * inv (&(SUC (SUC p))) =
                            &(SUC p) *
                            s *
                            &2 pow n *
                            -- &1 pow p *
                            x pow SUC p *
                            inv (&(SUC p)) *
                            inv (&2 pow n) *
                            inv (&(SUC (SUC p))) [sufficient35] by ONCE_REWRITE_TAC
                              [AC REAL_MUL_AC
                                 `a * b * c * d * e * f * g * h =
                                    d * b * e * h * (g * c) * (f * a)`], sufficient36;
                          qed by REWRITE_TAC [real_div; GSYM REAL_MUL_ASSOC; REAL_INV_MUL], sufficient35;
                          abs
                          (&(SUC p) * s * t p / (&2 pow n * &(SUC (SUC p))) -
                           &(SUC p) *
                           s *
                           (&2 pow n * -- &1 pow p * x pow SUC p / &(SUC p)) /
                           (&2 pow n * &(SUC (SUC p)))) <=
                          &9 / &4 [second3]
                          proof
                            exists y.
                                abs (&(SUC p) * s * inv (&2 pow n * &(SUC (SUC p)))) *
                                abs (t p - &2 pow n * -- &1 pow p * x pow SUC p / &(SUC p)) <=
                                y /\
                                y <= &9 / &4 [sufficient43]
                            proof
                              take abs (&(SUC p) * s * inv (&2 pow n * &(SUC (SUC p)))) * &3;
                              exists y.
                                  (inv (&(SUC (SUC p))) * &(SUC p)) * (abs s * inv (&2 pow n)) * &3 <=
                                  y /\
                                  y <= &9 / &4 [sufficient49]
                              proof
                                take inv (&1) * &3 / &4 * &3;
                                inv (&(SUC (SUC p))) * &(SUC p) <= inv (&1) /\
                                abs s * inv (&2 pow n) <= &3 / &4 [sufficient57]
                                proof
                                  thus inv (&(SUC (SUC p))) * &(SUC p) <= inv (&1)
                                  proof
                                    exists x. &0 < x /\ x * inv (&(SUC (SUC p))) * &(SUC p) <= x * inv (&1) [sufficient84]
                                    proof
                                      take &(SUC (SUC p));
                                      &0 < &(SUC (SUC p)) /\ &(SUC p) <= &(SUC (SUC p)) [sufficient86] by (REWRITE_TAC [REAL_OF_NUM_LT; REAL_OF_NUM_LE] THEN ARITH_TAC), part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6;
                                      &0 < &(SUC (SUC p)) /\ &1 * &(SUC p) <= &(SUC (SUC p)) * inv (&1) [sufficient85] by REWRITE_TAC [REAL_INV_1; REAL_MUL_LID; REAL_MUL_RID], sufficient86;
                                    qed by SIMP_TAC [REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_OF_NUM_EQ; NOT_SUC], part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6, sufficient85;
                                  qed by MATCH_MP_TAC REAL_LE_LCANCEL_IMP, sufficient84;
                                  thus abs s * inv (&2 pow n) <= &3 / &4
                                  proof
                                    exists z. &0 < z /\ (abs s * inv (&2 pow n)) * z <= &3 / &4 * z [sufficient58]
                                    proof
                                      take &2 pow n;
                                      exists y. abs (s - y) < &1 /\ abs y <= &3 / &4 * &2 pow n - &1 [sufficient62]
                                      proof
                                        take &2 pow n * --x;
                                        exists z.
                                            &0 < z /\ abs (&2 pow n * --x) * z <= (&3 / &4 * &2 pow n - &1) * z [sufficient64]
                                        proof
                                          take inv (&2 pow n);
                                          exists y. abs x <= y /\ y <= (&3 / &4 * &2 pow n - &1) * inv (&2 pow n) [sufficient70]
                                          proof
                                            take &1 / &2;
                                            &1 <= &2 /\ 2 <= n [sufficient83] by ASM_REWRITE_TAC [REAL_OF_NUM_LE; ARITH], part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6;
                                            &2 pow 2 <= &2 pow n [sufficient82] by MATCH_MP_TAC REAL_POW_MONO, sufficient83;
                                            &4 <= &2 pow n [sufficient81] by SUBST1_TAC (SYM (REAL_INT_REDUCE_CONV `&2 pow 2`)), part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6, sufficient82;
                                            &0 < &4 /\ &4 <= &2 pow n [sufficient80] by REWRITE_TAC [REAL_OF_NUM_LT; ARITH], sufficient81;
                                            inv (&2 pow n) <= inv (&4) [sufficient79] by MATCH_MP_TAC REAL_LE_INV2, sufficient80;
                                            inv (&2 pow n) <= &1 / &4 [sufficient78] by REWRITE_TAC [real_div; REAL_MUL_LID], sufficient79;
                                            inv (&2 pow n) <= &3 * inv (&4) - inv (&2) [sufficient77] by CONV_TAC REAL_RAT_REDUCE_CONV, part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6, sufficient78;
                                            inv (&2 pow n) + inv (&2) <= &3 * inv (&4) [sufficient76] by REWRITE_TAC [GSYM REAL_LE_SUB_LADD], sufficient77;
                                            inv (&2) + inv (&2 pow n) <= &3 * inv (&4) [sufficient75] by ONCE_REWRITE_TAC [REAL_ADD_SYM], sufficient76;
                                            inv (&2) <= &3 * inv (&4) - inv (&2 pow n) [sufficient74] by REWRITE_TAC [REAL_LE_SUB_LADD], sufficient75;
                                            &1 * inv (&2) <= &3 * inv (&4) * &1 - &1 * inv (&2 pow n) [sufficient73] by REWRITE_TAC [REAL_MUL_LID; REAL_MUL_RID], sufficient74;
                                            &1 * inv (&2) <=
                                            &3 * inv (&4) * &2 pow n * inv (&2 pow n) - &1 * inv (&2 pow n) [sufficient72] by SIMP_TAC [REAL_MUL_RINV; REAL_POW_EQ_0; REAL_OF_NUM_EQ; ARITH_EQ], part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6, sufficient73;
                                            &1 / &2 <= (&3 / &4 * &2 pow n - &1) * inv (&2 pow n) [sufficient71] by REWRITE_TAC [real_div; REAL_SUB_RDISTRIB; GSYM REAL_MUL_ASSOC], sufficient72;
                                          qed by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6, sufficient71;
                                          abs x <= (&3 / &4 * &2 pow n - &1) * inv (&2 pow n) [sufficient69] by MATCH_MP_TAC REAL_LE_TRANS, sufficient70;
                                          &1 * abs x <= (&3 / &4 * &2 pow n - &1) * inv (&2 pow n) [sufficient68] by REWRITE_TAC [REAL_MUL_LID], sufficient69;
                                          inv (&2 pow n) * &2 pow n * abs x <=
                                          (&3 / &4 * &2 pow n - &1) * inv (&2 pow n) [sufficient67] by SIMP_TAC
                                            [REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_POW_EQ_0; REAL_OF_NUM_EQ; ARITH_EQ], part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6, sufficient68;
                                          (&2 pow n * abs x) * inv (&2 pow n) <=
                                          (&3 / &4 * &2 pow n - &1) * inv (&2 pow n) [sufficient66] by GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM], part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6, sufficient67;
                                          abs (&2 pow n * --x) * inv (&2 pow n) <=
                                          (&3 / &4 * &2 pow n - &1) * inv (&2 pow n) [sufficient65] by REWRITE_TAC [REAL_ABS_MUL; REAL_ABS_NEG; REAL_ABS_POW; REAL_ABS_NUM], sufficient66;
                                        qed by SIMP_TAC [REAL_LT_INV_EQ; REAL_POW_LT; REAL_OF_NUM_LT; ARITH], part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6, sufficient65;
                                        abs (&2 pow n * --x) <= &3 / &4 * &2 pow n - &1 [sufficient63] by MATCH_MP_TAC REAL_LE_RCANCEL_IMP, sufficient64;
                                      qed by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6, sufficient63;
                                      abs s <= &3 / &4 * &2 pow n [sufficient61] by MATCH_MP_TAC
                                        (REAL_ARITH
                                           `!y. abs(x - y) < &1 /\ abs(y) <= d - &1 ==> abs(x) <= d`), sufficient62;
                                      &0 < &2 pow n /\ abs s * &1 <= &3 / &4 * &2 pow n [sufficient60] by SIMP_TAC [REAL_POW_LT; REAL_OF_NUM_LT; ARITH; REAL_MUL_RID], part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6, sufficient61;
                                      &0 < &2 pow n /\
                                      abs s * inv (&2 pow n) * &2 pow n <= &3 / &4 * &2 pow n [sufficient59] by SIMP_TAC [REAL_MUL_LINV; REAL_POW_EQ_0; REAL_OF_NUM_EQ; ARITH_EQ], part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6, sufficient60;
                                    qed by REWRITE_TAC [GSYM REAL_MUL_ASSOC], sufficient59;
                                  qed by MATCH_MP_TAC REAL_LE_RCANCEL_IMP, sufficient58;
                                end;
                                &0 <= inv (&(SUC (SUC p))) * &(SUC p) /\
                                inv (&(SUC (SUC p))) * &(SUC p) <= inv (&1) /\
                                &0 <= abs s * inv (&2 pow n) /\
                                abs s * inv (&2 pow n) <= &3 / &4 [sufficient56] by SIMP_TAC [REAL_LE_MUL; REAL_LE_INV_EQ; REAL_POS; REAL_POW_LE; REAL_ABS_POS], part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6, sufficient57;
                                (inv (&(SUC (SUC p))) * &(SUC p)) * abs s * inv (&2 pow n) <=
                                inv (&1) * &3 / &4 [sufficient55] by MATCH_MP_TAC REAL_LE_MUL2, sufficient56;
                                ((inv (&(SUC (SUC p))) * &(SUC p)) * abs s) * inv (&2 pow n) <=
                                inv (&1) * &3 / &4 [sufficient54] by ONCE_REWRITE_TAC [GSYM REAL_MUL_ASSOC], sufficient55;
                                ((inv (&(SUC (SUC p))) * &(SUC p)) * abs s) * inv (&2 pow n) <=
                                inv (&1) * &3 / &4 /\
                                &0 <= &3 [sufficient53] by REWRITE_TAC [REAL_OF_NUM_LE; ARITH], sufficient54;
                                (((inv (&(SUC (SUC p))) * &(SUC p)) * abs s) * inv (&2 pow n)) * &3 <=
                                (inv (&1) * &3 / &4) * &3 [sufficient52] by MATCH_MP_TAC REAL_LE_RMUL, sufficient53;
                                (inv (&(SUC (SUC p))) * &(SUC p)) * (abs s * inv (&2 pow n)) * &3 <=
                                inv (&1) * &3 / &4 * &3 [sufficient51] by REWRITE_TAC [REAL_MUL_ASSOC], sufficient52;
                                (inv (&(SUC (SUC p))) * &(SUC p)) * (abs s * inv (&2 pow n)) * &3 <=
                                inv (&1) * &3 / &4 * &3 /\
                                true [sufficient50] by REWRITE_TAC [], sufficient51;
                              qed by CONV_TAC (RAND_CONV REAL_RAT_REDUCE_CONV), part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6, sufficient50;
                              (inv (&(SUC (SUC p))) * &(SUC p)) * (abs s * inv (&2 pow n)) * &3 <=
                              &9 / &4 [sufficient48] by MATCH_MP_TAC REAL_LE_TRANS, sufficient49;
                              &(SUC p) * abs s * inv (&2 pow n) * inv (&(SUC (SUC p))) * &3 <=
                              &9 / &4 [sufficient47] by ONCE_REWRITE_TAC
                                [AC REAL_MUL_AC
                                   `a * b * c * d * e =
                                                                   (d * a) * (b * c) * e`], sufficient48;
                              (&(SUC p) * abs s * inv (&2 pow n) * inv (&(SUC (SUC p)))) * &3 <=
                              &9 / &4 [sufficient46] by REWRITE_TAC [GSYM REAL_MUL_ASSOC], sufficient47;
                              (&(SUC p) * abs s * inv (&2 pow n * &(SUC (SUC p)))) * &3 <= &9 / &4 [sufficient45] by REWRITE_TAC [REAL_INV_MUL], sufficient46;
                              abs (&(SUC p) * s * inv (&2 pow n * &(SUC (SUC p)))) * &3 <= &9 / &4 [sufficient44] by REWRITE_TAC [REAL_ABS_MUL; REAL_ABS_NUM; REAL_ABS_INV; REAL_ABS_POW], sufficient45;
                            qed by ASM_SIMP_TAC [REAL_LE_LMUL; REAL_ABS_POS], part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6, sufficient44;
                            abs (&(SUC p) * s * inv (&2 pow n * &(SUC (SUC p)))) *
                            abs (t p - &2 pow n * -- &1 pow p * x pow SUC p / &(SUC p)) <=
                            &9 / &4 [sufficient42] by MATCH_MP_TAC REAL_LE_TRANS, sufficient43;
                            (abs (&(SUC p)) * abs s * abs (inv (&2 pow n * &(SUC (SUC p))))) *
                            abs (t p - &2 pow n * -- &1 pow p * x pow SUC p / &(SUC p)) <=
                            &9 / &4 [sufficient41] by GEN_REWRITE_TAC ((o) ((o) LAND_CONV LAND_CONV) REDEPTH_CONV)
                              [GSYM REAL_ABS_MUL], part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6, sufficient42;
                            abs (&(SUC p)) *
                            abs s *
                            abs (t p - &2 pow n * -- &1 pow p * x pow SUC p / &(SUC p)) *
                            abs (inv (&2 pow n * &(SUC (SUC p)))) <=
                            &9 / &4 [sufficient40] by ONCE_REWRITE_TAC
                              [AC REAL_MUL_AC `a * b * c * d = (a * b * d) * c`], sufficient41;
                            abs (&(SUC p)) *
                            abs s *
                            abs (t p - &2 pow n * -- &1 pow p * x pow SUC p * inv (&(SUC p))) *
                            abs (inv (&2 pow n * &(SUC (SUC p)))) <=
                            &9 * inv (&4) [sufficient39] by REWRITE_TAC [GSYM real_div], sufficient40;
                            (abs (&(SUC p)) * abs s) *
                            abs
                            ((t p - ((&2 pow n * -- &1 pow p) * x pow SUC p) * inv (&(SUC p))) *
                             inv (&2 pow n * &(SUC (SUC p)))) <=
                            &9 * inv (&4) [sufficient38] by REWRITE_TAC [REAL_ABS_MUL; GSYM REAL_MUL_ASSOC], sufficient39;
                            abs (&(SUC p)) *
                            abs s *
                            abs
                            (t p / (&2 pow n * &(SUC (SUC p))) -
                             (&2 pow n * -- &1 pow p * x pow SUC p / &(SUC p)) /
                             (&2 pow n * &(SUC (SUC p)))) <=
                            &9 / &4 [sufficient37] by REWRITE_TAC [real_div; REAL_MUL_ASSOC; GSYM REAL_SUB_RDISTRIB], sufficient38;
                          qed by REWRITE_TAC [GSYM REAL_SUB_LDISTRIB; REAL_ABS_MUL], sufficient37;
                        qed by SUBGOAL_THEN
                          `--(&1) pow p * s * x pow (SUC p) / &(SUC(SUC p)) =
                                          &(SUC p) * s *
                                          (&2 pow n * --(&1) pow p * x pow SUC p / &(SUC p)) /
                                          (&2 pow n * &(SUC (SUC p)))`
                          SUBST1_TAC, part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6, first3, second3;
                        thus abs
                        (-- &1 pow p * s * x pow SUC p / &(SUC (SUC p)) -
                         &2 pow n * -- &1 pow SUC p * x pow SUC (SUC p) / &(SUC (SUC p))) <=
                        &1 / &4
                        proof
                          -- &1 pow p * s * x pow SUC p / &(SUC (SUC p)) -
                          &2 pow n * -- &1 pow SUC p * x pow SUC (SUC p) / &(SUC (SUC p)) =
                          (-- &1 pow p * x pow SUC p / &(SUC (SUC p))) * (s - &2 pow n * --x) [first2]
                          proof
                            -- &1 pow p * s * x * x pow p * inv ((&p + &1) + &1) -
                            &2 pow n * -- &1 * -- &1 pow p * x * x * x pow p * inv ((&p + &1) + &1) =
                            -- &1 pow p * x * x pow p * inv ((&p + &1) + &1) * s -
                            -- &1 pow p * x * x pow p * inv ((&p + &1) + &1) * &2 pow n * --x [sufficient20] by REWRITE_TAC [REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_MUL_LID; REAL_NEG_NEG; REAL_MUL_AC];
                            -- &1 pow p * s * (x * x pow p) * inv ((&p + &1) + &1) -
                            &2 pow n *
                            (-- &1 * -- &1 pow p) *
                            (x * x * x pow p) *
                            inv ((&p + &1) + &1) =
                            (-- &1 pow p * (x * x pow p) * inv ((&p + &1) + &1)) *
                            (s - &2 pow n * --x) [sufficient19] by REWRITE_TAC [REAL_SUB_LDISTRIB; GSYM REAL_MUL_ASSOC], sufficient20;
                          qed by REWRITE_TAC [real_pow; real_div; GSYM REAL_OF_NUM_SUC], sufficient19;
                          abs
                          ((-- &1 pow p * x pow SUC p / &(SUC (SUC p))) * (s - &2 pow n * --x)) <=
                          &1 / &4 [second2]
                          proof
                            exists y.
                                abs (-- &1 pow p * x pow SUC p / &(SUC (SUC p))) *
                                abs (s - &2 pow n * --x) <=
                                y /\
                                y <= &1 / &4 [sufficient22]
                            proof
                              take abs (-- &1 pow p * x pow SUC p / &(SUC (SUC p))) * &1;
                              exists y. abs x pow SUC p * inv (&(SUC (SUC p))) <= y /\ y <= inv (&4) [sufficient26]
                              proof
                                take inv (&2) pow 1 * inv (&2);
                                thus abs x pow SUC p * inv (&(SUC (SUC p))) <= inv (&2) pow 1 * inv (&2)
                                proof
                                  abs x pow SUC p <= inv (&2) pow 1 /\ inv (&(SUC (SUC p))) <= inv (&2) [sufficient28]
                                  proof
                                    thus abs x pow SUC p <= inv (&2) pow 1
                                    proof
                                      exists y. abs x pow SUC p <= y /\ y <= inv (&2) pow 1 [sufficient30]
                                      proof
                                        take inv (&2) pow SUC p;
                                        thus abs x pow SUC p <= inv (&2) pow SUC p
                                        proof
                                          &0 <= abs x /\ abs x <= inv (&2) [sufficient34] by (CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REWRITE_TAC [REAL_ABS_POS]), part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6;
                                        qed by MATCH_MP_TAC REAL_POW_LE2, sufficient34;
                                        thus inv (&2) pow SUC p <= inv (&2) pow 1
                                        proof
                                          &0 < &2 pow 1 /\ &2 pow 1 <= &2 pow SUC p [sufficient32]
                                          proof
                                            thus &0 < &2 pow 1 by CONV_TAC REAL_RAT_REDUCE_CONV, part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6;
                                            thus &2 pow 1 <= &2 pow SUC p
                                            proof
                                              &1 <= &2 /\ 1 <= SUC p [sufficient33] by (REWRITE_TAC [REAL_OF_NUM_LE; ARITH] THEN ARITH_TAC), part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6;
                                            qed by MATCH_MP_TAC REAL_POW_MONO, sufficient33;
                                          end;
                                          inv (&2 pow SUC p) <= inv (&2 pow 1) [sufficient31] by MATCH_MP_TAC REAL_LE_INV2, sufficient32;
                                        qed by REWRITE_TAC [REAL_POW_INV], sufficient31;
                                      end;
                                    qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient30;
                                    thus inv (&(SUC (SUC p))) <= inv (&2)
                                    proof
                                      &0 < &2 /\ &2 <= &(SUC (SUC p)) [sufficient29] by (REWRITE_TAC [REAL_OF_NUM_LT; ARITH; REAL_OF_NUM_LE] THEN ARITH_TAC), part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6;
                                    qed by MATCH_MP_TAC REAL_LE_INV2, sufficient29;
                                  end;
                                  &0 <= abs x pow SUC p /\
                                  abs x pow SUC p <= inv (&2) pow 1 /\
                                  &0 <= inv (&(SUC (SUC p))) /\
                                  inv (&(SUC (SUC p))) <= inv (&2) [sufficient27] by SIMP_TAC [REAL_ABS_POS; REAL_POW_LE; REAL_LE_INV_EQ; LE_0; REAL_OF_NUM_LE], part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6, sufficient28;
                                qed by MATCH_MP_TAC REAL_LE_MUL2, sufficient27;
                                thus inv (&2) pow 1 * inv (&2) <= inv (&4) by CONV_TAC REAL_RAT_REDUCE_CONV, part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6;
                              end;
                              abs x pow SUC p * inv (&(SUC (SUC p))) <= inv (&4) [sufficient25] by MATCH_MP_TAC REAL_LE_TRANS, sufficient26;
                              &1 pow p * abs x pow SUC p * inv (&(SUC (SUC p))) <= &1 * inv (&4) [sufficient24] by REWRITE_TAC [REAL_POW_ONE; REAL_MUL_LID], sufficient25;
                              abs (-- &1 pow p * x pow SUC p / &(SUC (SUC p))) * &1 <= &1 / &4 [sufficient23] by REWRITE_TAC
                                [REAL_MUL_RID;
                                real_div;
                                REAL_ABS_MUL;
                                REAL_ABS_POW;
                                REAL_ABS_NEG;
                                REAL_ABS_NUM;
                                REAL_ABS_INV], sufficient24;
                            qed by ASM_SIMP_TAC [REAL_LE_LMUL; REAL_ABS_POS; REAL_LT_IMP_LE], part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6, sufficient23;
                            abs (-- &1 pow p * x pow SUC p / &(SUC (SUC p))) *
                            abs (s - &2 pow n * --x) <=
                            &1 / &4 [sufficient21] by MATCH_MP_TAC REAL_LE_TRANS, sufficient22;
                          qed by ONCE_REWRITE_TAC [REAL_ABS_MUL], sufficient21;
                        qed by SUBGOAL_THEN
                          `--(&1) pow p * s * x pow (SUC p) / &(SUC(SUC p)) -
                            &2 pow n * --(&1) pow (SUC p) * x pow (SUC(SUC p)) / &(SUC(SUC p)) =
                            (--(&1) pow p * x pow (SUC p) / &(SUC(SUC p))) *
                            (s - &2 pow n * --x)`
                          SUBST1_TAC, part, part2, part3, part4, part5, hyp3, hyp4, hyp5, hyp6, first2, second2;
                      end;
                      abs
                      (&(SUC p) * s * t p / (&2 pow n * &(SUC (SUC p))) -
                       -- &1 pow p * s * x pow SUC p / &(SUC (SUC p))) +
                      abs
                      (-- &1 pow p * s * x pow SUC p / &(SUC (SUC p)) -
                       &2 pow n * -- &1 pow SUC p * x pow SUC (SUC p) / &(SUC (SUC p))) <=
                      &9 / &4 + &1 / &4 [sufficient17] by MATCH_MP_TAC REAL_LE_ADD2, sufficient18;
                    qed by ONCE_REWRITE_TAC
                      [SYM (REAL_RAT_REDUCE_CONV `&9 / &4 + &1 / &4`)], sufficient17;
                  qed by MATCH_MP_TAC
                    (REAL_ARITH
                       `!y. abs(x - y) + abs(y - z) <= e ==> abs(x - z) <= e`), sufficient16;
                end;
                abs (t (SUC p) - &(SUC p) * s * t p / (&2 pow n * &(SUC (SUC p)))) +
                abs
                (&(SUC p) * s * t p / (&2 pow n * &(SUC (SUC p))) -
                 &2 pow n * -- &1 pow SUC p * x pow SUC (SUC p) / &(SUC (SUC p))) <=
                &1 / &2 + &5 / &2 [sufficient14] by MATCH_MP_TAC REAL_LE_ADD2, sufficient15;
              qed by ONCE_REWRITE_TAC
                [SYM (REAL_RAT_REDUCE_CONV `&1 / &2 + &5 / &2`)], sufficient14;
            qed by MATCH_MP_TAC
              (REAL_ARITH
                 `!y. abs(x - y) + abs(y - z) <= e ==> abs(x - z) <= e`), sufficient13;
            &2 * abs (t (SUC p) * &2 pow n * &(SUC (SUC p)) - &(SUC p) * s * t p) <=
            &2 pow n * &(SUC (SUC p))
            ==> abs
                (t (SUC p) -
                 &2 pow n * -- &1 pow SUC p * x pow SUC (SUC p) / &(SUC (SUC p))) <=
                &3 [sufficient11] by SUBGOAL_THEN `p:num < m` (ANTE_RES_THEN MP_TAC), part, part2, part3, part4, part5, hyp3, hyp4, first, second;
          qed by DISCH_THEN (ANTE_RES_THEN MP_TAC), part, part2, part3, part4, part5, hyp3, hyp4, sufficient11;
        end;
      qed by DISCH_THEN (fun th -> then_ (ASSUME_TAC th) (MP_TAC th)), part, part2, part3, part4, part5, hyp3, sufficient10;
    end;
    forall p.
        p < m
        ==> abs (t p - &2 pow n * -- &1 pow p * x pow SUC p / &(SUC p)) <=
            &3 [sufficient5] by INDUCT_TAC, base, step;
    forall p.
        0 <= p /\ p < 0 + m
        ==> (\n'.
                 abs
                 ((\i.
                       t i -
                       &2 pow n * -- &1 pow i * x pow SUC i / &(SUC i))
                 n'))
            p <=
            &3 [sufficient4] by REWRITE_TAC [ADD_CLAUSES; LE_0], sufficient5;
    sum (0,m)
    (\n'.
         abs
         ((\i. t i - &2 pow n * -- &1 pow i * x pow SUC i / &(SUC i)) n')) <=
    &m * &3 [sufficient3] by MATCH_MP_TAC SUM_BOUND, sufficient4;
    abs
    (sum (0,m) (\i. t i - &2 pow n * -- &1 pow i * x pow SUC i / &(SUC i))) <=
    &m * &3 [sufficient2] by MATCH_MP_TAC (REAL_LE_IMP SUM_ABS_LE), sufficient3;
  qed by GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM], part, part2, part3, part4, part5, sufficient2;
qed by REWRITE_TAC [REAL_MUL_RSUM0; REAL_SUB_SUM0], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Special version of Taylor series for exponential in limited range.        *)
(* ------------------------------------------------------------------------- *)

let MCLAURIN_EXP_LE1 = Miz3_inline.prove
 (`!x n. abs(x) <= &1
         ==> ?t. abs(t) <= &1 /\
             (exp(x) = sum(0,n) (\m. x pow m / &(FACT m)) +
                       (exp(t) / &(FACT n)) * x pow n)`,
  ("@binding:Library/calc_real.ml:1397:4:MCLAURIN_EXP_LE1:0", {miz|!x n. (abs x <= &1
==> (exists t.
         abs t <= &1 /\
         exp x =
         sum (0,n) (\m. x pow m / &(FACT m)) +
         exp t / &(FACT n) * x pow n))
proof
  let x be real;
  let n be num;
  assume abs x <= &1 [hyp];
  now [sufficient2]
    let t be real;
    assume abs t <= abs x [hyp2];
    assume exp x =
    sum (0,n) (\m. x pow m / &(FACT m)) + exp t / &(FACT n) * x pow n [hyp3];
    thus exists t.
        abs t <= &1 /\
        exp x =
        sum (0,n) (\m. x pow m / &(FACT m)) + exp t / &(FACT n) * x pow n
    proof
      exists y. abs t <= y /\ y <= &1 [sufficient5]
      proof
        take abs x;
      qed by ASM_REWRITE_TAC [], hyp, hyp2;
      abs t <= &1 [sufficient4] by MATCH_MP_TAC REAL_LE_TRANS, sufficient5;
      abs t <= &1 /\
      exp x =
      sum (0,n) (\m. x pow m / &(FACT m)) + exp t / &(FACT n) * x pow n [sufficient3] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient4;
    qed by EXISTS_TAC `t:real`, hyp, hyp2, hyp3, sufficient3;
  end;
  (exists t.
       abs t <= abs x /\
       exp x =
       sum (0,n) (\m. x pow m / &(FACT m)) + exp t / &(FACT n) * x pow n)
  ==> (exists t.
           abs t <= &1 /\
           exp x =
           sum (0,n) (\m. x pow m / &(FACT m)) +
           exp t / &(FACT n) * x pow n) [sufficient] by DISCH_THEN (X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC), hyp, sufficient2;
qed by MP_TAC (SPECL [`x:real`; `n:num`] MCLAURIN_EXP_LE), hyp, sufficient;
|miz}));;

let REAL_EXP_15 = Miz3_inline.prove
 (`exp(&1) < &5`,
  ("@binding:Library/calc_real.ml:1409:4:REAL_EXP_15:0", {miz|exp (&1) < &5
proof
  exists y. exp (inv (&2)) * exp (inv (&2)) <= y /\ y < &5 [sufficient3]
  proof
    take (&1 + &2 * inv (&2)) * (&1 + &2 * inv (&2));
    &0 <= inv (&2) /\ inv (&2) <= inv (&2) [sufficient8] by CONV_TAC REAL_RAT_REDUCE_CONV;
    exp (inv (&2)) <= &1 + &2 * inv (&2) [sufficient7] by MATCH_MP_TAC REAL_EXP_BOUND_LEMMA, sufficient8;
    &0 <= exp (inv (&2)) /\
    exp (inv (&2)) <= &1 + &2 * inv (&2) /\
    &0 <= exp (inv (&2)) /\
    exp (inv (&2)) <= &1 + &2 * inv (&2) [sufficient6] by REWRITE_TAC [REAL_EXP_POS_LE], sufficient7;
    exp (inv (&2)) * exp (inv (&2)) <=
    (&1 + &2 * inv (&2)) * (&1 + &2 * inv (&2)) [sufficient5] by MATCH_MP_TAC REAL_LE_MUL2, sufficient6;
    exp (inv (&2)) * exp (inv (&2)) <=
    (&1 + &2 * inv (&2)) * (&1 + &2 * inv (&2)) /\
    true [sufficient4] by REWRITE_TAC [], sufficient5;
  qed by CONV_TAC (RAND_CONV REAL_RAT_REDUCE_CONV), sufficient4;
  exp (inv (&2)) * exp (inv (&2)) < &5 [sufficient2] by MATCH_MP_TAC REAL_LET_TRANS, sufficient3;
  exp (inv (&2) + inv (&2)) < &5 [sufficient] by REWRITE_TAC [REAL_EXP_ADD], sufficient2;
qed by SUBST1_TAC (SYM (REAL_RAT_REDUCE_CONV `inv(&2) + inv(&2)`)), sufficient;
|miz}));;

let TAYLOR_EXP_WEAK = Miz3_inline.prove
 (`abs(x) <= &1 ==>
   abs(exp(x) - sum(0,m) (\i. x pow i / &(FACT i))) < &5 * inv(&(FACT m))`,
  ("@binding:Library/calc_real.ml:1422:4:TAYLOR_EXP_WEAK:0", {miz|parameter x be real;
parameter m be num;
abs x <= &1
==> abs (exp x - sum (0,m) (\i. x pow i / &(FACT i))) <
    &5 * inv (&(FACT m))
proof
  assume abs x <= &1 [hyp];
  now [sufficient2]
    let t be real;
    assume abs t <= &1 [hyp2];
    assume exp x =
    sum (0,m) (\m. x pow m / &(FACT m)) + exp t / &(FACT m) * x pow m [hyp3];
    thus abs (exp x - sum (0,m) (\i. x pow i / &(FACT i))) <
    &5 * inv (&(FACT m))
    proof
      abs (exp t) * abs (inv (&(FACT m))) * abs (x pow m) <
      &5 * inv (&(FACT m)) [sufficient4]
      proof
        cases;
        suppose x = &0 [case_hyp];
          abs (exp t) * abs (inv (&(FACT 0))) * abs (&0 pow 0) <
          &5 * inv (&(FACT 0)) [base]
          proof
            exists y. exp t <= y /\ y < &5 [sufficient9]
            proof
              take exp (&1);
              abs t <= &1 ==> t <= &1 [sufficient12] by REAL_ARITH_TAC, hyp, hyp3, case_hyp;
              t <= &1 [sufficient11] by MATCH_MP_TAC, sufficient12, hyp2;
              exp t <= exp (&1) [sufficient10] by REWRITE_TAC [REAL_EXP_MONO_LE], sufficient11;
            qed by REWRITE_TAC [REAL_EXP_15], sufficient10;
            exp t < &5 [sufficient8] by MATCH_MP_TAC REAL_LET_TRANS, sufficient9;
            abs (exp t) < &5 [sufficient7] by ASM_REWRITE_TAC [real_abs; REAL_EXP_POS_LE], hyp, hyp2, hyp3, case_hyp, sufficient8;
          qed by REWRITE_TAC [real_pow; FACT; ABS_N; REAL_INV_1; REAL_MUL_RID], sufficient7;
          now [step]
            let m' be num;
            thus abs (exp t) * abs (inv (&(FACT (SUC m')))) * abs (&0 pow SUC m') <
            &5 * inv (&(FACT (SUC m')))
            proof
              &0 < &(FACT (SUC m')) [sufficient16] by REWRITE_TAC [REAL_OF_NUM_LT; FACT_LT];
              &0 < inv (&(FACT (SUC m'))) [sufficient15] by MATCH_MP_TAC REAL_INV_POS, sufficient16;
              &0 < &5 /\ &0 < inv (&(FACT (SUC m'))) [sufficient14] by REWRITE_TAC [REAL_OF_NUM_LT; ARITH], sufficient15;
              &0 < &5 * inv (&(FACT (SUC m'))) [sufficient13] by MATCH_MP_TAC REAL_LT_MUL, sufficient14;
            qed by REWRITE_TAC [POW_0; REAL_ABS_0; REAL_MUL_RZERO], sufficient13;
          end;
          forall m.
              abs (exp t) * abs (inv (&(FACT m))) * abs (&0 pow m) <
              &5 * inv (&(FACT m)) [sufficient6] by INDUCT_TAC, base, step;
          abs (exp t) * abs (inv (&(FACT m))) * abs (&0 pow m) <
          &5 * inv (&(FACT m)) [sufficient5] by SPEC_TAC (`m:num`, `m:num`), hyp, hyp2, hyp3, case_hyp, sufficient6;
        qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, case_hyp, sufficient5;
        suppose ~(x = &0) [case_hyp2];
          exists y.
              abs (exp t) * abs (inv (&(FACT m))) * abs (x pow m) < y /\
              y <= &5 * inv (&(FACT m)) [sufficient17]
          proof
            take &5 * abs (inv (&(FACT m))) * abs (x pow m);
            thus abs (exp t) * abs (inv (&(FACT m))) * abs (x pow m) <
            &5 * abs (inv (&(FACT m))) * abs (x pow m)
            proof
              abs (exp t) < &5 /\ &0 < abs (inv (&(FACT m))) * abs (x pow m) [sufficient26]
              proof
                thus abs (exp t) < &5
                proof
                  exists y. abs (exp t) <= y /\ y < &5 [sufficient30]
                  proof
                    take abs (exp (&1));
                    abs t <= &1 ==> t <= &1 [sufficient32] by REAL_ARITH_TAC, hyp, hyp3, case_hyp2;
                    t <= &1 [sufficient31] by MATCH_MP_TAC, sufficient32, hyp2;
                  qed by ASM_REWRITE_TAC [real_abs; REAL_EXP_POS_LE; REAL_EXP_MONO_LE; REAL_EXP_15], hyp, hyp2, hyp3, case_hyp2, sufficient31;
                qed by MATCH_MP_TAC REAL_LET_TRANS, sufficient30;
                thus &0 < abs (inv (&(FACT m))) * abs (x pow m)
                proof
                  ~(FACT m = 0) [sufficient29] by (MP_TAC (SPEC `m:num` FACT_LT) THEN ARITH_TAC), hyp, hyp2, hyp3, case_hyp2;
                  ~(inv (&(FACT m)) = &0) [sufficient28] by REWRITE_TAC [REAL_INV_EQ_0; REAL_OF_NUM_EQ], sufficient29;
                  &0 < abs (inv (&(FACT m))) /\ &0 < abs (x pow m) [sufficient27] by ASM_REWRITE_TAC [GSYM ABS_NZ; REAL_POW_EQ_0], hyp, hyp2, hyp3, case_hyp2, sufficient28;
                qed by MATCH_MP_TAC REAL_LT_MUL, sufficient27;
              end;
            qed by MATCH_MP_TAC REAL_LT_RMUL_IMP, sufficient26;
            thus &5 * abs (inv (&(FACT m))) * abs (x pow m) <= &5 * inv (&(FACT m))
            proof
              &0 <= abs x /\ abs x <= &1 [sufficient25] by ASM_REWRITE_TAC [REAL_ABS_POS], hyp;
              abs x pow m <= &1 [sufficient24] by MATCH_MP_TAC REAL_POW_1_LE, sufficient25;
              abs (x pow m) <= &1 [sufficient23] by REWRITE_TAC [REAL_ABS_POW], sufficient24;
              abs (inv (&(FACT m))) <= inv (&(FACT m)) /\ abs (x pow m) <= &1 [sufficient22] by REWRITE_TAC [REAL_ABS_INV; ABS_N; REAL_LE_REFL], sufficient23;
              &0 <= abs (inv (&(FACT m))) /\
              abs (inv (&(FACT m))) <= inv (&(FACT m)) /\
              &0 <= abs (x pow m) /\
              abs (x pow m) <= &1 [sufficient21] by REWRITE_TAC [REAL_ABS_POS], sufficient22;
              abs (inv (&(FACT m))) * abs (x pow m) <= inv (&(FACT m)) * &1 [sufficient20] by MATCH_MP_TAC REAL_LE_MUL2, sufficient21;
              abs (inv (&(FACT m))) * abs (x pow m) <= inv (&(FACT m)) [sufficient19] by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID], hyp, hyp2, hyp3, case_hyp2, sufficient20;
              &0 <= &5 /\ abs (inv (&(FACT m))) * abs (x pow m) <= inv (&(FACT m)) [sufficient18] by REWRITE_TAC [REAL_OF_NUM_LE; ARITH], sufficient19;
            qed by MATCH_MP_TAC REAL_LE_LMUL_IMP, sufficient18;
          end;
        qed by MATCH_MP_TAC REAL_LTE_TRANS, sufficient17;
      end;
      abs (exp t / &(FACT m) * x pow m) < &5 * inv (&(FACT m)) [sufficient3] by REWRITE_TAC [real_div; REAL_ABS_MUL; GSYM REAL_MUL_ASSOC], sufficient4;
    qed by ASM_REWRITE_TAC [REAL_ARITH `abs((x + y) - x) = abs(y)`], hyp, hyp2, hyp3, sufficient3;
  end;
  (exists t.
       abs t <= &1 /\
       exp x =
       sum (0,m) (\m. x pow m / &(FACT m)) + exp t / &(FACT m) * x pow m)
  ==> abs (exp x - sum (0,m) (\i. x pow i / &(FACT i))) <
      &5 * inv (&(FACT m)) [sufficient] by DISCH_THEN (X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC), hyp, sufficient2;
qed by FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC `m:num`)) (MATCH_MP MCLAURIN_EXP_LE1)), hyp, sufficient;
|miz}));;

let REAL_EXP_13 = Miz3_inline.prove
 (`exp(&1) < &3`,
  ("@binding:Library/calc_real.ml:1463:4:REAL_EXP_13:0", {miz|exp (&1) < &3
proof
  &65 / &24 + &1 / &24 <= &3 [sufficient6] by CONV_TAC REAL_RAT_REDUCE_CONV;
  abs (exp (&1) - &65 / &24) < &1 / &24 ==> exp (&1) < &3 [sufficient5] by MATCH_MP_TAC
    (REAL_ARITH `b + e <= c ==> abs(a - b) < e ==> a < c`), sufficient6;
  (abs (&1) <= &1
   ==> abs
       (exp (&1) -
        ((((&1 pow 0 / &1 + &1 pow 1 / &1) + &1 pow 2 / &2) +
          &1 pow 3 / &6) +
         &1 pow 4 / &24)) <
       &5 * inv (&120))
  ==> exp (&1) < &3 [sufficient4] by CONV_TAC REAL_RAT_REDUCE_CONV, sufficient5;
  (abs (&1) <= &1
   ==> abs
       (exp (&1) -
        ((((&1 pow 0 / &(FACT 0) + &1 pow 1 / &(FACT 1)) +
           &1 pow 2 / &(FACT 2)) +
          &1 pow 3 / &(FACT 3)) +
         &1 pow 4 / &(FACT 4))) <
       &5 * inv (&(FACT 5)))
  ==> exp (&1) < &3 [sufficient3] by CONV_TAC (ONCE_DEPTH_CONV NUM_FACT_CONV), sufficient4;
  (abs (&1) <= &1
   ==> abs
       (exp (&1) -
        (((((\i. &1 pow i / &(FACT i)) 0 +
            (\i. &1 pow i / &(FACT i)) (0 + 1)) +
           (\i. &1 pow i / &(FACT i)) (0 + 2)) +
          (\i. &1 pow i / &(FACT i)) (0 + 3)) +
         (\i. &1 pow i / &(FACT i)) (0 + 4))) <
       &5 * inv (&(FACT 5)))
  ==> exp (&1) < &3 [sufficient2] by REWRITE_TAC [ADD_CLAUSES], sufficient3;
  (abs (&1) <= &1
   ==> abs (exp (&1) - sum (0,5) (\i. &1 pow i / &(FACT i))) <
       &5 * inv (&(FACT 5)))
  ==> exp (&1) < &3 [sufficient] by CONV_TAC (ONCE_DEPTH_CONV REAL_SUM_CONV), sufficient2;
qed by MP_TAC
  (INST
     [(`&1`, `x:real`);
     (`5`, `m:num`)] TAYLOR_EXP_WEAK), sufficient;
|miz}));;

let TAYLOR_EXP = Miz3_inline.prove
 (`abs(x) <= &1 ==>
   abs(exp(x) - sum(0,m) (\i. x pow i / &(FACT i))) < &3 * inv(&(FACT m))`,
  ("@binding:Library/calc_real.ml:1474:4:TAYLOR_EXP:0", {miz|parameter x be real;
parameter m be num;
abs x <= &1
==> abs (exp x - sum (0,m) (\i. x pow i / &(FACT i))) <
    &3 * inv (&(FACT m))
proof
  assume abs x <= &1 [hyp];
  now [sufficient2]
    let t be real;
    assume abs t <= &1 [hyp2];
    assume exp x =
    sum (0,m) (\m. x pow m / &(FACT m)) + exp t / &(FACT m) * x pow m [hyp3];
    thus abs (exp x - sum (0,m) (\i. x pow i / &(FACT i))) <
    &3 * inv (&(FACT m))
    proof
      abs (exp t) * abs (inv (&(FACT m))) * abs (x pow m) <
      &3 * inv (&(FACT m)) [sufficient4]
      proof
        cases;
        suppose x = &0 [case_hyp];
          abs (exp t) * abs (inv (&(FACT 0))) * abs (&0 pow 0) <
          &3 * inv (&(FACT 0)) [base]
          proof
            exists y. exp t <= y /\ y < &3 [sufficient9]
            proof
              take exp (&1);
              abs t <= &1 ==> t <= &1 [sufficient12] by REAL_ARITH_TAC, hyp, hyp3, case_hyp;
              t <= &1 [sufficient11] by MATCH_MP_TAC, sufficient12, hyp2;
              exp t <= exp (&1) [sufficient10] by REWRITE_TAC [REAL_EXP_MONO_LE], sufficient11;
            qed by REWRITE_TAC [REAL_EXP_13], sufficient10;
            exp t < &3 [sufficient8] by MATCH_MP_TAC REAL_LET_TRANS, sufficient9;
            abs (exp t) < &3 [sufficient7] by ASM_REWRITE_TAC [real_abs; REAL_EXP_POS_LE], hyp, hyp2, hyp3, case_hyp, sufficient8;
          qed by REWRITE_TAC [real_pow; FACT; ABS_N; REAL_INV_1; REAL_MUL_RID], sufficient7;
          now [step]
            let m' be num;
            thus abs (exp t) * abs (inv (&(FACT (SUC m')))) * abs (&0 pow SUC m') <
            &3 * inv (&(FACT (SUC m')))
            proof
              &0 < &(FACT (SUC m')) [sufficient16] by REWRITE_TAC [REAL_OF_NUM_LT; FACT_LT];
              &0 < inv (&(FACT (SUC m'))) [sufficient15] by MATCH_MP_TAC REAL_INV_POS, sufficient16;
              &0 < &3 /\ &0 < inv (&(FACT (SUC m'))) [sufficient14] by REWRITE_TAC [REAL_OF_NUM_LT; ARITH], sufficient15;
              &0 < &3 * inv (&(FACT (SUC m'))) [sufficient13] by MATCH_MP_TAC REAL_LT_MUL, sufficient14;
            qed by REWRITE_TAC [POW_0; REAL_ABS_0; REAL_MUL_RZERO], sufficient13;
          end;
          forall m.
              abs (exp t) * abs (inv (&(FACT m))) * abs (&0 pow m) <
              &3 * inv (&(FACT m)) [sufficient6] by INDUCT_TAC, base, step;
          abs (exp t) * abs (inv (&(FACT m))) * abs (&0 pow m) <
          &3 * inv (&(FACT m)) [sufficient5] by SPEC_TAC (`m:num`, `m:num`), hyp, hyp2, hyp3, case_hyp, sufficient6;
        qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, case_hyp, sufficient5;
        suppose ~(x = &0) [case_hyp2];
          exists y.
              abs (exp t) * abs (inv (&(FACT m))) * abs (x pow m) < y /\
              y <= &3 * inv (&(FACT m)) [sufficient17]
          proof
            take &3 * abs (inv (&(FACT m))) * abs (x pow m);
            thus abs (exp t) * abs (inv (&(FACT m))) * abs (x pow m) <
            &3 * abs (inv (&(FACT m))) * abs (x pow m)
            proof
              abs (exp t) < &3 /\ &0 < abs (inv (&(FACT m))) * abs (x pow m) [sufficient26]
              proof
                thus abs (exp t) < &3
                proof
                  exists y. abs (exp t) <= y /\ y < &3 [sufficient30]
                  proof
                    take abs (exp (&1));
                    abs t <= &1 ==> t <= &1 [sufficient32] by REAL_ARITH_TAC, hyp, hyp3, case_hyp2;
                    t <= &1 [sufficient31] by MATCH_MP_TAC, sufficient32, hyp2;
                  qed by ASM_REWRITE_TAC [real_abs; REAL_EXP_POS_LE; REAL_EXP_MONO_LE; REAL_EXP_13], hyp, hyp2, hyp3, case_hyp2, sufficient31;
                qed by MATCH_MP_TAC REAL_LET_TRANS, sufficient30;
                thus &0 < abs (inv (&(FACT m))) * abs (x pow m)
                proof
                  ~(FACT m = 0) [sufficient29] by (MP_TAC (SPEC `m:num` FACT_LT) THEN ARITH_TAC), hyp, hyp2, hyp3, case_hyp2;
                  ~(inv (&(FACT m)) = &0) [sufficient28] by REWRITE_TAC [REAL_INV_EQ_0; REAL_OF_NUM_EQ], sufficient29;
                  &0 < abs (inv (&(FACT m))) /\ &0 < abs (x pow m) [sufficient27] by ASM_REWRITE_TAC [GSYM ABS_NZ; REAL_POW_EQ_0], hyp, hyp2, hyp3, case_hyp2, sufficient28;
                qed by MATCH_MP_TAC REAL_LT_MUL, sufficient27;
              end;
            qed by MATCH_MP_TAC REAL_LT_RMUL_IMP, sufficient26;
            thus &3 * abs (inv (&(FACT m))) * abs (x pow m) <= &3 * inv (&(FACT m))
            proof
              &0 <= abs x /\ abs x <= &1 [sufficient25] by ASM_REWRITE_TAC [REAL_ABS_POS], hyp;
              abs x pow m <= &1 [sufficient24] by MATCH_MP_TAC REAL_POW_1_LE, sufficient25;
              abs (x pow m) <= &1 [sufficient23] by REWRITE_TAC [REAL_ABS_POW], sufficient24;
              abs (inv (&(FACT m))) <= inv (&(FACT m)) /\ abs (x pow m) <= &1 [sufficient22] by REWRITE_TAC [REAL_ABS_INV; ABS_N; REAL_LE_REFL], sufficient23;
              &0 <= abs (inv (&(FACT m))) /\
              abs (inv (&(FACT m))) <= inv (&(FACT m)) /\
              &0 <= abs (x pow m) /\
              abs (x pow m) <= &1 [sufficient21] by REWRITE_TAC [REAL_ABS_POS], sufficient22;
              abs (inv (&(FACT m))) * abs (x pow m) <= inv (&(FACT m)) * &1 [sufficient20] by MATCH_MP_TAC REAL_LE_MUL2, sufficient21;
              abs (inv (&(FACT m))) * abs (x pow m) <= inv (&(FACT m)) [sufficient19] by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID], hyp, hyp2, hyp3, case_hyp2, sufficient20;
              &0 <= &3 /\ abs (inv (&(FACT m))) * abs (x pow m) <= inv (&(FACT m)) [sufficient18] by REWRITE_TAC [REAL_OF_NUM_LE; ARITH], sufficient19;
            qed by MATCH_MP_TAC REAL_LE_LMUL_IMP, sufficient18;
          end;
        qed by MATCH_MP_TAC REAL_LTE_TRANS, sufficient17;
      end;
      abs (exp t / &(FACT m) * x pow m) < &3 * inv (&(FACT m)) [sufficient3] by REWRITE_TAC [real_div; REAL_ABS_MUL; GSYM REAL_MUL_ASSOC], sufficient4;
    qed by ASM_REWRITE_TAC [REAL_ARITH `abs((x + y) - x) = abs(y)`], hyp, hyp2, hyp3, sufficient3;
  end;
  (exists t.
       abs t <= &1 /\
       exp x =
       sum (0,m) (\m. x pow m / &(FACT m)) + exp t / &(FACT m) * x pow m)
  ==> abs (exp x - sum (0,m) (\i. x pow i / &(FACT i))) <
      &3 * inv (&(FACT m)) [sufficient] by DISCH_THEN (X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC), hyp, sufficient2;
qed by FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC `m:num`)) (MATCH_MP MCLAURIN_EXP_LE1)), hyp, sufficient;
|miz}));;

let TAYLOR_LN = Miz3_inline.prove
 (`&0 <= x /\ x <= inv(&2 pow k) ==>
   abs(ln(&1 + x) - sum(0,m) (\i. --(&1) pow i * x pow SUC i / &(SUC i)))
   < inv(&2 pow (k * SUC m) * &(SUC m))`,
  ("@binding:Library/calc_real.ml:1515:4:TAYLOR_LN:0", {miz|parameter x be real;
parameter k m be num;
(real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
(real_le:real->real->bool) (x:real)
((real_inv:real->real)
((real_pow:real->num->real) ((real_of_num:num->real)2) (k:num)))
==> (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((ln:real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)1) (x:real)))
    ((psum:num#num->(num->real)->real) (0,(m:num))
    (\(i:num).
         (real_mul:real->real->real)
         ((real_pow:real->num->real)
          ((real_neg:real->real) ((real_of_num:num->real)1))
         (i:num))
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real)
          ((SUC:num->num) (i:num)))
         ((real_of_num:num->real)((SUC:num->num) (i:num))))))))
    ((real_inv:real->real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2)
     ((k:num) * (SUC:num->num) (m:num)))
    ((real_of_num:num->real)((SUC:num->num) (m:num))))) [1]
proof
  (real_le:real->real->bool) (x:real)
  ((real_inv:real->real)
  ((real_pow:real->num->real) ((real_of_num:num->real)2) (k:num)))
  ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
  ==> (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((ln:real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       (x:real)))
      ((psum:num#num->(num->real)->real) (0,(m:num))
      (\(i:num).
           (real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
           (i:num))
           ((real_div:real->real->real)
            ((real_pow:real->num->real) (x:real)
            ((SUC:num->num) (i:num)))
           ((real_of_num:num->real)((SUC:num->num) (i:num))))))))
      ((real_inv:real->real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2)
       ((k:num) * (SUC:num->num) (m:num)))
      ((real_of_num:num->real)((SUC:num->num) (m:num))))) [2]
  proof
    assume (real_le:real->real->bool) (x:real)
           ((real_inv:real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (k:num))) [3];
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [4];
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real)
         ((ln:real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)1)
         (x:real)))
        ((psum:num#num->(num->real)->real) (0,(m:num))
        (\(i:num).
             (real_mul:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             (i:num))
             ((real_div:real->real->real)
              ((real_pow:real->num->real) (x:real)
              ((SUC:num->num) (i:num)))
             ((real_of_num:num->real)((SUC:num->num) (i:num))))))))
        ((real_inv:real->real)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         ((k:num) * (SUC:num->num) (m:num)))
        ((real_of_num:num->real)((SUC:num->num) (m:num))))) [5]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (x:real) [6];
      !(i:num).
          (real_pow:real->num->real)
          ((real_neg:real->real) ((real_of_num:num->real)1))
          (i:num) =
          (real_mul:real->real->real) ((real_of_num:num->real)1)
          ((real_mul:real->real->real) ((real_of_num:num->real)1)
          ((real_pow:real->num->real)
           ((real_neg:real->real) ((real_of_num:num->real)1))
          (i:num))) [7]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [REAL_MUL_LID]),3,6;
      !(i:num).
          (real_pow:real->num->real)
          ((real_neg:real->real) ((real_of_num:num->real)1))
          (i:num) =
          (real_pow:real->num->real)
          ((real_neg:real->real) ((real_of_num:num->real)1))
          ((SUC:num->num) ((SUC:num->num) (i:num))) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [real_pow; REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG]),3,6,7;
      !(t:real).
          (ln:real->real)
          ((real_add:real->real->real) ((real_of_num:num->real)1)
          (x:real)) =
          (real_add:real->real->real)
          ((psum:num#num->(num->real)->real) (0,(SUC:num->num) (m:num))
          (\(m:num).
               (real_mul:real->real->real)
               ((real_pow:real->num->real)
                ((real_neg:real->real) ((real_of_num:num->real)1))
               ((SUC:num->num) (m:num)))
               ((real_div:real->real->real)
                ((real_pow:real->num->real) (x:real) (m:num))
               ((real_of_num:num->real)(m:num)))))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
           ((SUC:num->num) ((SUC:num->num) (m:num))))
          ((real_div:real->real->real)
           ((real_pow:real->num->real) (x:real)
           ((SUC:num->num) (m:num)))
          ((real_mul:real->real->real)
           ((real_of_num:num->real)((SUC:num->num) (m:num)))
          ((real_pow:real->num->real)
           ((real_add:real->real->real) ((real_of_num:num->real)1)
           (t:real))
          ((SUC:num->num) (m:num))))))
          ==> (real_lt:real->real->bool) (t:real) (x:real)
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (t:real)
          ==> (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real)
               ((ln:real->real)
               ((real_add:real->real->real) ((real_of_num:num->real)1)
               (x:real)))
              ((real_sub:real->real->real)
               ((psum:num#num->(num->real)->real)
                (0,(SUC:num->num) (m:num))
               (\(_132976:num).
                    (real_mul:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_neg:real->real) ((real_of_num:num->real)1))
                    ((SUC:num->num) (_132976:num)))
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real)
                     (_132976:num))
                    ((real_of_num:num->real)(_132976:num)))))
              ((real_of_num:num->real)0))))
              ((real_inv:real->real)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               ((k:num) * (SUC:num->num) (m:num)))
              ((real_of_num:num->real)((SUC:num->num) (m:num))))) [9]
      proof
        let t be real;
        assume (ln:real->real)
               ((real_add:real->real->real) ((real_of_num:num->real)1)
               (x:real)) =
               (real_add:real->real->real)
               ((psum:num#num->(num->real)->real)
                (0,(SUC:num->num) (m:num))
               (\(m:num).
                    (real_mul:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_neg:real->real) ((real_of_num:num->real)1))
                    ((SUC:num->num) (m:num)))
                    ((real_div:real->real->real)
                     ((real_pow:real->num->real) (x:real) (m:num))
                    ((real_of_num:num->real)(m:num)))))
               ((real_mul:real->real->real)
                ((real_pow:real->num->real)
                 ((real_neg:real->real) ((real_of_num:num->real)1))
                ((SUC:num->num) ((SUC:num->num) (m:num))))
               ((real_div:real->real->real)
                ((real_pow:real->num->real) (x:real)
                ((SUC:num->num) (m:num)))
               ((real_mul:real->real->real)
                ((real_of_num:num->real)((SUC:num->num) (m:num)))
               ((real_pow:real->num->real)
                ((real_add:real->real->real) ((real_of_num:num->real)1)
                (t:real))
               ((SUC:num->num) (m:num)))))) [10];
        assume (real_lt:real->real->bool) (t:real) (x:real) [11];
        assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (t:real) [12];
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_abs:real->real) (x:real)) /\
        (real_le:real->real->bool) ((real_abs:real->real) (x:real))
        ((real_pow:real->num->real)
         ((real_inv:real->real) ((real_of_num:num->real)2))
        (k:num)) [13]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [REAL_POW_INV; real_abs; REAL_LT_IMP_LE]),3,6,12,11,10;
        (real_le:real->real->bool)
        ((real_pow:real->num->real) ((real_abs:real->real) (x:real))
        ((SUC:num->num) (m:num)))
        ((real_pow:real->num->real)
         ((real_pow:real->num->real)
          ((real_inv:real->real) ((real_of_num:num->real)2))
         (k:num))
        ((SUC:num->num) (m:num))) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_LE2),3,6,12,11,10,13;
        (real_le:real->real->bool)
        ((real_pow:real->num->real) ((real_abs:real->real) (x:real))
        ((SUC:num->num) (m:num)))
        ((real_pow:real->num->real)
         ((real_inv:real->real) ((real_of_num:num->real)2))
        ((k:num) * (SUC:num->num) (m:num))) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_POW_POW]),3,6,12,11,10,14;
        (real_le:real->real->bool)
        ((real_pow:real->num->real) ((real_abs:real->real) (x:real))
        ((SUC:num->num) (m:num)))
        ((real_inv:real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)2)
        ((k:num) * (SUC:num->num) (m:num)))) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_POW_INV]),3,6,12,11,10,15;
        (real_le:real->real->bool)
        ((real_pow:real->num->real) ((real_abs:real->real) (x:real))
        ((SUC:num->num) (m:num)))
        ((real_inv:real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)2)
        ((k:num) * (SUC:num->num) (m:num)))) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real)
         ((real_inv:real->real)
         ((real_of_num:num->real)((SUC:num->num) (m:num))))
        ((real_inv:real->real)
        ((real_pow:real->num->real)
         ((real_abs:real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)1)
         (t:real)))
        ((SUC:num->num) (m:num))))) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC [REAL_LE_MUL; REAL_LE_INV_EQ; REAL_POS; REAL_ABS_POS; REAL_POW_LE]),3,6,12,11,10,16;
        (real_le:real->real->bool)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_abs:real->real) (x:real))
         ((SUC:num->num) (m:num)))
        ((real_mul:real->real->real)
         ((real_inv:real->real)
         ((real_of_num:num->real)((SUC:num->num) (m:num))))
        ((real_inv:real->real)
        ((real_pow:real->num->real)
         ((real_abs:real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)1)
         (t:real)))
        ((SUC:num->num) (m:num))))))
        ((real_mul:real->real->real)
         ((real_inv:real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         ((k:num) * (SUC:num->num) (m:num))))
        ((real_mul:real->real->real)
         ((real_inv:real->real)
         ((real_of_num:num->real)((SUC:num->num) (m:num))))
        ((real_inv:real->real)
        ((real_pow:real->num->real)
         ((real_abs:real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)1)
         (t:real)))
        ((SUC:num->num) (m:num)))))) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_RMUL),3,6,12,11,10,17;
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (t:real)
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_of_num:num->real)1) /\
            (real_lt:real->real->bool) ((real_of_num:num->real)1)
            ((real_abs:real->real)
            ((real_add:real->real->real) ((real_of_num:num->real)1)
            (t:real))) [19]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REAL_ARITH_TAC),3,6,11,10;
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_of_num:num->real)1) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)1)
        ((real_abs:real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)1)
        (t:real))) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "&0 < t")),3,6,12,11,10,19;
        (real_lt:real->real->bool)
        ((real_inv:real->real)
        ((real_abs:real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)1)
        (t:real))))
        ((real_inv:real->real) ((real_of_num:num->real)1)) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_INV2),3,6,12,11,10,20;
        (real_lt:real->real->bool)
        ((real_inv:real->real)
        ((real_abs:real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)1)
        (t:real))))
        ((real_of_num:num->real)1) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_1]),3,6,12,11,10,21;
        (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_inv:real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)1)
        (t:real))))
        ((real_of_num:num->real)1) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_INV]),3,6,12,11,10,22;
        (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_inv:real->real)
        ((real_add:real->real->real) ((real_of_num:num->real)1)
        (t:real))))
        ((real_of_num:num->real)1)
        ==> (real_lt:real->real->bool)
            ((real_pow:real->num->real)
             ((real_abs:real->real)
             ((real_inv:real->real)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             (t:real))))
            ((SUC:num->num) (m:num)))
            ((real_of_num:num->real)1) [24]
        proof
          assume (real_lt:real->real->bool)
                 ((real_abs:real->real)
                 ((real_inv:real->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)1)
                 (t:real))))
                 ((real_of_num:num->real)1) [25];
          ~((SUC:num->num) (m:num) = 0) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_abs:real->real)
          ((real_inv:real->real)
          ((real_add:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)1)
           ((SUC:num->num) (m:num)))
          (t:real)))) /\
          (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_inv:real->real)
          ((real_add:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)1)
           ((SUC:num->num) (m:num)))
          (t:real))))
          ((real_of_num:num->real)1) [26]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_POW_ONE; NOT_SUC; REAL_ABS_POS]),3,6,12,11,10,25;
          (real_lt:real->real->bool)
          ((real_pow:real->num->real)
           ((real_abs:real->real)
           ((real_inv:real->real)
           ((real_add:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)1)
            ((SUC:num->num) (m:num)))
           (t:real))))
          ((SUC:num->num) (m:num)))
          ((real_pow:real->num->real) ((real_of_num:num->real)1)
          ((SUC:num->num) (m:num))) [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_LT2),3,6,12,11,10,25,26;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SUBST1_TAC (SYM (SPEC (parse_term "SUC m") REAL_POW_ONE))),3,6,12,11,10,25,27;
        (real_lt:real->real->bool)
        ((real_pow:real->num->real)
         ((real_abs:real->real)
         ((real_inv:real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)1)
         (t:real))))
        ((SUC:num->num) (m:num)))
        ((real_of_num:num->real)1) [28]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "abs(inv(&1 + t)) < &1") ASSUME_TAC),3,6,12,11,10,23,24;
        (real_lt:real->real->bool)
        ((real_inv:real->real)
        ((real_pow:real->num->real)
         ((real_abs:real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)1)
         (t:real)))
        ((SUC:num->num) (m:num))))
        ((real_of_num:num->real)1) [29]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_POW_INV; GSYM REAL_ABS_INV]),3,6,12,11,10,28;
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real)
         ((real_inv:real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         ((k:num) * (SUC:num->num) (m:num))))
        ((real_inv:real->real)
        ((real_of_num:num->real)((SUC:num->num) (m:num))))) /\
        (real_lt:real->real->bool)
        ((real_inv:real->real)
        ((real_pow:real->num->real)
         ((real_abs:real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)1)
         (t:real)))
        ((SUC:num->num) (m:num))))
        ((real_of_num:num->real)1) [30]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SIMP_TAC
  [REAL_LT_MUL; REAL_LT_INV_EQ; REAL_OF_NUM_LT; LT_0; REAL_POW_LT; ARITH]),3,6,12,11,10,29;
        (real_lt:real->real->bool)
        ((real_mul:real->real->real)
         ((real_mul:real->real->real)
          ((real_inv:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          ((k:num) * (SUC:num->num) (m:num))))
         ((real_inv:real->real)
         ((real_of_num:num->real)((SUC:num->num) (m:num)))))
        ((real_inv:real->real)
        ((real_pow:real->num->real)
         ((real_abs:real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)1)
         (t:real)))
        ((SUC:num->num) (m:num)))))
        ((real_mul:real->real->real)
         ((real_mul:real->real->real)
          ((real_inv:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          ((k:num) * (SUC:num->num) (m:num))))
         ((real_inv:real->real)
         ((real_of_num:num->real)((SUC:num->num) (m:num)))))
        ((real_of_num:num->real)1)) [31]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_LMUL),3,6,12,11,10,30;
        (real_lt:real->real->bool)
        ((real_mul:real->real->real)
         ((real_inv:real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         ((k:num) * (SUC:num->num) (m:num))))
        ((real_mul:real->real->real)
         ((real_inv:real->real)
         ((real_of_num:num->real)((SUC:num->num) (m:num))))
        ((real_inv:real->real)
        ((real_pow:real->num->real)
         ((real_abs:real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)1)
         (t:real)))
        ((SUC:num->num) (m:num))))))
        ((real_mul:real->real->real)
         ((real_mul:real->real->real)
          ((real_inv:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          ((k:num) * (SUC:num->num) (m:num))))
         ((real_inv:real->real)
         ((real_of_num:num->real)((SUC:num->num) (m:num)))))
        ((real_of_num:num->real)1)) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_ASSOC]),3,6,12,11,10,31;
        (real_lt:real->real->bool)
        ((real_mul:real->real->real)
         ((real_inv:real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         ((k:num) * (SUC:num->num) (m:num))))
        ((real_mul:real->real->real)
         ((real_inv:real->real)
         ((real_of_num:num->real)((SUC:num->num) (m:num))))
        ((real_inv:real->real)
        ((real_pow:real->num->real)
         ((real_abs:real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)1)
         (t:real)))
        ((SUC:num->num) (m:num))))))
        ((real_mul:real->real->real)
         ((real_inv:real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         ((k:num) * (SUC:num->num) (m:num))))
        ((real_inv:real->real)
        ((real_of_num:num->real)((SUC:num->num) (m:num))))) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID]),3,6,12,11,10,32;
        (real_le:real->real->bool)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_abs:real->real) (x:real))
         ((SUC:num->num) (m:num)))
        ((real_mul:real->real->real)
         ((real_inv:real->real)
         ((real_of_num:num->real)((SUC:num->num) (m:num))))
        ((real_inv:real->real)
        ((real_pow:real->num->real)
         ((real_abs:real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)1)
         (t:real)))
        ((SUC:num->num) (m:num))))))
        ((real_mul:real->real->real)
         ((real_inv:real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         ((k:num) * (SUC:num->num) (m:num))))
        ((real_mul:real->real->real)
         ((real_inv:real->real)
         ((real_of_num:num->real)((SUC:num->num) (m:num))))
        ((real_inv:real->real)
        ((real_pow:real->num->real)
         ((real_abs:real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)1)
         (t:real)))
        ((SUC:num->num) (m:num)))))) /\
        (real_lt:real->real->bool)
        ((real_mul:real->real->real)
         ((real_inv:real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         ((k:num) * (SUC:num->num) (m:num))))
        ((real_mul:real->real->real)
         ((real_inv:real->real)
         ((real_of_num:num->real)((SUC:num->num) (m:num))))
        ((real_inv:real->real)
        ((real_pow:real->num->real)
         ((real_abs:real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)1)
         (t:real)))
        ((SUC:num->num) (m:num))))))
        ((real_mul:real->real->real)
         ((real_inv:real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         ((k:num) * (SUC:num->num) (m:num))))
        ((real_inv:real->real)
        ((real_of_num:num->real)((SUC:num->num) (m:num))))) [34]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),3,6,12,11,10,18,33;
        ?(y:real).
            (real_le:real->real->bool)
            ((real_mul:real->real->real)
             ((real_pow:real->num->real)
              ((real_abs:real->real) (x:real))
             ((SUC:num->num) (m:num)))
            ((real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_of_num:num->real)((SUC:num->num) (m:num))))
            ((real_inv:real->real)
            ((real_pow:real->num->real)
             ((real_abs:real->real)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             (t:real)))
            ((SUC:num->num) (m:num))))))
            (y:real) /\
            (real_lt:real->real->bool) (y:real)
            ((real_mul:real->real->real)
             ((real_inv:real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)2)
             ((k:num) * (SUC:num->num) (m:num))))
            ((real_inv:real->real)
            ((real_of_num:num->real)((SUC:num->num) (m:num))))) [35]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "inv (&2 pow (k * SUC m)) * inv (&(SUC m)) * inv(abs(&1 + t) pow SUC m)")),3,6,12,11,10,34;
        (real_lt:real->real->bool)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_abs:real->real) (x:real))
         ((SUC:num->num) (m:num)))
        ((real_mul:real->real->real)
         ((real_inv:real->real)
         ((real_of_num:num->real)((SUC:num->num) (m:num))))
        ((real_inv:real->real)
        ((real_pow:real->num->real)
         ((real_abs:real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)1)
         (t:real)))
        ((SUC:num->num) (m:num))))))
        ((real_mul:real->real->real)
         ((real_inv:real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         ((k:num) * (SUC:num->num) (m:num))))
        ((real_inv:real->real)
        ((real_of_num:num->real)((SUC:num->num) (m:num))))) [36]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LET_TRANS),3,6,12,11,10,35;
        (real_lt:real->real->bool)
        ((real_mul:real->real->real) ((real_of_num:num->real)1)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_abs:real->real) (x:real))
         ((SUC:num->num) (m:num)))
        ((real_inv:real->real)
        ((real_mul:real->real->real)
         ((real_of_num:num->real)((SUC:num->num) (m:num)))
        ((real_pow:real->num->real)
         ((real_abs:real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)1)
         (t:real)))
        ((SUC:num->num) (m:num)))))))
        ((real_inv:real->real)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         ((k:num) * (SUC:num->num) (m:num)))
        ((real_of_num:num->real)((SUC:num->num) (m:num))))) [37]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_LID; REAL_INV_MUL; GSYM REAL_MUL_ASSOC]),3,6,12,11,10,36;
        (real_lt:real->real->bool)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real)
          ((real_abs:real->real)
          ((real_neg:real->real) ((real_of_num:num->real)1)))
         ((SUC:num->num) ((SUC:num->num) (m:num))))
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_abs:real->real) (x:real))
         ((SUC:num->num) (m:num)))
        ((real_inv:real->real)
        ((real_mul:real->real->real)
         ((real_abs:real->real)
         ((real_of_num:num->real)((SUC:num->num) (m:num))))
        ((real_pow:real->num->real)
         ((real_abs:real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)1)
         (t:real)))
        ((SUC:num->num) (m:num)))))))
        ((real_inv:real->real)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         ((k:num) * (SUC:num->num) (m:num)))
        ((real_of_num:num->real)((SUC:num->num) (m:num))))) [38]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_NEG; REAL_ABS_NUM; REAL_POW_ONE]),3,6,12,11,10,37;
        (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real)
          ((real_neg:real->real) ((real_of_num:num->real)1))
         ((SUC:num->num) ((SUC:num->num) (m:num))))
        ((real_div:real->real->real)
         ((real_pow:real->num->real) (x:real) ((SUC:num->num) (m:num)))
        ((real_mul:real->real->real)
         ((real_of_num:num->real)((SUC:num->num) (m:num)))
        ((real_pow:real->num->real)
         ((real_add:real->real->real) ((real_of_num:num->real)1)
         (t:real))
        ((SUC:num->num) (m:num)))))))
        ((real_inv:real->real)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         ((k:num) * (SUC:num->num) (m:num)))
        ((real_of_num:num->real)((SUC:num->num) (m:num))))) [39]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; REAL_ABS_MUL; REAL_ABS_INV; REAL_ABS_POW]),3,6,12,11,10,38;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_SUB_RZERO; REAL_ARITH (parse_term "(a + b) - a = b")]),3,6,12,11,10,39;
      (?(t:real).
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (t:real) /\
           (real_lt:real->real->bool) (t:real) (x:real) /\
           (ln:real->real)
           ((real_add:real->real->real) ((real_of_num:num->real)1)
           (x:real)) =
           (real_add:real->real->real)
           ((psum:num#num->(num->real)->real)
            (0,(SUC:num->num) (m:num))
           (\(m:num).
                (real_mul:real->real->real)
                ((real_pow:real->num->real)
                 ((real_neg:real->real) ((real_of_num:num->real)1))
                ((SUC:num->num) (m:num)))
                ((real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real) (m:num))
                ((real_of_num:num->real)(m:num)))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real)
             ((real_neg:real->real) ((real_of_num:num->real)1))
            ((SUC:num->num) ((SUC:num->num) (m:num))))
           ((real_div:real->real->real)
            ((real_pow:real->num->real) (x:real)
            ((SUC:num->num) (m:num)))
           ((real_mul:real->real->real)
            ((real_of_num:num->real)((SUC:num->num) (m:num)))
           ((real_pow:real->num->real)
            ((real_add:real->real->real) ((real_of_num:num->real)1)
            (t:real))
           ((SUC:num->num) (m:num)))))))
      ==> (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((ln:real->real)
           ((real_add:real->real->real) ((real_of_num:num->real)1)
           (x:real)))
          ((real_sub:real->real->real)
           ((psum:num#num->(num->real)->real)
            (0,(SUC:num->num) (m:num))
           (\(_132976:num).
                (real_mul:real->real->real)
                ((real_pow:real->num->real)
                 ((real_neg:real->real) ((real_of_num:num->real)1))
                ((SUC:num->num) (_132976:num)))
                ((real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real) (_132976:num))
                ((real_of_num:num->real)(_132976:num)))))
          ((real_of_num:num->real)0))))
          ((real_inv:real->real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           ((k:num) * (SUC:num->num) (m:num)))
          ((real_of_num:num->real)((SUC:num->num) (m:num))))) [40]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t:real") STRIP_ASSUME_TAC)),3,6,9;
      (?(t:real).
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (t:real) /\
           (real_lt:real->real->bool) (t:real) (x:real) /\
           (ln:real->real)
           ((real_add:real->real->real) ((real_of_num:num->real)1)
           (x:real)) =
           (real_add:real->real->real)
           ((psum:num#num->(num->real)->real)
            (0,(SUC:num->num) (m:num))
           (\(m:num).
                (real_mul:real->real->real)
                ((real_pow:real->num->real)
                 ((real_neg:real->real) ((real_of_num:num->real)1))
                ((SUC:num->num) (m:num)))
                ((real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real) (m:num))
                ((real_of_num:num->real)(m:num)))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real)
             ((real_neg:real->real) ((real_of_num:num->real)1))
            ((SUC:num->num) ((SUC:num->num) (m:num))))
           ((real_div:real->real->real)
            ((real_pow:real->num->real) (x:real)
            ((SUC:num->num) (m:num)))
           ((real_mul:real->real->real)
            ((real_of_num:num->real)((SUC:num->num) (m:num)))
           ((real_pow:real->num->real)
            ((real_add:real->real->real) ((real_of_num:num->real)1)
            (t:real))
           ((SUC:num->num) (m:num)))))))
      ==> (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((ln:real->real)
           ((real_add:real->real->real) ((real_of_num:num->real)1)
           (x:real)))
          ((real_sub:real->real->real)
           ((psum:num#num->(num->real)->real)
            (0,(SUC:num->num) (m:num))
           (\(_132976:num).
                (real_mul:real->real->real)
                ((real_pow:real->num->real)
                 ((real_neg:real->real) ((real_of_num:num->real)1))
                ((SUC:num->num) (_132976:num)))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) (_132976:num))
                ((real_inv:real->real)
                ((real_of_num:num->real)(_132976:num))))))
          ((real_of_num:num->real)0))))
          ((real_inv:real->real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           ((k:num) * (SUC:num->num) (m:num)))
          ((real_of_num:num->real)((SUC:num->num) (m:num))))) [41]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM real_div]),3,6,40;
      (?(t:real).
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (t:real) /\
           (real_lt:real->real->bool) (t:real) (x:real) /\
           (ln:real->real)
           ((real_add:real->real->real) ((real_of_num:num->real)1)
           (x:real)) =
           (real_add:real->real->real)
           ((psum:num#num->(num->real)->real)
            (0,(SUC:num->num) (m:num))
           (\(m:num).
                (real_mul:real->real->real)
                ((real_pow:real->num->real)
                 ((real_neg:real->real) ((real_of_num:num->real)1))
                ((SUC:num->num) (m:num)))
                ((real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real) (m:num))
                ((real_of_num:num->real)(m:num)))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real)
             ((real_neg:real->real) ((real_of_num:num->real)1))
            ((SUC:num->num) ((SUC:num->num) (m:num))))
           ((real_div:real->real->real)
            ((real_pow:real->num->real) (x:real)
            ((SUC:num->num) (m:num)))
           ((real_mul:real->real->real)
            ((real_of_num:num->real)((SUC:num->num) (m:num)))
           ((real_pow:real->num->real)
            ((real_add:real->real->real) ((real_of_num:num->real)1)
            (t:real))
           ((SUC:num->num) (m:num)))))))
      ==> (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((ln:real->real)
           ((real_add:real->real->real) ((real_of_num:num->real)1)
           (x:real)))
          ((real_sub:real->real->real)
           ((psum:num#num->(num->real)->real) (0,(m:num) + 1)
           (\(_132976:num).
                (real_mul:real->real->real)
                ((real_pow:real->num->real)
                 ((real_neg:real->real) ((real_of_num:num->real)1))
                ((SUC:num->num) (_132976:num)))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) (_132976:num))
                ((real_inv:real->real)
                ((real_of_num:num->real)(_132976:num))))))
          ((real_of_num:num->real)0))))
          ((real_inv:real->real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           ((k:num) * (SUC:num->num) (m:num)))
          ((real_of_num:num->real)((SUC:num->num) (m:num))))) [42]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM ADD1]),3,6,41;
      (?(t:real).
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (t:real) /\
           (real_lt:real->real->bool) (t:real) (x:real) /\
           (ln:real->real)
           ((real_add:real->real->real) ((real_of_num:num->real)1)
           (x:real)) =
           (real_add:real->real->real)
           ((psum:num#num->(num->real)->real)
            (0,(SUC:num->num) (m:num))
           (\(m:num).
                (real_mul:real->real->real)
                ((real_pow:real->num->real)
                 ((real_neg:real->real) ((real_of_num:num->real)1))
                ((SUC:num->num) (m:num)))
                ((real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real) (m:num))
                ((real_of_num:num->real)(m:num)))))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real)
             ((real_neg:real->real) ((real_of_num:num->real)1))
            ((SUC:num->num) ((SUC:num->num) (m:num))))
           ((real_div:real->real->real)
            ((real_pow:real->num->real) (x:real)
            ((SUC:num->num) (m:num)))
           ((real_mul:real->real->real)
            ((real_of_num:num->real)((SUC:num->num) (m:num)))
           ((real_pow:real->num->real)
            ((real_add:real->real->real) ((real_of_num:num->real)1)
            (t:real))
           ((SUC:num->num) (m:num)))))))
      ==> (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((ln:real->real)
           ((real_add:real->real->real) ((real_of_num:num->real)1)
           (x:real)))
          ((real_sub:real->real->real)
           ((psum:num#num->(num->real)->real) (0,1 + (m:num))
           (\(_132976:num).
                (real_mul:real->real->real)
                ((real_pow:real->num->real)
                 ((real_neg:real->real) ((real_of_num:num->real)1))
                ((SUC:num->num) (_132976:num)))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) (_132976:num))
                ((real_inv:real->real)
                ((real_of_num:num->real)(_132976:num))))))
          ((real_of_num:num->real)0))))
          ((real_inv:real->real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           ((k:num) * (SUC:num->num) (m:num)))
          ((real_of_num:num->real)((SUC:num->num) (m:num))))) [43]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),3,6,42;
      ((real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
       0 < (SUC:num->num) (m:num)
       ==> (?(t:real).
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (t:real) /\
                (real_lt:real->real->bool) (t:real) (x:real) /\
                (ln:real->real)
                ((real_add:real->real->real) ((real_of_num:num->real)1)
                (x:real)) =
                (real_add:real->real->real)
                ((psum:num#num->(num->real)->real)
                 (0,(SUC:num->num) (m:num))
                (\(m:num).
                     (real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_neg:real->real)
                      ((real_of_num:num->real)1))
                     ((SUC:num->num) (m:num)))
                     ((real_div:real->real->real)
                      ((real_pow:real->num->real) (x:real) (m:num))
                     ((real_of_num:num->real)(m:num)))))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 ((SUC:num->num) ((SUC:num->num) (m:num))))
                ((real_div:real->real->real)
                 ((real_pow:real->num->real) (x:real)
                 ((SUC:num->num) (m:num)))
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)((SUC:num->num) (m:num)))
                ((real_pow:real->num->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)1)
                 (t:real))
                ((SUC:num->num) (m:num))))))))
      ==> (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((ln:real->real)
           ((real_add:real->real->real) ((real_of_num:num->real)1)
           (x:real)))
          ((real_sub:real->real->real)
           ((psum:num#num->(num->real)->real) (0,1 + (m:num))
           (\(_132976:num).
                (real_mul:real->real->real)
                ((real_pow:real->num->real)
                 ((real_neg:real->real) ((real_of_num:num->real)1))
                ((SUC:num->num) (_132976:num)))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) (_132976:num))
                ((real_inv:real->real)
                ((real_of_num:num->real)(_132976:num))))))
          ((real_of_num:num->real)0))))
          ((real_inv:real->real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           ((k:num) * (SUC:num->num) (m:num)))
          ((real_of_num:num->real)((SUC:num->num) (m:num))))) [44]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LT_0]),3,6,43;
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((ln:real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       (x:real)))
      ((real_sub:real->real->real)
       ((psum:num#num->(num->real)->real) (0,1 + (m:num))
       (\(_132976:num).
            (real_mul:real->real->real)
            ((real_pow:real->num->real)
             ((real_neg:real->real) ((real_of_num:num->real)1))
            ((SUC:num->num) (_132976:num)))
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) (x:real) (_132976:num))
            ((real_inv:real->real)
            ((real_of_num:num->real)(_132976:num))))))
      ((real_of_num:num->real)0))))
      ((real_inv:real->real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2)
       ((k:num) * (SUC:num->num) (m:num)))
      ((real_of_num:num->real)((SUC:num->num) (m:num))))) [45]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPECL [parse_term "x:real"; parse_term "SUC m"] MCLAURIN_LN_POS)),3,6,44;
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((ln:real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       (x:real)))
      ((real_sub:real->real->real)
       ((psum:num#num->(num->real)->real) (0,1 + (m:num))
       (\(_132976:num).
            (real_mul:real->real->real)
            ((real_pow:real->num->real)
             ((real_neg:real->real) ((real_of_num:num->real)1))
            ((_132976:num) + 1))
            ((real_mul:real->real->real)
             ((real_pow:real->num->real) (x:real) (_132976:num))
            ((real_inv:real->real)
            ((real_of_num:num->real)(_132976:num))))))
      ((real_of_num:num->real)0))))
      ((real_inv:real->real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2)
       ((k:num) * ((m:num) + 1)))
      ((real_of_num:num->real)((m:num) + 1)))) [46]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM ADD1]),3,6,45;
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((ln:real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       (x:real)))
      ((real_sub:real->real->real)
       ((psum:num#num->(num->real)->real) (0,1 + (m:num))
       (\(_132976:num).
            (real_mul:real->real->real)
            ((real_pow:real->num->real)
             ((real_neg:real->real) ((real_of_num:num->real)1))
            ((_132976:num) + 1))
            ((real_div:real->real->real)
             ((real_pow:real->num->real) (x:real) (_132976:num))
            ((real_of_num:num->real)(_132976:num)))))
      ((\(_132976:num).
            (real_mul:real->real->real)
            ((real_pow:real->num->real)
             ((real_neg:real->real) ((real_of_num:num->real)1))
            ((_132976:num) + 1))
            ((real_div:real->real->real)
             ((real_pow:real->num->real) (x:real) (_132976:num))
            ((real_of_num:num->real)(_132976:num))))
      0))))
      ((real_inv:real->real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2)
       ((k:num) * ((m:num) + 1)))
      ((real_of_num:num->real)((m:num) + 1)))) [47]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [real_div; REAL_INV_0; REAL_MUL_RZERO])),3,6,46;
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((ln:real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       (x:real)))
      ((real_sub:real->real->real)
       ((psum:num#num->(num->real)->real) (0,1 + (m:num))
       (\(_132976:num).
            (real_mul:real->real->real)
            ((real_pow:real->num->real)
             ((real_neg:real->real) ((real_of_num:num->real)1))
            ((_132976:num) + 1))
            ((real_div:real->real->real)
             ((real_pow:real->num->real) (x:real) (_132976:num))
            ((real_of_num:num->real)(_132976:num)))))
      ((psum:num#num->(num->real)->real) (0,1)
      (\(_132976:num).
           (real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
           ((_132976:num) + 1))
           ((real_div:real->real->real)
            ((real_pow:real->num->real) (x:real) (_132976:num))
           ((real_of_num:num->real)(_132976:num))))))))
      ((real_inv:real->real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2)
       ((k:num) * ((m:num) + 1)))
      ((real_of_num:num->real)((m:num) + 1)))) [48]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV REAL_SUM_CONV)),3,6,47;
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((ln:real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       (x:real)))
      ((psum:num#num->(num->real)->real) (1,(m:num))
      (\(_132976:num).
           (real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
           ((_132976:num) + 1))
           ((real_div:real->real->real)
            ((real_pow:real->num->real) (x:real) (_132976:num))
           ((real_of_num:num->real)(_132976:num)))))))
      ((real_inv:real->real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2)
       ((k:num) * ((m:num) + 1)))
      ((real_of_num:num->real)((m:num) + 1)))) [49]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [SUM_DIFF]),3,6,48;
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((ln:real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       (x:real)))
      ((psum:num#num->(num->real)->real) (0 + 1,(m:num))
      (\(_132976:num).
           (real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
           ((_132976:num) + 1))
           ((real_div:real->real->real)
            ((real_pow:real->num->real) (x:real) (_132976:num))
           ((real_of_num:num->real)(_132976:num)))))))
      ((real_inv:real->real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2)
       ((k:num) * ((m:num) + 1)))
      ((real_of_num:num->real)((m:num) + 1)))) [50]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ADD_CLAUSES]),3,6,49;
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((ln:real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       (x:real)))
      ((psum:num#num->(num->real)->real) (0,(m:num))
      (\(i:num).
           (real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
           ((SUC:num->num) ((SUC:num->num) (i:num))))
           ((real_div:real->real->real)
            ((real_pow:real->num->real) (x:real)
            ((SUC:num->num) (i:num)))
           ((real_of_num:num->real)((SUC:num->num) (i:num))))))))
      ((real_inv:real->real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2)
       ((k:num) * (SUC:num->num) (m:num)))
      ((real_of_num:num->real)((SUC:num->num) (m:num))))) [51]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  INST [((parse_term \"1\"), (parse_term \"k:num\"))]\n    (SYM (SPEC_ALL SUM_REINDEX)) in\nREWRITE_TAC [ADD1; lemma]"),3,6,50;
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((ln:real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)1)
       (x:real)))
      ((psum:num#num->(num->real)->real) (0,(m:num))
      (\(i:num).
           (real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
           (i:num))
           ((real_div:real->real->real)
            ((real_pow:real->num->real) (x:real)
            ((SUC:num->num) (i:num)))
           ((real_of_num:num->real)((SUC:num->num) (i:num))))))))
      ((real_inv:real->real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2)
       ((k:num) * (SUC:num->num) (m:num)))
      ((real_of_num:num->real)((SUC:num->num) (m:num))))) [52] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "!i. --(&1) pow i = --(&1) pow (SUC(SUC i))")
  (fun th -> ONCE_REWRITE_TAC [th])),3,6,8,51;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),3,6,52;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_inv:real->real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2)
     ((k:num) * (SUC:num->num) (m:num)))
    ((real_of_num:num->real)((SUC:num->num) (m:num))))) [53]
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC
  [REAL_LT_INV_EQ; REAL_LT_MUL; REAL_POW_LT; REAL_OF_NUM_LT; LT_0; ARITH]),3;
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_neg:real->real) ((real_of_num:num->real)0)))
    ((real_inv:real->real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2)
     ((k:num) * (SUC:num->num) (m:num)))
    ((real_of_num:num->real)((SUC:num->num) (m:num))))) [54]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_ABS_NEG; REAL_ABS_0]),3,53;
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((ln:real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)0)))
    ((psum:num#num->(num->real)->real) (0,(m:num))
    (\(i:num). (real_of_num:num->real)0))))
    ((real_inv:real->real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2)
     ((k:num) * (SUC:num->num) (m:num)))
    ((real_of_num:num->real)((SUC:num->num) (m:num))))) [55]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SUM_0; REAL_ADD_RID; REAL_SUB_LZERO; LN_1]),3,54;
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((ln:real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)0)))
    ((psum:num#num->(num->real)->real) (0,(m:num))
    (\(i:num).
         (real_mul:real->real->real)
         ((real_pow:real->num->real)
          ((real_neg:real->real) ((real_of_num:num->real)1))
         (i:num))
         ((real_div:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)0)
          ((SUC:num->num) (i:num)))
         ((real_of_num:num->real)((SUC:num->num) (i:num))))))))
    ((real_inv:real->real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2)
     ((k:num) * (SUC:num->num) (m:num)))
    ((real_of_num:num->real)((SUC:num->num) (m:num))))) [56]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [real_pow; REAL_MUL_LZERO; REAL_MUL_RZERO; real_div]),3,55;
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) \/
    (real_of_num:num->real)0 = (x:real)
    ==> (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real)
         ((ln:real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)1)
         (x:real)))
        ((psum:num#num->(num->real)->real) (0,(m:num))
        (\(i:num).
             (real_mul:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             (i:num))
             ((real_div:real->real->real)
              ((real_pow:real->num->real) (x:real)
              ((SUC:num->num) (i:num)))
             ((real_of_num:num->real)((SUC:num->num) (i:num))))))))
        ((real_inv:real->real)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         ((k:num) * (SUC:num->num) (m:num)))
        ((real_of_num:num->real)((SUC:num->num) (m:num))))) [57]
      by MIZ3_HOL_BRANCHES [""] 2 (DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC ((o) SUBST1_TAC SYM))),3,5,56;
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real)
         ((ln:real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)1)
         (x:real)))
        ((psum:num#num->(num->real)->real) (0,(m:num))
        (\(i:num).
             (real_mul:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             (i:num))
             ((real_div:real->real->real)
              ((real_pow:real->num->real) (x:real)
              ((SUC:num->num) (i:num)))
             ((real_of_num:num->real)((SUC:num->num) (i:num))))))))
        ((real_inv:real->real)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         ((k:num) * (SUC:num->num) (m:num)))
        ((real_of_num:num->real)((SUC:num->num) (m:num))))) [58]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_LE_LT]),3,57;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "&0 <= x")),4,3,58;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Leading from the summation to the actual function.                        *)
(* ------------------------------------------------------------------------- *)

let APPROX_LEMMA1 = Miz3_inline.prove
 (`abs(f(x:real) - sum(0,m) (\i. P i x)) < inv(&2 pow (n + 2)) /\
   abs(u - &2 pow (n + e + 2) * sum(0,m) (\i. P i x)) <= &k * &m /\
   &k * &m <= &2 pow e /\
   abs(s * &2 pow (e + 2) - u) <= &2 pow (e + 1)
   ==> abs(s - &2 pow n * f(x)) < &1`,
  ("@binding:Library/calc_real.ml:1577:4:APPROX_LEMMA1:0", {miz|parameter P be num->real->real;
parameter k m e n be num;
parameter u s x be real;
parameter f be real->real;
abs (f x - sum (0,m) (\i. P i x)) < inv (&2 pow (n + 2)) /\
abs (u - &2 pow (n + e + 2) * sum (0,m) (\i. P i x)) <= &k * &m /\
&k * &m <= &2 pow e /\
abs (s * &2 pow (e + 2) - u) <= &2 pow (e + 1)
==> abs (s - &2 pow n * f x) < &1
proof
  assume abs (f x - sum (0,m) (\i. P i x)) < inv (&2 pow (n + 2)) /\
  abs (u - &2 pow (n + e + 2) * sum (0,m) (\i. P i x)) <= &k * &m /\
  &k * &m <= &2 pow e /\
  abs (s * &2 pow (e + 2) - u) <= &2 pow (e + 1) [hyp];
  exists x'. &0 < x' /\ x' * abs (s - &2 pow n * f x) < x' * &1 [sufficient]
  proof
    take &2 pow (n + e + 2);
    exists b.
        abs (s * &2 pow (n + e + 2) - b) +
        abs (b - (&2 pow n * f x) * &2 pow (n + e + 2)) <
        &2 pow (n + e + 2) [sufficient5]
    proof
      take &2 pow n * u;
      abs (s * &2 pow (n + e + 2) - &2 pow n * u) <= &2 pow (n + e + 1) /\
      abs (&2 pow n * u - (&2 pow n * f x) * &2 pow (n + e + 2)) <
      &2 pow (n + e + 1) [sufficient8]
      proof
        thus abs (s * &2 pow (n + e + 2) - &2 pow n * u) <= &2 pow (n + e + 1)
        proof
          &0 < &2 pow n [sufficient45] by REWRITE_TAC [REAL_LT_POW2];
          &0 <= &2 pow n [sufficient44] by MATCH_MP_TAC REAL_LT_IMP_LE, sufficient45;
          &0 <= &2 pow n /\ abs (s * &2 pow (e + 2) - u) <= &2 pow (e + 1) [sufficient43] by ASM_REWRITE_TAC [], hyp, sufficient44;
          &0 <= &2 pow n /\ abs (&2 pow (e + 2) * s - u) <= &2 pow (e + 1) [sufficient42] by ONCE_REWRITE_TAC [REAL_MUL_SYM], sufficient43;
          &2 pow n * abs (&2 pow (e + 2) * s - u) <= &2 pow n * &2 pow (e + 1) [sufficient41] by MATCH_MP_TAC REAL_LE_LMUL, sufficient42;
          abs (&2 pow n * (&2 pow (e + 2) * s - u)) <= &2 pow n * &2 pow (e + 1) [sufficient40] by REWRITE_TAC [GSYM REAL_ABS_LEMMA], sufficient41;
          abs ((&2 pow n * &2 pow (e + 2)) * s - &2 pow n * u) <=
          &2 pow n * &2 pow (e + 1) [sufficient39] by REWRITE_TAC [GSYM REAL_MUL_ASSOC; GSYM REAL_SUB_LDISTRIB], sufficient40;
          abs (s * &2 pow n * &2 pow (e + 2) - &2 pow n * u) <=
          &2 pow n * &2 pow (e + 1) [sufficient38] by GEN_REWRITE_TAC ((o) ((o) LAND_CONV RAND_CONV) LAND_CONV) [REAL_MUL_SYM], hyp, sufficient39;
        qed by ONCE_REWRITE_TAC [REAL_POW_ADD], sufficient38;
        thus abs (&2 pow n * u - (&2 pow n * f x) * &2 pow (n + e + 2)) <
        &2 pow (n + e + 1)
        proof
          exists b.
              abs (u - b) + abs (b - &2 pow (n + e + 2) * f x) < &2 pow (e + 1) [sufficient15]
          proof
            take &2 pow (n + e + 2) * sum (0,m) (\i. P i x);
            abs (u - &2 pow (n + e + 2) * sum (0,m) (\i. P i x)) <= &2 pow e /\
            abs
            (&2 pow (n + e + 2) * sum (0,m) (\i. P i x) - &2 pow (n + e + 2) * f x) <
            &2 pow e [sufficient19]
            proof
              thus abs (u - &2 pow (n + e + 2) * sum (0,m) (\i. P i x)) <= &2 pow e
              proof
                exists y.
                    abs (u - &2 pow (n + e + 2) * sum (0,m) (\i. P i x)) <= y /\
                    y <= &2 pow e [sufficient37]
                proof
                  take &k * &m;
                qed by ASM_REWRITE_TAC [], hyp;
              qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient37;
              thus abs
              (&2 pow (n + e + 2) * sum (0,m) (\i. P i x) - &2 pow (n + e + 2) * f x) <
              &2 pow e
              proof
                exists x'.
                    &0 < x' /\
                    x' * &2 pow (n + 2) * abs (sum (0,m) (\i. P i x) - f x) < x' * &1 [sufficient29]
                proof
                  take inv (&2 pow (n + 2));
                  ~(&2 = &0) \/ n + 2 = 0 [sufficient36] by (DISJ1_TAC THEN REAL_ARITH_TAC), hyp;
                  ~(&2 = &0 /\ ~(n + 2 = 0)) [sufficient35] by REWRITE_TAC [DE_MORGAN_THM], sufficient36;
                  ~(&2 pow (n + 2) = &0) [sufficient34] by REWRITE_TAC [REAL_POW_EQ_0], sufficient35;
                  inv (&2 pow (n + 2)) * &2 pow (n + 2) = &1 [sufficient33] by MATCH_MP_TAC REAL_MUL_LINV, sufficient34;
                  (inv (&2 pow (n + 2)) * &2 pow (n + 2)) *
                  abs (f x - sum (0,m) (\i. P i x)) <
                  inv (&2 pow (n + 2)) [sufficient32] by SUBGOAL_THEN `inv(&2 pow (n + 2)) * &2 pow (n + 2) = &1`
                    (fun th -> ASM_REWRITE_TAC [th; REAL_MUL_LID]), hyp, sufficient33;
                  (inv (&2 pow (n + 2)) * &2 pow (n + 2)) *
                  abs (sum (0,m) (\i. P i x) - f x) <
                  inv (&2 pow (n + 2)) [sufficient31] by ONCE_REWRITE_TAC [REAL_ABS_SUB], sufficient32;
                  inv (&2 pow (n + 2)) *
                  &2 pow (n + 2) *
                  abs (sum (0,m) (\i. P i x) - f x) <
                  inv (&2 pow (n + 2)) * &1 [sufficient30] by REWRITE_TAC [REAL_MUL_RID; REAL_MUL_ASSOC], sufficient31;
                qed by REWRITE_TAC [REAL_LT_INV_EQ; REAL_LT_POW2], sufficient30;
                &2 pow (n + 2) * abs (sum (0,m) (\i. P i x) - f x) < &1 [sufficient28] by MATCH_MP_TAC REAL_LT_LCANCEL_IMP, sufficient29;
                &2 pow (2 + n) * abs (sum (0,m) (\i. P i x) - f x) < &1 [sufficient27] by ONCE_REWRITE_TAC [ADD_SYM], sufficient28;
                &0 < &2 pow e /\
                &2 pow (2 + n) * abs (sum (0,m) (\i. P i x) - f x) < &1 [sufficient26] by REWRITE_TAC [REAL_LT_POW2], sufficient27;
                &2 pow e * &2 pow (2 + n) * abs (sum (0,m) (\i. P i x) - f x) <
                &2 pow e * &1 [sufficient25] by MATCH_MP_TAC REAL_LT_LMUL, sufficient26;
                &2 pow e * &2 pow (2 + n) * abs (sum (0,m) (\i. P i x) - f x) <
                &2 pow e [sufficient24] by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID], hyp, sufficient25;
                (&2 pow e * &2 pow (2 + n)) * abs (sum (0,m) (\i. P i x) - f x) <
                &2 pow e [sufficient23] by REWRITE_TAC [GSYM REAL_MUL_ASSOC], sufficient24;
                &2 pow (e + 2 + n) * abs (sum (0,m) (\i. P i x) - f x) < &2 pow e [sufficient22] by ONCE_REWRITE_TAC [REAL_POW_ADD], sufficient23;
                &2 pow ((e + 2) + n) * abs (sum (0,m) (\i. P i x) - f x) < &2 pow e [sufficient21] by REWRITE_TAC [GSYM ADD_ASSOC], sufficient22;
                &2 pow (n + e + 2) * abs (sum (0,m) (\i. P i x) - f x) < &2 pow e [sufficient20] by ONCE_REWRITE_TAC [ADD_SYM], sufficient21;
              qed by REWRITE_TAC [GSYM REAL_SUB_LDISTRIB; GSYM REAL_ABS_LEMMA], sufficient20;
            end;
            abs (u - &2 pow (n + e + 2) * sum (0,m) (\i. P i x)) +
            abs
            (&2 pow (n + e + 2) * sum (0,m) (\i. P i x) - &2 pow (n + e + 2) * f x) <
            &2 pow e + &2 pow e [sufficient18] by MATCH_MP_TAC REAL_LET_ADD2, sufficient19;
            abs (u - &2 pow (n + e + 2) * sum (0,m) (\i. P i x)) +
            abs
            (&2 pow (n + e + 2) * sum (0,m) (\i. P i x) - &2 pow (n + e + 2) * f x) <
            &2 pow 1 * &2 pow e [sufficient17] by REWRITE_TAC [REAL_POW_1; REAL_MUL_2], sufficient18;
            abs (u - &2 pow (n + e + 2) * sum (0,m) (\i. P i x)) +
            abs
            (&2 pow (n + e + 2) * sum (0,m) (\i. P i x) - &2 pow (n + e + 2) * f x) <
            &2 pow e * &2 pow 1 [sufficient16] by GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM], hyp, sufficient17;
          qed by GEN_REWRITE_TAC RAND_CONV [REAL_POW_ADD], hyp, sufficient16;
          abs (u - &2 pow (n + e + 2) * f x) < &2 pow (e + 1) [sufficient14] by (o) MATCH_MP_TAC GEN_ALL
            (REAL_ARITH `abs(a - b) + abs(b - c) < d ==> abs(a - c) < d`), hyp, sufficient15;
          abs (u - f x * &2 pow (n + e + 2)) < &2 pow (e + 1) [sufficient13] by ONCE_REWRITE_TAC [REAL_MUL_SYM], sufficient14;
          &0 < &2 pow n /\ abs (u - f x * &2 pow (n + e + 2)) < &2 pow (e + 1) [sufficient12] by REWRITE_TAC [REAL_LT_POW2], sufficient13;
          &2 pow n * abs (u - f x * &2 pow (n + e + 2)) <
          &2 pow n * &2 pow (e + 1) [sufficient11] by MATCH_MP_TAC REAL_LT_LMUL, sufficient12;
          abs (&2 pow n * (u - f x * &2 pow (n + e + 2))) <
          &2 pow n * &2 pow (e + 1) [sufficient10] by REWRITE_TAC [GSYM REAL_ABS_LEMMA], sufficient11;
          abs (&2 pow n * (u - f x * &2 pow (n + e + 2))) < &2 pow (n + e + 1) [sufficient9] by GEN_REWRITE_TAC RAND_CONV [REAL_POW_ADD], hyp, sufficient10;
        qed by REWRITE_TAC [GSYM REAL_MUL_ASSOC; GSYM REAL_SUB_LDISTRIB], sufficient9;
      end;
      abs (s * &2 pow (n + e + 2) - &2 pow n * u) +
      abs (&2 pow n * u - (&2 pow n * f x) * &2 pow (n + e + 2)) <
      &2 pow (n + e + 1) + &2 pow (n + e + 1) [sufficient7] by MATCH_MP_TAC REAL_LET_ADD2, sufficient8;
      abs (s * &2 pow (n + e + 2) - &2 pow n * u) +
      abs (&2 pow n * u - (&2 pow n * f x) * &2 pow (n + e + 2)) <
      &2 pow (n + e + SUC 1) [sufficient6] by REWRITE_TAC [ADD_CLAUSES; real_pow; REAL_MUL_2], sufficient7;
    qed by CONV_TAC (funpow 4 RAND_CONV num_CONV), hyp, sufficient6;
    abs (s * &2 pow (n + e + 2) - (&2 pow n * f x) * &2 pow (n + e + 2)) <
    &2 pow (n + e + 2) [sufficient4] by (o) MATCH_MP_TAC GEN_ALL
      (REAL_ARITH `abs(a - b) + abs(b - c) < d ==> abs(a - c) < d`), hyp, sufficient5;
    abs (&2 pow (n + e + 2) * s - &2 pow (n + e + 2) * &2 pow n * f x) <
    &2 pow (n + e + 2) [sufficient3] by ONCE_REWRITE_TAC [REAL_MUL_SYM], sufficient4;
    &2 pow (n + e + 2) * abs (s - &2 pow n * f x) < &2 pow (n + e + 2) * &1 [sufficient2] by REWRITE_TAC [REAL_ABS_LEMMA; REAL_SUB_LDISTRIB; REAL_MUL_RID], sufficient3;
  qed by REWRITE_TAC [REAL_LT_POW2], sufficient2;
qed by MATCH_MP_TAC REAL_LT_LCANCEL_IMP, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Approximation theorems.                                                   *)
(* ------------------------------------------------------------------------- *)

let APPROX_EXP = Miz3_inline.prove
 (`(n + e + 2 = p) /\
   &3 * &2 pow (n + 2) <= &(FACT m) /\
   &2 * &m <= &2 pow e /\
   abs(x) <= &1 /\
   abs(s - &2 pow p * x) < &1 /\
   (t(0) = &2 pow p) /\
   (!k. SUC k < m ==>
                &2 * abs(t(SUC k) * &2 pow p * &(SUC k) - s * t(k))
                <= &2 pow p * &(SUC k)) /\
   abs(u * &2 pow (e + 2) - sum(0,m) t) <= &2 pow (e + 1)
   ==> abs(u - &2 pow n * exp(x)) < &1`,
  ("@binding:Library/calc_real.ml:1635:4:APPROX_EXP:0", {miz|parameter s u x be real;
parameter p m e n be num;
parameter t be num->real;
(n:num) + (e:num) + 2 = (p:num) /\
(real_le:real->real->bool)
((real_mul:real->real->real) ((real_of_num:num->real)3)
((real_pow:real->num->real) ((real_of_num:num->real)2) ((n:num) + 2)))
((real_of_num:num->real)((FACT:num->num) (m:num))) /\
(real_le:real->real->bool)
((real_mul:real->real->real) ((real_of_num:num->real)2)
((real_of_num:num->real)(m:num)))
((real_pow:real->num->real) ((real_of_num:num->real)2) (e:num)) /\
(real_le:real->real->bool) ((real_abs:real->real) (x:real))
((real_of_num:num->real)1) /\
(real_lt:real->real->bool)
((real_abs:real->real)
((real_sub:real->real->real) (s:real)
((real_mul:real->real->real)
 ((real_pow:real->num->real) ((real_of_num:num->real)2) (p:num))
(x:real))))
((real_of_num:num->real)1) /\
(t:num->real) 0 =
(real_pow:real->num->real) ((real_of_num:num->real)2) (p:num) /\
(!(k:num).
     (SUC:num->num) (k:num) < (m:num)
     ==> (real_le:real->real->bool)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((real_abs:real->real)
         ((real_sub:real->real->real)
          ((real_mul:real->real->real)
           ((t:num->real) ((SUC:num->num) (k:num)))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (p:num))
          ((real_of_num:num->real)((SUC:num->num) (k:num)))))
         ((real_mul:real->real->real) (s:real) ((t:num->real) (k:num))))))
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (p:num))
         ((real_of_num:num->real)((SUC:num->num) (k:num))))) /\
(real_le:real->real->bool)
((real_abs:real->real)
((real_sub:real->real->real)
 ((real_mul:real->real->real) (u:real)
 ((real_pow:real->num->real) ((real_of_num:num->real)2) ((e:num) + 2)))
((psum:num#num->(num->real)->real) (0,(m:num)) (t:num->real))))
((real_pow:real->num->real) ((real_of_num:num->real)2) ((e:num) + 1))
==> (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (u:real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((exp:real->real) (x:real)))))
    ((real_of_num:num->real)1) [1]
proof
  (real_le:real->real->bool)
  ((real_abs:real->real)
  ((real_sub:real->real->real)
   ((real_mul:real->real->real) (u:real)
   ((real_pow:real->num->real) ((real_of_num:num->real)2)
   ((e:num) + 2)))
  ((psum:num#num->(num->real)->real) (0,(m:num)) (t:num->real))))
  ((real_pow:real->num->real) ((real_of_num:num->real)2) ((e:num) + 1))
  ==> (!(k:num).
           (SUC:num->num) (k:num) < (m:num)
           ==> (real_le:real->real->bool)
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_abs:real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real)
                 ((t:num->real) ((SUC:num->num) (k:num)))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (p:num))
                ((real_of_num:num->real)((SUC:num->num) (k:num)))))
               ((real_mul:real->real->real) (s:real)
               ((t:num->real) (k:num))))))
               ((real_mul:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (p:num))
               ((real_of_num:num->real)((SUC:num->num) (k:num)))))
  ==> (t:num->real) 0 =
      (real_pow:real->num->real) ((real_of_num:num->real)2) (p:num)
  ==> (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (s:real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (p:num))
      (x:real))))
      ((real_of_num:num->real)1)
  ==> (real_le:real->real->bool) ((real_abs:real->real) (x:real))
      ((real_of_num:num->real)1)
  ==> (real_le:real->real->bool)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_of_num:num->real)(m:num)))
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (e:num))
  ==> (real_le:real->real->bool)
      ((real_mul:real->real->real) ((real_of_num:num->real)3)
      ((real_pow:real->num->real) ((real_of_num:num->real)2)
      ((n:num) + 2)))
      ((real_of_num:num->real)((FACT:num->num) (m:num)))
  ==> (n:num) + (e:num) + 2 = (p:num)
  ==> (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (u:real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((exp:real->real) (x:real)))))
      ((real_of_num:num->real)1) [2]
  proof
    assume (real_le:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) (u:real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            ((e:num) + 2)))
           ((psum:num#num->(num->real)->real) (0,(m:num))
           (t:num->real))))
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           ((e:num) + 1)) [3];
    assume !(k:num).
               (SUC:num->num) (k:num) < (m:num)
               ==> (real_le:real->real->bool)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real)
                    ((real_mul:real->real->real)
                     ((t:num->real) ((SUC:num->num) (k:num)))
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)2)
                     (p:num))
                    ((real_of_num:num->real)((SUC:num->num) (k:num)))))
                   ((real_mul:real->real->real) (s:real)
                   ((t:num->real) (k:num))))))
                   ((real_mul:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    (p:num))
                   ((real_of_num:num->real)((SUC:num->num) (k:num)))) [4];
    assume (t:num->real) 0 =
           (real_pow:real->num->real) ((real_of_num:num->real)2)
           (p:num) [5];
    assume (real_lt:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (s:real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (p:num))
           (x:real))))
           ((real_of_num:num->real)1) [6];
    assume (real_le:real->real->bool) ((real_abs:real->real) (x:real))
           ((real_of_num:num->real)1) [7];
    assume (real_le:real->real->bool)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_of_num:num->real)(m:num)))
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (e:num)) [8];
    assume (real_le:real->real->bool)
           ((real_mul:real->real->real) ((real_of_num:num->real)3)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           ((n:num) + 2)))
           ((real_of_num:num->real)((FACT:num->num) (m:num))) [9];
    assume (n:num) + (e:num) + 2 = (p:num) [10];
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((exp:real->real) (x:real))
    ((psum:num#num->(num->real)->real) (0,(m:num))
    (\(i:num).
         (real_div:real->real->real)
         ((real_pow:real->num->real) (x:real) (i:num))
         ((real_of_num:num->real)((FACT:num->num) (i:num)))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)3)
    ((real_inv:real->real)
    ((real_of_num:num->real)((FACT:num->num) (m:num))))) [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TAYLOR_EXP),10,9,8,7,6,5,4,3,7;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_of_num:num->real)3) [12]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),10,9,8,7,6,5,4,3;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_of_num:num->real)3) /\
    (real_le:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)3)
    ((real_pow:real->num->real) ((real_of_num:num->real)2)
    ((n:num) + 2)))
    ((real_mul:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)((FACT:num->num) (m:num)))) [13]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_LID]),10,9,8,7,6,5,4,3,12;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_of_num:num->real)3) /\
    (real_le:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)3)
    ((real_pow:real->num->real) ((real_of_num:num->real)2)
    ((n:num) + 2)))
    ((real_mul:real->real->real)
     ((real_mul:real->real->real) ((real_of_num:num->real)3)
     ((real_inv:real->real) ((real_of_num:num->real)3)))
    ((real_of_num:num->real)((FACT:num->num) (m:num)))) [14]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MATCH_MP REAL_MUL_RINV (REAL_ARITH (parse_term "~(&3 = &0)"))]),10,9,8,7,6,5,4,3,13;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_of_num:num->real)3) /\
    (real_le:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)3)
    ((real_pow:real->num->real) ((real_of_num:num->real)2)
    ((n:num) + 2)))
    ((real_mul:real->real->real) ((real_of_num:num->real)3)
    ((real_mul:real->real->real)
     ((real_inv:real->real) ((real_of_num:num->real)3))
    ((real_of_num:num->real)((FACT:num->num) (m:num))))) [15]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_ASSOC]),10,9,8,7,6,5,4,3,14;
    ?(x:real).
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
        (real_le:real->real->bool)
        ((real_mul:real->real->real) (x:real)
        ((real_pow:real->num->real) ((real_of_num:num->real)2)
        ((n:num) + 2)))
        ((real_mul:real->real->real) (x:real)
        ((real_mul:real->real->real)
         ((real_inv:real->real) ((real_of_num:num->real)3))
        ((real_of_num:num->real)((FACT:num->num) (m:num))))) [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&3")),10,9,8,7,6,5,4,3,15;
    (real_le:real->real->bool)
    ((real_pow:real->num->real) ((real_of_num:num->real)2)
    ((n:num) + 2))
    ((real_mul:real->real->real)
     ((real_inv:real->real) ((real_of_num:num->real)3))
    ((real_of_num:num->real)((FACT:num->num) (m:num)))) [17]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LCANCEL_IMP),10,9,8,7,6,5,4,3,16;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_pow:real->num->real) ((real_of_num:num->real)2)
    ((n:num) + 2)) /\
    (real_le:real->real->bool)
    ((real_pow:real->num->real) ((real_of_num:num->real)2)
    ((n:num) + 2))
    ((real_mul:real->real->real)
     ((real_inv:real->real) ((real_of_num:num->real)3))
    ((real_of_num:num->real)((FACT:num->num) (m:num)))) [18]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_LT_POW2]),10,9,8,7,6,5,4,3,17;
    (real_le:real->real->bool)
    ((real_inv:real->real)
    ((real_mul:real->real->real)
     ((real_inv:real->real) ((real_of_num:num->real)3))
    ((real_of_num:num->real)((FACT:num->num) (m:num)))))
    ((real_inv:real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2)
    ((n:num) + 2))) [19]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),10,9,8,7,6,5,4,3,18;
    (real_le:real->real->bool)
    ((real_mul:real->real->real)
     ((real_inv:real->real)
     ((real_inv:real->real) ((real_of_num:num->real)3)))
    ((real_inv:real->real)
    ((real_of_num:num->real)((FACT:num->num) (m:num)))))
    ((real_inv:real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2)
    ((n:num) + 2))) [20]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_INV_MUL]),10,9,8,7,6,5,4,3,19;
    (real_le:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)3)
    ((real_inv:real->real)
    ((real_of_num:num->real)((FACT:num->num) (m:num)))))
    ((real_inv:real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2)
    ((n:num) + 2))) [21]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBST1_TAC (SYM (SPEC (parse_term "&3") REAL_INV_INV))),10,9,8,7,6,5,4,3,20;
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((exp:real->real) (x:real))
    ((psum:num#num->(num->real)->real) (0,(m:num))
    (\(i:num).
         (real_div:real->real->real)
         ((real_pow:real->num->real) (x:real) (i:num))
         ((real_of_num:num->real)((FACT:num->num) (i:num)))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)3)
    ((real_inv:real->real)
    ((real_of_num:num->real)((FACT:num->num) (m:num))))) /\
    (real_le:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)3)
    ((real_inv:real->real)
    ((real_of_num:num->real)((FACT:num->num) (m:num)))))
    ((real_inv:real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2)
    ((n:num) + 2))) [22]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),10,9,8,7,6,5,4,3,11,21;
    ?(y:real).
        (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((exp:real->real) (x:real))
        ((psum:num#num->(num->real)->real) (0,(m:num))
        (\(i:num).
             (real_div:real->real->real)
             ((real_pow:real->num->real) (x:real) (i:num))
             ((real_of_num:num->real)((FACT:num->num) (i:num)))))))
        (y:real) /\
        (real_le:real->real->bool) (y:real)
        ((real_inv:real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)2)
        ((n:num) + 2))) [23]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&3 * inv(&(FACT m))")),10,9,8,7,6,5,4,3,22;
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((exp:real->real) (x:real))
    ((psum:num#num->(num->real)->real) (0,(m:num))
    (\(i:num).
         (real_div:real->real->real)
         ((real_pow:real->num->real) (x:real) (i:num))
         ((real_of_num:num->real)((FACT:num->num) (i:num)))))))
    ((real_inv:real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2)
    ((n:num) + 2))) [24]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LTE_TRANS),10,9,8,7,6,5,4,3,23;
    (real_le:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_of_num:num->real)1) /\
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (s:real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (p:num))
    (x:real))))
    ((real_of_num:num->real)1) /\
    (t:num->real) 0 =
    (real_pow:real->num->real) ((real_of_num:num->real)2) (p:num) /\
    (!(k:num).
         (SUC:num->num) (k:num) < (m:num)
         ==> (real_le:real->real->bool)
             ((real_mul:real->real->real) ((real_of_num:num->real)2)
             ((real_abs:real->real)
             ((real_sub:real->real->real)
              ((real_mul:real->real->real)
               ((t:num->real) ((SUC:num->num) (k:num)))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (p:num))
              ((real_of_num:num->real)((SUC:num->num) (k:num)))))
             ((real_mul:real->real->real) (s:real)
             ((t:num->real) (k:num))))))
             ((real_mul:real->real->real)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (p:num))
             ((real_of_num:num->real)((SUC:num->num) (k:num))))) [25]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),10,9,8,7,6,5,4,3;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((psum:num#num->(num->real)->real) (0,(m:num)) (t:num->real))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (p:num))
    ((psum:num#num->(num->real)->real) (0,(m:num))
    (\(i:num).
         (real_div:real->real->real)
         ((real_pow:real->num->real) (x:real) (i:num))
         ((real_of_num:num->real)((FACT:num->num) (i:num))))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)(m:num))) [26]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC STEPS_EXP),10,9,8,7,6,5,4,3,25;
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((exp:real->real) (x:real))
    ((psum:num#num->(num->real)->real) (0,(m:num))
    (\(i:num).
         (real_div:real->real->real)
         ((real_pow:real->num->real) (x:real) (i:num))
         ((real_of_num:num->real)((FACT:num->num) (i:num)))))))
    ((real_inv:real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2)
    ((n:num) + 2))) /\
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((psum:num#num->(num->real)->real) (0,(m:num)) (t:num->real))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (p:num))
    ((psum:num#num->(num->real)->real) (0,(m:num))
    (\(i:num).
         (real_div:real->real->real)
         ((real_pow:real->num->real) (x:real) (i:num))
         ((real_of_num:num->real)((FACT:num->num) (i:num))))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)(m:num))) [27]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),10,9,8,7,6,5,4,3,24,26;
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) ((exp:real->real) (x:real))
    ((psum:num#num->(num->real)->real) (0,(m:num))
    (\(i:num).
         (\(i:num) (x:real).
              (real_div:real->real->real)
              ((real_pow:real->num->real) (x:real) (i:num))
              ((real_of_num:num->real)((FACT:num->num) (i:num))))
         (i:num)
         (x:real)))))
    ((real_inv:real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2)
    ((n:num) + 2))) /\
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((psum:num#num->(num->real)->real) (0,(m:num)) (t:num->real))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2)
     ((n:num) + (e:num) + 2))
    ((psum:num#num->(num->real)->real) (0,(m:num))
    (\(i:num).
         (\(i:num) (x:real).
              (real_div:real->real->real)
              ((real_pow:real->num->real) (x:real) (i:num))
              ((real_of_num:num->real)((FACT:num->num) (i:num))))
         (i:num)
         (x:real))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)(m:num))) /\
    (real_le:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)(m:num)))
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (e:num)) /\
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) (u:real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2)
     ((e:num) + 2)))
    ((psum:num#num->(num->real)->real) (0,(m:num)) (t:num->real))))
    ((real_pow:real->num->real) ((real_of_num:num->real)2)
    ((e:num) + 1)) [28]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [BETA_THM])),10,9,8,7,6,5,4,3,27;
    ?(P:num->real->real) (k:num) (m:num) (u':real) (e:num).
        (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) ((exp:real->real) (x:real))
        ((psum:num#num->(num->real)->real) (0,(m:num))
        (\(i:num). (P:num->real->real) (i:num) (x:real)))))
        ((real_inv:real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)2)
        ((n:num) + 2))) /\
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (u':real)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         ((n:num) + (e:num) + 2))
        ((psum:num#num->(num->real)->real) (0,(m:num))
        (\(i:num). (P:num->real->real) (i:num) (x:real))))))
        ((real_mul:real->real->real) ((real_of_num:num->real)(k:num))
        ((real_of_num:num->real)(m:num))) /\
        (real_le:real->real->bool)
        ((real_mul:real->real->real) ((real_of_num:num->real)(k:num))
        ((real_of_num:num->real)(m:num)))
        ((real_pow:real->num->real) ((real_of_num:num->real)2) (e:num)) /\
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) (u:real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         ((e:num) + 2)))
        (u':real)))
        ((real_pow:real->num->real) ((real_of_num:num->real)2)
        ((e:num) + 1)) [29] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "\\i x. x pow i / &(FACT i)";
  parse_term "2";
  parse_term "m:num";
  parse_term "sum(0,m) t";
  parse_term "e:num"]),10,9,8,7,6,5,4,3,28;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (GEN_ALL APPROX_LEMMA1)),10,9,8,7,6,5,4,3,29;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let APPROX_LN = Miz3_inline.prove
 (`~(k = 0) /\
   (n + e + 2 = p) /\
   &2 pow (n + 2) <= &2 pow (k * SUC m) * &(SUC m) /\
   &3 * &m <= &2 pow e /\
   (&0 <= x /\ x <= inv(&2 pow k)) /\
   abs(s - &2 pow p * --x) < &1 /\
   (t(0) = --s) /\
   (!k. SUC k < m ==>
                &2 * abs(t(SUC k) * &2 pow p * &(SUC(SUC k)) -
                         &(SUC k) * s * t(k))
                <= &2 pow p * &(SUC(SUC k))) /\
   abs(u * &2 pow (e + 2) - sum(0,m) t) <= &2 pow (e + 1)
   ==> abs(u - &2 pow n * ln(&1 + x)) < &1`,
  ("@binding:Library/calc_real.ml:1663:4:APPROX_LN:0", {miz|parameter k p m e n be num;
parameter s u x be real;
parameter t be num->real;
~((k:num) = 0) /\
(n:num) + (e:num) + 2 = (p:num) /\
(real_le:real->real->bool)
((real_pow:real->num->real) ((real_of_num:num->real)2) ((n:num) + 2))
((real_mul:real->real->real)
 ((real_pow:real->num->real) ((real_of_num:num->real)2)
 ((k:num) * (SUC:num->num) (m:num)))
((real_of_num:num->real)((SUC:num->num) (m:num)))) /\
(real_le:real->real->bool)
((real_mul:real->real->real) ((real_of_num:num->real)3)
((real_of_num:num->real)(m:num)))
((real_pow:real->num->real) ((real_of_num:num->real)2) (e:num)) /\
((real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
 (real_le:real->real->bool) (x:real)
 ((real_inv:real->real)
 ((real_pow:real->num->real) ((real_of_num:num->real)2) (k:num)))) /\
(real_lt:real->real->bool)
((real_abs:real->real)
((real_sub:real->real->real) (s:real)
((real_mul:real->real->real)
 ((real_pow:real->num->real) ((real_of_num:num->real)2) (p:num))
((real_neg:real->real) (x:real)))))
((real_of_num:num->real)1) /\
(t:num->real) 0 = (real_neg:real->real) (s:real) /\
(!(k:num).
     (SUC:num->num) (k:num) < (m:num)
     ==> (real_le:real->real->bool)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((real_abs:real->real)
         ((real_sub:real->real->real)
          ((real_mul:real->real->real)
           ((t:num->real) ((SUC:num->num) (k:num)))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (p:num))
          ((real_of_num:num->real)((SUC:num->num)
                                  ((SUC:num->num) (k:num))))))
         ((real_mul:real->real->real)
          ((real_of_num:num->real)((SUC:num->num) (k:num)))
         ((real_mul:real->real->real) (s:real) ((t:num->real) (k:num)))))))
         ((real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (p:num))
         ((real_of_num:num->real)((SUC:num->num)
                                 ((SUC:num->num) (k:num)))))) /\
(real_le:real->real->bool)
((real_abs:real->real)
((real_sub:real->real->real)
 ((real_mul:real->real->real) (u:real)
 ((real_pow:real->num->real) ((real_of_num:num->real)2) ((e:num) + 2)))
((psum:num#num->(num->real)->real) (0,(m:num)) (t:num->real))))
((real_pow:real->num->real) ((real_of_num:num->real)2) ((e:num) + 1))
==> (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (u:real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    ((ln:real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)1) (x:real))))))
    ((real_of_num:num->real)1) [1]
proof
  (real_le:real->real->bool)
  ((real_abs:real->real)
  ((real_sub:real->real->real)
   ((real_mul:real->real->real) (u:real)
   ((real_pow:real->num->real) ((real_of_num:num->real)2)
   ((e:num) + 2)))
  ((psum:num#num->(num->real)->real) (0,(m:num)) (t:num->real))))
  ((real_pow:real->num->real) ((real_of_num:num->real)2) ((e:num) + 1))
  ==> (!(k:num).
           (SUC:num->num) (k:num) < (m:num)
           ==> (real_le:real->real->bool)
               ((real_mul:real->real->real) ((real_of_num:num->real)2)
               ((real_abs:real->real)
               ((real_sub:real->real->real)
                ((real_mul:real->real->real)
                 ((t:num->real) ((SUC:num->num) (k:num)))
                ((real_mul:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)2)
                 (p:num))
                ((real_of_num:num->real)((SUC:num->num)
                                        ((SUC:num->num) (k:num))))))
               ((real_mul:real->real->real)
                ((real_of_num:num->real)((SUC:num->num) (k:num)))
               ((real_mul:real->real->real) (s:real)
               ((t:num->real) (k:num)))))))
               ((real_mul:real->real->real)
                ((real_pow:real->num->real) ((real_of_num:num->real)2)
                (p:num))
               ((real_of_num:num->real)((SUC:num->num)
                                       ((SUC:num->num) (k:num))))))
  ==> (t:num->real) 0 = (real_neg:real->real) (s:real)
  ==> (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (s:real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (p:num))
      ((real_neg:real->real) (x:real)))))
      ((real_of_num:num->real)1)
  ==> (real_le:real->real->bool) (x:real)
      ((real_inv:real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (k:num)))
  ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
  ==> (real_le:real->real->bool)
      ((real_mul:real->real->real) ((real_of_num:num->real)3)
      ((real_of_num:num->real)(m:num)))
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (e:num))
  ==> (real_le:real->real->bool)
      ((real_pow:real->num->real) ((real_of_num:num->real)2)
      ((n:num) + 2))
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2)
       ((k:num) * (SUC:num->num) (m:num)))
      ((real_of_num:num->real)((SUC:num->num) (m:num))))
  ==> (n:num) + (e:num) + 2 = (p:num)
  ==> ~((k:num) = 0)
  ==> (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (u:real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      ((ln:real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)1) (x:real))))))
      ((real_of_num:num->real)1) [2]
  proof
    assume (real_le:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real)
            ((real_mul:real->real->real) (u:real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            ((e:num) + 2)))
           ((psum:num#num->(num->real)->real) (0,(m:num))
           (t:num->real))))
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           ((e:num) + 1)) [3];
    assume !(k:num).
               (SUC:num->num) (k:num) < (m:num)
               ==> (real_le:real->real->bool)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real)
                    ((real_mul:real->real->real)
                     ((t:num->real) ((SUC:num->num) (k:num)))
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)2)
                     (p:num))
                    ((real_of_num:num->real)((SUC:num->num)
                                            ((SUC:num->num) (k:num))))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)((SUC:num->num) (k:num)))
                   ((real_mul:real->real->real) (s:real)
                   ((t:num->real) (k:num)))))))
                   ((real_mul:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)2)
                    (p:num))
                   ((real_of_num:num->real)((SUC:num->num)
                                           ((SUC:num->num) (k:num))))) [4];
    assume (t:num->real) 0 = (real_neg:real->real) (s:real) [5];
    assume (real_lt:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (s:real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (p:num))
           ((real_neg:real->real) (x:real)))))
           ((real_of_num:num->real)1) [6];
    assume (real_le:real->real->bool) (x:real)
           ((real_inv:real->real)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (k:num))) [7];
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [8];
    assume (real_le:real->real->bool)
           ((real_mul:real->real->real) ((real_of_num:num->real)3)
           ((real_of_num:num->real)(m:num)))
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           (e:num)) [9];
    assume (real_le:real->real->bool)
           ((real_pow:real->num->real) ((real_of_num:num->real)2)
           ((n:num) + 2))
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            ((k:num) * (SUC:num->num) (m:num)))
           ((real_of_num:num->real)((SUC:num->num) (m:num)))) [10];
    assume (n:num) + (e:num) + 2 = (p:num) [11];
    assume ~((k:num) = 0) [12];
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_le:real->real->bool) (x:real)
    ((real_inv:real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (k:num))) [13]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),12,11,10,9,8,7,6,5,4,3;
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((ln:real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)1) (x:real)))
    ((psum:num#num->(num->real)->real) (0,(m:num))
    (\(i:num).
         (real_mul:real->real->real)
         ((real_pow:real->num->real)
          ((real_neg:real->real) ((real_of_num:num->real)1))
         (i:num))
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real)
          ((SUC:num->num) (i:num)))
         ((real_of_num:num->real)((SUC:num->num) (i:num))))))))
    ((real_inv:real->real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2)
     ((k:num) * (SUC:num->num) (m:num)))
    ((real_of_num:num->real)((SUC:num->num) (m:num))))) [14]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TAYLOR_LN),12,11,10,9,8,7,6,5,4,3,13;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_pow:real->num->real) ((real_of_num:num->real)2)
    ((n:num) + 2)) /\
    (real_le:real->real->bool)
    ((real_pow:real->num->real) ((real_of_num:num->real)2)
    ((n:num) + 2))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2)
     ((k:num) * (SUC:num->num) (m:num)))
    ((real_of_num:num->real)((SUC:num->num) (m:num)))) [15]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_LT_POW2]),12,11,10,9,8,7,6,5,4,3;
    (real_le:real->real->bool)
    ((real_inv:real->real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2)
     ((k:num) * (SUC:num->num) (m:num)))
    ((real_of_num:num->real)((SUC:num->num) (m:num)))))
    ((real_inv:real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2)
    ((n:num) + 2))) [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),12,11,10,9,8,7,6,5,4,3,15;
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((ln:real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)1) (x:real)))
    ((psum:num#num->(num->real)->real) (0,(m:num))
    (\(i:num).
         (real_mul:real->real->real)
         ((real_pow:real->num->real)
          ((real_neg:real->real) ((real_of_num:num->real)1))
         (i:num))
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real)
          ((SUC:num->num) (i:num)))
         ((real_of_num:num->real)((SUC:num->num) (i:num))))))))
    ((real_inv:real->real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2)
     ((k:num) * (SUC:num->num) (m:num)))
    ((real_of_num:num->real)((SUC:num->num) (m:num))))) /\
    (real_le:real->real->bool)
    ((real_inv:real->real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2)
     ((k:num) * (SUC:num->num) (m:num)))
    ((real_of_num:num->real)((SUC:num->num) (m:num)))))
    ((real_inv:real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2)
    ((n:num) + 2))) [17]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),12,11,10,9,8,7,6,5,4,3,14,16;
    ?(y:real).
        (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real)
         ((ln:real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)1)
         (x:real)))
        ((psum:num#num->(num->real)->real) (0,(m:num))
        (\(i:num).
             (real_mul:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             (i:num))
             ((real_div:real->real->real)
              ((real_pow:real->num->real) (x:real)
              ((SUC:num->num) (i:num)))
             ((real_of_num:num->real)((SUC:num->num) (i:num))))))))
        (y:real) /\
        (real_le:real->real->bool) (y:real)
        ((real_inv:real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)2)
        ((n:num) + 2))) [18]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "inv(&2 pow (k * SUC m) * &(SUC m))")),12,11,10,9,8,7,6,5,4,3,17;
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((ln:real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)1) (x:real)))
    ((psum:num#num->(num->real)->real) (0,(m:num))
    (\(i:num).
         (real_mul:real->real->real)
         ((real_pow:real->num->real)
          ((real_neg:real->real) ((real_of_num:num->real)1))
         (i:num))
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real)
          ((SUC:num->num) (i:num)))
         ((real_of_num:num->real)((SUC:num->num) (i:num))))))))
    ((real_inv:real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2)
    ((n:num) + 2))) [19]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LTE_TRANS),12,11,10,9,8,7,6,5,4,3,18;
    2 <= 2 + (n:num) + (e:num) [20]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [LE_ADD]),12,11,10,9,8,7,6,5,4,3;
    2 <= ((n:num) + (e:num)) + 2 [21]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),12,11,10,9,8,7,6,5,4,3,20;
    2 <= (n:num) + (e:num) + 2 [22]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_ASSOC]),12,11,10,9,8,7,6,5,4,3,21;
    ~((k:num) = 0) ==> 1 <= (k:num) [23]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),11,10,9,8,7,6,5,4,3;
    1 <= (k:num) [24]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(k = 0)")),12,11,10,9,8,7,6,5,4,3,23;
    (real_le:real->real->bool) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2) /\
    1 <= (k:num) [25]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_LE; ARITH]),12,11,10,9,8,7,6,5,4,3,24;
    (real_le:real->real->bool)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) 1)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (k:num)) [26]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_MONO),12,11,10,9,8,7,6,5,4,3,25;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) 1) /\
    (real_le:real->real->bool)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) 1)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (k:num)) [27]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_LT_POW2]),12,11,10,9,8,7,6,5,4,3,26;
    (real_le:real->real->bool)
    ((real_inv:real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (k:num)))
    ((real_inv:real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) 1)) [28]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),12,11,10,9,8,7,6,5,4,3,27;
    (real_le:real->real->bool)
    ((real_inv:real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (k:num)))
    ((real_inv:real->real) ((real_of_num:num->real)2)) [29]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM REAL_POW_1]),12,11,10,9,8,7,6,5,4,3,28;
    (real_le:real->real->bool)
    ((real_inv:real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (k:num)))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)) [30]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; REAL_MUL_LID]),12,11,10,9,8,7,6,5,4,3,29;
    (real_le:real->real->bool) (x:real)
    ((real_inv:real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (k:num))) /\
    (real_le:real->real->bool)
    ((real_inv:real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (k:num)))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)) [31]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),12,11,10,9,8,7,6,5,4,3,30;
    ?(y:real).
        (real_le:real->real->bool) (x:real) (y:real) /\
        (real_le:real->real->bool) (y:real)
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2)) [32]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "inv(&2 pow k)")),12,11,10,9,8,7,6,5,4,3,31;
    (real_le:real->real->bool) (x:real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)) [33]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),12,11,10,9,8,7,6,5,4,3,32;
    (real_le:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)) [34]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [real_abs]),12,11,10,9,8,7,6,5,4,3,33;
    2 <= (n:num) + (e:num) + 2
    ==> 2 <= (p:num) /\
        (real_le:real->real->bool) ((real_abs:real->real) (x:real))
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2)) [35] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "abs(x) <= &1 / &2")
  (fun th -> ASM_REWRITE_TAC [th])),12,11,10,9,8,7,6,5,4,3,34;
    2 <= (p:num) /\
    (real_le:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)) [36]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "2 <= (n + e + 2)") MP_TAC),12,11,10,9,8,7,6,5,4,3,22,35;
    2 <= (p:num) /\
    (real_le:real->real->bool) ((real_abs:real->real) (x:real))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)) /\
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (s:real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (p:num))
    ((real_neg:real->real) (x:real)))))
    ((real_of_num:num->real)1) /\
    (t:num->real) 0 = (real_neg:real->real) (s:real) /\
    (!(k:num).
         (SUC:num->num) (k:num) < (m:num)
         ==> (real_le:real->real->bool)
             ((real_mul:real->real->real) ((real_of_num:num->real)2)
             ((real_abs:real->real)
             ((real_sub:real->real->real)
              ((real_mul:real->real->real)
               ((t:num->real) ((SUC:num->num) (k:num)))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (p:num))
              ((real_of_num:num->real)((SUC:num->num)
                                      ((SUC:num->num) (k:num))))))
             ((real_mul:real->real->real)
              ((real_of_num:num->real)((SUC:num->num) (k:num)))
             ((real_mul:real->real->real) (s:real)
             ((t:num->real) (k:num)))))))
             ((real_mul:real->real->real)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (p:num))
             ((real_of_num:num->real)((SUC:num->num)
                                     ((SUC:num->num) (k:num)))))) [37]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),12,11,10,9,8,7,6,5,4,3,36;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((psum:num#num->(num->real)->real) (0,(m:num)) (t:num->real))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (p:num))
    ((psum:num#num->(num->real)->real) (0,(m:num))
    (\(i:num).
         (real_mul:real->real->real)
         ((real_pow:real->num->real)
          ((real_neg:real->real) ((real_of_num:num->real)1))
         (i:num))
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real)
          ((SUC:num->num) (i:num)))
         ((real_of_num:num->real)((SUC:num->num) (i:num)))))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)3)
    ((real_of_num:num->real)(m:num))) [38]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC STEPS_LN),12,11,10,9,8,7,6,5,4,3,37;
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((ln:real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)1) (x:real)))
    ((psum:num#num->(num->real)->real) (0,(m:num))
    (\(i:num).
         (real_mul:real->real->real)
         ((real_pow:real->num->real)
          ((real_neg:real->real) ((real_of_num:num->real)1))
         (i:num))
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real)
          ((SUC:num->num) (i:num)))
         ((real_of_num:num->real)((SUC:num->num) (i:num))))))))
    ((real_inv:real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2)
    ((n:num) + 2))) /\
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((psum:num#num->(num->real)->real) (0,(m:num)) (t:num->real))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (p:num))
    ((psum:num#num->(num->real)->real) (0,(m:num))
    (\(i:num).
         (real_mul:real->real->real)
         ((real_pow:real->num->real)
          ((real_neg:real->real) ((real_of_num:num->real)1))
         (i:num))
         ((real_div:real->real->real)
          ((real_pow:real->num->real) (x:real)
          ((SUC:num->num) (i:num)))
         ((real_of_num:num->real)((SUC:num->num) (i:num)))))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)3)
    ((real_of_num:num->real)(m:num))) [39]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),12,11,10,9,8,7,6,5,4,3,19,38;
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((ln:real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)1) (x:real)))
    ((psum:num#num->(num->real)->real) (0,(m:num))
    (\(i:num).
         (\(i:num) (x:real).
              (real_mul:real->real->real)
              ((real_pow:real->num->real)
               ((real_neg:real->real) ((real_of_num:num->real)1))
              (i:num))
              ((real_div:real->real->real)
               ((real_pow:real->num->real) (x:real)
               ((SUC:num->num) (i:num)))
              ((real_of_num:num->real)((SUC:num->num) (i:num)))))
         (i:num)
         (x:real)))))
    ((real_inv:real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2)
    ((n:num) + 2))) /\
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((psum:num#num->(num->real)->real) (0,(m:num)) (t:num->real))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2)
     ((n:num) + (e:num) + 2))
    ((psum:num#num->(num->real)->real) (0,(m:num))
    (\(i:num).
         (\(i:num) (x:real).
              (real_mul:real->real->real)
              ((real_pow:real->num->real)
               ((real_neg:real->real) ((real_of_num:num->real)1))
              (i:num))
              ((real_div:real->real->real)
               ((real_pow:real->num->real) (x:real)
               ((SUC:num->num) (i:num)))
              ((real_of_num:num->real)((SUC:num->num) (i:num)))))
         (i:num)
         (x:real))))))
    ((real_mul:real->real->real) ((real_of_num:num->real)3)
    ((real_of_num:num->real)(m:num))) /\
    (real_le:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)3)
    ((real_of_num:num->real)(m:num)))
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (e:num)) /\
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
     ((real_mul:real->real->real) (u:real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2)
     ((e:num) + 2)))
    ((psum:num#num->(num->real)->real) (0,(m:num)) (t:num->real))))
    ((real_pow:real->num->real) ((real_of_num:num->real)2)
    ((e:num) + 1)) [40]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [BETA_THM])),12,11,10,9,8,7,6,5,4,3,39;
    ?(P:num->real->real) (k:num) (m:num) (u':real) (e:num).
        (real_lt:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real)
         ((ln:real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)1)
         (x:real)))
        ((psum:num#num->(num->real)->real) (0,(m:num))
        (\(i:num). (P:num->real->real) (i:num) (x:real)))))
        ((real_inv:real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)2)
        ((n:num) + 2))) /\
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (u':real)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         ((n:num) + (e:num) + 2))
        ((psum:num#num->(num->real)->real) (0,(m:num))
        (\(i:num). (P:num->real->real) (i:num) (x:real))))))
        ((real_mul:real->real->real) ((real_of_num:num->real)(k:num))
        ((real_of_num:num->real)(m:num))) /\
        (real_le:real->real->bool)
        ((real_mul:real->real->real) ((real_of_num:num->real)(k:num))
        ((real_of_num:num->real)(m:num)))
        ((real_pow:real->num->real) ((real_of_num:num->real)2) (e:num)) /\
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) (u:real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         ((e:num) + 2)))
        (u':real)))
        ((real_pow:real->num->real) ((real_of_num:num->real)2)
        ((e:num) + 1)) [41] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "\\i x. (--(&1)) pow i * x pow (SUC i) / &(SUC i)";
  parse_term "3";
  parse_term "m:num";
  parse_term "sum(0,m) t";
  parse_term "e:num"]),12,11,10,9,8,7,6,5,4,3,40;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 ((o) ((o) MATCH_MP_TAC GEN_ALL) BETA_RULE
  (INST [((parse_term "\\x. ln(&1 + x):real"), (parse_term "f:real->real"))]
     APPROX_LEMMA1)),12,11,10,9,8,7,6,5,4,3,41;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Eliminate trivial definitions.                                            *)
(* ------------------------------------------------------------------------- *)

let ELIMINATE_DEF =
  let x_tm = `x:num`
  and a_tm = `&0`
  and sconv = REWRITE_CONV[ARITH] in
  fun tdefs th ->
  if tdefs = [] then th else
  let ctm =
    itlist (fun tm acc ->
              let l,r = (rand F_F I) (dest_eq tm) in
              mk_cond(mk_eq(x_tm,l),r,acc)) tdefs a_tm in
  let atm = mk_abs(x_tm,ctm) in
  let ttm = rator(lhs(hd tdefs)) in
  let tth = ASSUME(mk_eq(ttm,atm)) in
  let ths = map
    (EQT_ELIM o CONV_RULE(RAND_CONV sconv) o SUBS_CONV[tth]) tdefs in
  let dth = PROVE_HYP (end_itlist CONJ ths) th in
  MP (INST [atm,ttm] (DISCH_ALL dth)) (REFL atm);;

(* ------------------------------------------------------------------------- *)
(* Overall conversion.                                                       *)
(* ------------------------------------------------------------------------- *)

let realcalc_cache = ref [];;

let REALCALC_CONV,thm_eval,raw_eval,thm_wrap =
  let a_tm = `a:real` and n_tm = `n:num` and n'_tm = `n':num`

  and m_tm = `m:num`

  and b_tm = `b:real` and e_tm = `e:num`
  and c_tm = `c:real`

  and neg_tm = `(--)`
  and abs_tm = `abs`
  and inv_tm = `inv`
  and sqrt_tm = `sqrt`
  and add_tm = `(+)`
  and mul_tm = `(*)`
  and sub_tm = `(-)`
  and exp_tm = `exp:real->real`
  and ln_tm = `ln:real->real`
  and add1_tm = `(+) (&1)`
  and pow2_tm = `(pow) (&2)`
  and one_tm = `&1`
  and lt_tm = `(<)` in

  let INTEGER_PROVE =
    EQT_ELIM o REWRITE_CONV[REAL_EQ_NEG2; GSYM EXISTS_REFL;
                            EXISTS_OR_THM; REAL_OF_NUM_EQ] in

  let ndiv x y =
    let q = quo_num x y in
    let r = x -/ (q */ y) in
    if le_num (abs_num(num 2 */ r)) (abs_num y) then q
    else if le_num (abs_num(num 2 */ (r -/ y))) (abs_num y) then q +/ num 1
    else if le_num (abs_num(num 2 */ (r +/ y))) (abs_num y) then q -/ num 1
    else let s = (string_of_num x)^" and "^(string_of_num y) in
         failwith ("ndiv: "^s) in

  let raw_wrap (f:num->num) = (ref(num(-1),num 0),f) in

  let raw_eval(r,(f:num->num)) n =
    let (n0,y0) = !r in
    if le_num n n0 then ndiv y0 (power_num (num 2) (n0 -/ n))
    else let y = f n in (r := (n,y); y) in

  let thm_eval =
    let SUC_tm = `SUC`
    and mk_add = mk_binop `(+):num->num->num` in
    fun (r,(f:num->thm)) n ->
      let (n0,y0th) = !r in
      if le_num n n0 then
        if n =/ n0 then y0th else
          let th1 = NUM_SUC_CONV
            (mk_comb(SUC_tm,mk_numeral(n0 -/ (n +/ num 1)))) in
          let th2 = MATCH_MP REALCALC_DOWNGRADE th1 in
          let th3 = NUM_ADD_CONV(mk_add(mk_numeral(n)) (mk_numeral(n0 -/ n))) in
          let th4 = MATCH_MP th2 th3 in
          let th5 = MATCH_MP th4 y0th in
          let tm5 = fst(dest_imp(concl th5)) in
          let tm5a,tm5b = dest_comb tm5 in
          let th6 = REAL_INT_POW_CONV tm5b in
          let tm5c = rand(rand tm5a) in
          let tm5d,tm5e = dest_comb tm5c in
          let tm5f,tm5g = dest_comb(rand tm5d) in
          let tm5h = rand(rand tm5f) in
          let bin = mk_realintconst
           (ndiv (dest_realintconst tm5e) (power_num (num 2) (dest_numeral tm5h))) in
          let th7 = AP_TERM (rator(rand tm5f)) th1 in
          let th8 = GEN_REWRITE_RULE LAND_CONV [CONJUNCT2 real_pow] th7 in
          let th9 = SYM(GEN_REWRITE_RULE (LAND_CONV o RAND_CONV) [th6] th8) in
          let th10 = TRANS th9 (REAL_INT_MUL_CONV (rand(concl th9))) in
          let th11 = AP_THM (AP_TERM (rator tm5f) th10) bin in
          let th12 = TRANS th11 (REAL_INT_MUL_CONV (rand(concl th11))) in
          let th13 = AP_THM (AP_TERM (rator tm5d) th12) tm5e in
          let th14 = TRANS th13 (REAL_INT_SUB_CONV (rand(concl th13))) in
          let th15 = AP_TERM (rator(rand tm5a)) th14 in
          let th16 = TRANS th15 (REAL_INT_ABS_CONV (rand(concl th15))) in
          let th17 = MK_COMB(AP_TERM (rator tm5a) th16,th6) in
          let th18 = TRANS th17 (REAL_INT_LE_CONV (rand(concl th17))) in
          MATCH_MP th5 (EQT_ELIM th18)
      else let yth = f n in (r := (n,yth); yth) in

  let thm_wrap (f:num->thm) = (ref(num(-1),TRUTH),f) in

  let find_msd =
    let rec find_msd n f =
      if num 1 </ abs_num(raw_eval f n) then n
      else find_msd (n +/ num 1) f in
    find_msd (num 0) in

  let find_acc =
    let rec find_msd n f =
      if num 32 </ abs_num(raw_eval f n) then n
      else find_msd (n +/ num 1) f in
    find_msd (num 0) in

  let find_ubound f =
    let k = find_acc f in
    let a = abs_num(raw_eval f k) in
    k -/ log2 (a +/ num 1) in

  let REALCALC_EXP_CONV =
    let t_tm = `t:num->real`
    and n_tm = `n:num`
    and m_tm = `m:num`
    and e_tm = `e:num`
    and p_tm = `p:num`
    and s_tm = `s:real`
    and u_tm = `u:real`
    and x_tm = `x:real` in
    let rec calculate_m acc i r =
      if acc >=/ r then i else
      let i' = i +/ num 1 in
      calculate_m (i' */ acc) i' r in
    let calculate_exp_sequence =
      let rec calculate_exp_sequence p2 s i =
        if i </ num 0 then []
        else if i =/ num 0 then [p2] else
        let acc = calculate_exp_sequence p2 s (i -/ num 1) in
        let t = hd acc in
        let t' = ndiv (s */ t) (p2 */ i) in
        t'::acc in
      fun p s m -> let p2 = power_num (num 2) p in
                   rev(calculate_exp_sequence p2 s (m -/ num 1)) in
    let pth = Miz3_inline.prove
     (`abs(x) <= &1 ==>
       abs(s - &2 pow p * x) < &1 ==>
       (n + e + 2 = p) /\
       &3 * &2 pow (n + 2) <= &(FACT m) /\
       &2 * &m <= &2 pow e /\
       (t(0) = &2 pow p) /\
       (!k. SUC k < m ==>
                    &2 * abs(t(SUC k) * &2 pow p * &(SUC k) - s * t(k))
                    <= &2 pow p * &(SUC k)) /\
       abs(u * &2 pow (e + 2) - sum(0,m) t) <= &2 pow (e + 1)
       ==> abs(u - &2 pow n * exp(x)) < &1`,
      ("@binding:Library/calc_real.ml:1851:14:__miz3_local_87409:0", {miz|parameter s u x be real;
parameter p m e n be num;
parameter t be num->real;
abs x <= &1
==> abs (s - &2 pow p * x) < &1
==> n + e + 2 = p /\
    &3 * &2 pow (n + 2) <= &(FACT m) /\
    &2 * &m <= &2 pow e /\
    t 0 = &2 pow p /\
    (forall k.
         SUC k < m
         ==> &2 * abs (t (SUC k) * &2 pow p * &(SUC k) - s * t k) <=
             &2 pow p * &(SUC k)) /\
    abs (u * &2 pow (e + 2) - sum (0,m) t) <= &2 pow (e + 1)
==> abs (u - &2 pow n * exp x) < &1
proof
  assume abs x <= &1 [hyp];
  assume abs (s - &2 pow p * x) < &1 [hyp2];
  assume n + e + 2 = p /\
  &3 * &2 pow (n + 2) <= &(FACT m) /\
  &2 * &m <= &2 pow e /\
  t 0 = &2 pow p /\
  (forall k.
       SUC k < m
       ==> &2 * abs (t (SUC k) * &2 pow p * &(SUC k) - s * t k) <=
           &2 pow p * &(SUC k)) /\
  abs (u * &2 pow (e + 2) - sum (0,m) t) <= &2 pow (e + 1) [hyp3];
  n + e + 2 = p /\
  &3 * &2 pow (n + 2) <= &(FACT m) /\
  &2 * &m <= &2 pow e /\
  abs x <= &1 /\
  abs (s - &2 pow p * x) < &1 /\
  t 0 = &2 pow p /\
  (forall k.
       SUC k < m
       ==> &2 * abs (t (SUC k) * &2 pow p * &(SUC k) - s * t k) <=
           &2 pow p * &(SUC k)) /\
  abs (u * &2 pow (e + 2) - sum (0,m) t) <= &2 pow (e + 1) [sufficient] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3;
qed by MATCH_MP_TAC APPROX_EXP, sufficient;
|miz})) in
    let LEFT_ZERO_RULE =
      ONCE_REWRITE_RULE[Miz3_inline.prove(`0 + n = n`,("@binding:Library/calc_real.ml:1866:24:__miz3_local_87990:0", {miz|parameter n be num;
0 + n = n by REWRITE_TAC [ADD_CLAUSES];
|miz}))] in
    fun (fn1,fn2) ->
      let raw_fn n =
        let m = calculate_m (num 1) (num 0)
                  (num 3 */ (power_num (num 2) (n +/ num 2))) in
        let e = log2 (num 2 */ m) in
        let p = n +/ e +/ num 2 in
        let s = raw_eval fn1 p in
        let seq = calculate_exp_sequence p s m in
        let u0 = itlist (+/) seq (num 0) in
        ndiv u0 (power_num (num 2) (e +/ num 2))
      and thm_fn n =
        let m = calculate_m (num 1) (num 0)
                  (num 3 */ (power_num (num 2) (n +/ num 2))) in
        let e = log2 (num 2 */ m) in
        let p = n +/ e +/ num 2 in
        let sth = thm_eval fn2 p in
        let tm1 = rand(lhand(concl sth)) in
        let s_num = lhand tm1 in
        let x_num = rand(rand tm1) in
        let s = dest_realintconst s_num in
        let seq = calculate_exp_sequence p s m in
        let u0 = itlist (+/) seq (num 0) in
        let u = ndiv u0 (power_num (num 2) (e +/ num 2)) in
        let m_num = mk_numeral m
        and n_num = mk_numeral n
        and e_num = mk_numeral e
        and p_num = mk_numeral p
        and u_num = mk_realintconst u in
        let tdefs = map2 (fun a b -> mk_eq(mk_comb(t_tm,mk_small_numeral a),
                             mk_realintconst b)) (0--(length seq - 1)) seq in
        let p2th = REAL_INT_POW_CONV (mk_comb(pow2_tm,p_num)) in
        let th0 = INST [m_num,m_tm; n_num,n_tm; e_num,e_tm;
                        x_num,x_tm; p_num,p_tm; s_num,s_tm; u_num,u_tm] pth in
        let th0' = MP th0 (EQT_ELIM(REAL_RAT_REDUCE_CONV(lhand(concl th0)))) in
        let th1 = MP th0' sth in
        let th2 = CONV_RULE (ONCE_DEPTH_CONV EXPAND_RANGE_CONV) th1 in
        let th3 = LEFT_ZERO_RULE
         (CONV_RULE (ONCE_DEPTH_CONV REAL_SUM_CONV) th2) in
        let ths = try CONJUNCTS(ASSUME(list_mk_conj tdefs))
                  with Failure _ -> [] in
        let th4 = SUBS (p2th::ths) th3 in
        let th5 = CONV_RULE (LAND_CONV
          (DEPTH_CONV NUM_ADD_CONV THENC
           ONCE_DEPTH_CONV NUM_FACT_CONV THENC
           REAL_INT_REDUCE_CONV)) th4 in
        MP (ELIMINATE_DEF tdefs th5) TRUTH in
     raw_wrap raw_fn,thm_wrap thm_fn in

  let REALCALC_LN_CONV =
    let t_tm = `t:num->real`
    and n_tm = `n:num`
    and m_tm = `m:num`
    and e_tm = `e:num`
    and p_tm = `p:num`
    and s_tm = `s:real`
    and u_tm = `u:real`
    and k_tm = `k:num`
    and x_tm = `x:real` in
    let rec calculate_m acc k2 m r =
      if acc */ (m +/ num 1) >=/ r then m else
      calculate_m (k2 */ acc) k2 (m +/ num 1) r in
    let calculate_ln_sequence =
      let rec calculate_ln_sequence p2 s i =
        if i </ num 0 then []
        else if i =/ num 0 then [s] else
        let acc = calculate_ln_sequence p2 s (i -/ num 1) in
        let t = hd acc in
        let t' = ndiv (num(-1) */ s */ t */ i) (p2 */ (i +/ num 1)) in
        t'::acc in
      fun p s m -> let p2 = power_num (num 2) p in
                   rev(calculate_ln_sequence p2 s (m -/ num 1)) in
    let pth = Miz3_inline.prove
     (`&0 <= x /\ x <= inv(&2 pow k) ==>
       abs(s - &2 pow p * x) < &1 ==>
       ~(k = 0) /\
       (n + e + 2 = p) /\
       &2 pow (n + 2) <= &2 pow (k * SUC m) * &(SUC m) /\
       &3 * &m <= &2 pow e /\
       (t(0) = s) /\
       (!k. SUC k < m ==>
                    &2 * abs(t(SUC k) * &2 pow p * &(SUC(SUC k)) -
                             &(SUC k) * --s * t(k))
                    <= &2 pow p * &(SUC(SUC k))) /\
       abs(u * &2 pow (e + 2) - sum(0,m) t) <= &2 pow (e + 1)
       ==> abs(u - &2 pow n * ln(&1 + x)) < &1`,
      ("@binding:Library/calc_real.ml:1938:14:__miz3_local_91032:0", {miz|parameter k p m e n be num;
parameter s u x be real;
parameter t be num->real;
&0 <= x /\ x <= inv (&2 pow k)
==> abs (s - &2 pow p * x) < &1
==> ~(k = 0) /\
    n + e + 2 = p /\
    &2 pow (n + 2) <= &2 pow (k * SUC m) * &(SUC m) /\
    &3 * &m <= &2 pow e /\
    t 0 = s /\
    (forall k.
         SUC k < m
         ==> &2 *
             abs
             (t (SUC k) * &2 pow p * &(SUC (SUC k)) -
              &(SUC k) * --s * t k) <=
             &2 pow p * &(SUC (SUC k))) /\
    abs (u * &2 pow (e + 2) - sum (0,m) t) <= &2 pow (e + 1)
==> abs (u - &2 pow n * ln (&1 + x)) < &1
proof
  assume &0 <= x /\ x <= inv (&2 pow k) [hyp];
  assume abs (s - &2 pow p * x) < &1 [hyp2];
  assume ~(k = 0) /\
  n + e + 2 = p /\
  &2 pow (n + 2) <= &2 pow (k * SUC m) * &(SUC m) /\
  &3 * &m <= &2 pow e /\
  t 0 = s /\
  (forall k.
       SUC k < m
       ==> &2 *
           abs
           (t (SUC k) * &2 pow p * &(SUC (SUC k)) - &(SUC k) * --s * t k) <=
           &2 pow p * &(SUC (SUC k))) /\
  abs (u * &2 pow (e + 2) - sum (0,m) t) <= &2 pow (e + 1) [hyp3];
  abs (--s - --(&2 pow p * x)) < &1 [sufficient3] by (REWRITE_TAC [REAL_ARITH `abs(--a - --b) = abs(a - b)`] THEN ASM_REWRITE_TAC []), hyp, hyp2, hyp3;
  abs (--s - &2 pow p * --x) < &1 [sufficient2] by REWRITE_TAC [REAL_MUL_RNEG], sufficient3;
  ~(k = 0) /\
  n + e + 2 = p /\
  &2 pow (n + 2) <= &2 pow (k * SUC m) * &(SUC m) /\
  &3 * &m <= &2 pow e /\
  (&0 <= x /\ x <= inv (&2 pow k)) /\
  abs (--s - &2 pow p * --x) < &1 /\
  t 0 = -- --s /\
  (forall k.
       SUC k < m
       ==> &2 *
           abs
           (t (SUC k) * &2 pow p * &(SUC (SUC k)) - &(SUC k) * --s * t k) <=
           &2 pow p * &(SUC (SUC k))) /\
  abs (u * &2 pow (e + 2) - sum (0,m) t) <= &2 pow (e + 1) [sufficient] by ASM_REWRITE_TAC [REAL_NEG_NEG], hyp, hyp2, hyp3, sufficient2;
qed by MATCH_MP_TAC (INST [(`--s`, `s:real`)] APPROX_LN), sufficient;
|miz})) in
    let LEFT_ZERO_RULE =
      ONCE_REWRITE_RULE[Miz3_inline.prove(`0 + n = n`,("@binding:Library/calc_real.ml:1958:24:__miz3_local_91879:0", {miz|parameter n be num;
0 + n = n by REWRITE_TAC [ADD_CLAUSES];
|miz}))] in
    let pow2_tm = `(pow) (&2)` in
    let default_tdefs = [`t 0 = &0`] in
    fun (fn1,fn2) ->
      let raw_fn n =
        let k = find_ubound fn1 in
        if k </ num 1 then failwith "ln of number not provably <= 1/2" else
        let k2 = power_num (num 2) k in
        let m = calculate_m k2 k2 (num 0) (power_num (num 2) (n +/ num 2)) in
        let e = log2 (num 3 */ m) in
        let p = n +/ e +/ num 2 in
        let s = raw_eval fn1 p in
        let seq = calculate_ln_sequence p s m in
        let u0 = itlist (+/) seq (num 0) in
        ndiv u0 (power_num (num 2) (e +/ num 2))
      and thm_fn n =
        let k = find_ubound fn1 in
        if k </ num 1 then failwith "ln of number not provably <= 1/2" else
        let k2 = power_num (num 2) k in
        let m = calculate_m k2 k2 (num 0) (power_num (num 2) (n +/ num 2)) in
        let e = log2 (num 3 */ m) in
        let p = n +/ e +/ num 2 in
        let sth = thm_eval fn2 p in
        let tm1 = rand(lhand(concl sth)) in
        let s_num = lhand tm1 in
        let x_num = rand(rand tm1) in
        let s = dest_realintconst s_num in
        let seq = calculate_ln_sequence p s m in
        let u0 = itlist (+/) seq (num 0) in
        let u = ndiv u0 (power_num (num 2) (e +/ num 2)) in
        let m_num = mk_numeral m
        and n_num = mk_numeral n
        and e_num = mk_numeral e
        and p_num = mk_numeral p
        and k_num = mk_numeral k
        and u_num = mk_realintconst u in
        let tdefs0 = map2 (fun a b -> mk_eq(mk_comb(t_tm,mk_small_numeral a),
                             mk_realintconst b)) (0--(length seq - 1)) seq in
        let tdefs = if tdefs0 = [] then default_tdefs else tdefs0 in
        let p2th = REAL_INT_POW_CONV (mk_comb(pow2_tm,p_num)) in
        let th0 = INST [m_num,m_tm; n_num,n_tm; e_num,e_tm; k_num,k_tm;
                        x_num,x_tm; p_num,p_tm; s_num,s_tm; u_num,u_tm] pth in
        let th0' = MP th0 (EQT_ELIM(REAL_RAT_REDUCE_CONV(lhand(concl th0)))) in
        let th1 = MP th0' sth in
        let th2 = CONV_RULE (ONCE_DEPTH_CONV EXPAND_RANGE_CONV) th1 in
        let th3 = LEFT_ZERO_RULE
                   (CONV_RULE (ONCE_DEPTH_CONV REAL_SUM_CONV) th2) in
        let ths = try CONJUNCTS(ASSUME(list_mk_conj tdefs))
                  with Failure _ -> [] in
        let th4 = SUBS (p2th::ths) th3 in
        let th5 = CONV_RULE (LAND_CONV
          (NUM_REDUCE_CONV THENC
           REAL_INT_REDUCE_CONV)) th4 in
        MP (ELIMINATE_DEF tdefs th5) TRUTH in
     raw_wrap raw_fn,thm_wrap thm_fn in

  let REALCALC_SQRT_CONV =
    let num_sqrt =
      let rec isolate_sqrt (a,b) y =
      if abs_num(a -/ b) <=/ num 1 then
        if abs_num(a */ a -/ y) <=/ a then a else b
      else
        let c = quo_num (a +/ b) (num 2) in
        if c */ c <=/ y then isolate_sqrt (c,b) y
        else isolate_sqrt (a,c) y in
      fun n -> isolate_sqrt (num 0,n) n in
    let MATCH_pth = MATCH_MP REALCALC_SQRT in
    let b_tm = `b:real` in
    let PROVE_1_LE_SQRT =
      let pth = Miz3_inline.prove
       (`&1 <= x ==> &1 <= sqrt(x)`,
        ("@binding:Library/calc_real.ml:2027:16:__miz3_local_94942:0", {miz|parameter x be real;
&1 <= x ==> &1 <= sqrt x
proof
  now [sufficient]
    assume &0 <= x [hyp];
    thus &1 <= x ==> &1 <= sqrt x
    proof
      sqrt x < &1 ==> x < &1 [sufficient3]
      proof
        assume sqrt x < &1 [hyp2];
        x = sqrt x pow 2 [first] by (CONV_TAC SYM_CONV THEN ASM_REWRITE_TAC [SQRT_POW2]), hyp, hyp2;
        sqrt x pow 2 < &1 [second]
        proof
          &0 <= sqrt x /\ sqrt x < &1 /\ &0 <= sqrt x /\ sqrt x < &1 [sufficient6] by ASM_SIMP_TAC [SQRT_POS_LE], hyp, hyp2;
          sqrt x * sqrt x < &1 * &1 [sufficient5] by MATCH_MP_TAC REAL_LT_MUL2, sufficient6;
          sqrt x pow 2 < &1 * &1 [sufficient4] by REWRITE_TAC [POW_2], sufficient5;
        qed by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID], hyp, hyp2, sufficient4;
      qed by SUBGOAL_THEN `x = sqrt(x) pow 2` SUBST1_TAC, hyp, hyp2, first, second;
      ~(&1 <= sqrt x) ==> ~(&1 <= x) [sufficient2] by REWRITE_TAC [REAL_NOT_LE], sufficient3;
    qed by CONV_TAC CONTRAPOS_CONV, hyp, sufficient2;
  end;
qed by DISCH_THEN
  (fun th ->
     then_
       (ASSUME_TAC
          (MATCH_MP (REAL_ARITH `&1 <= x ==> &0 <= x`) th))
       (MP_TAC th)), sufficient;
|miz})) in
      let tac = REPEAT(MATCH_MP_TAC pth) THEN CONV_TAC REAL_RAT_LE_CONV in
      fun tm -> try prove(tm,tac)
                with Failure _ -> failwith "Need root body >= &1" in
    fun (fn1,fn2) ->
      let raw_fn n =
        num_sqrt(power_num (num 2) n */ raw_eval fn1 n)
      and thm_fn n =
        let th1 = MATCH_pth(thm_eval fn2 n) in
        let th2 = MP th1 (PROVE_1_LE_SQRT(lhand(concl th1))) in
        let th3 = CONV_RULE(funpow 2 LAND_CONV
          (funpow 2 RAND_CONV REAL_RAT_REDUCE_CONV)) th2 in
        let k = dest_realintconst(rand(rand(lhand(lhand(concl th3))))) in
        let th4 = INST [mk_realintconst(num_sqrt k),b_tm] th3 in
        MP th4 (EQT_ELIM(REAL_RAT_REDUCE_CONV(lhand(concl th4)))) in
     raw_wrap raw_fn,thm_wrap thm_fn in

  let rec REALCALC_CONV tm =
    try assoc tm (!realcalc_cache) with Failure _ ->
    if is_ratconst tm then
      let x = rat_of_term tm in
      let raw_fn acc =
        floor_num ((power_num (num 2) acc) */ x)
      and thm_fn acc =
        let a = floor_num ((power_num (num 2) acc) */ x) in
        let atm = mk_realintconst a in
        let rtm = mk_comb(mk_comb(mul_tm,mk_comb(pow2_tm,mk_numeral acc)),tm) in
        let btm = mk_comb(abs_tm,mk_comb(mk_comb(sub_tm,atm),rtm)) in
        let ftm = mk_comb(mk_comb(lt_tm,btm),one_tm) in
        EQT_ELIM(REAL_RAT_REDUCE_CONV ftm) in
      raw_wrap raw_fn,thm_wrap thm_fn else
    let lop,r = dest_comb tm in
    if lop = neg_tm then
      let rfn,tfn = REALCALC_CONV r in
      let raw_fn acc =
        minus_num (raw_eval rfn acc)
      and thm_fn acc =
        let th1 = thm_eval tfn acc in
        let th2 = MATCH_MP REALCALC_NEG th1 in
        try EQ_MP (LAND_CONV(RAND_CONV(LAND_CONV REAL_INT_NEG_CONV)) (concl th2))
                  th2
        with Failure _ -> th2 in
      raw_wrap raw_fn,thm_wrap thm_fn
    else if lop = abs_tm then
      let rfn,tfn = REALCALC_CONV r in
      let raw_fn acc =
        abs_num (raw_eval rfn acc)
      and thm_fn acc =
        let th1 = thm_eval tfn acc in
        let th2 = MATCH_MP REALCALC_ABS th1 in
        CONV_RULE (LAND_CONV(RAND_CONV(LAND_CONV REAL_INT_ABS_CONV))) th2 in
      raw_wrap raw_fn,thm_wrap thm_fn
    else if lop = sqrt_tm then
      REALCALC_SQRT_CONV(REALCALC_CONV r)
    else if lop = inv_tm then
      let rfn,tfn = REALCALC_CONV r in
      let x0 = raw_eval rfn (num 0) in
      let ax0 = abs_num x0 in
      let r = log2(ax0) -/ num 1 in
      let get_ek(acc) =
        if r < num 0 then
          let p = find_msd rfn in
          let e = acc +/ p +/ num 1 in
          let k = e +/ p in e,k
        else
          let k = let k0 = acc +/ num 1 -/ (num 2 */ r) in
                  if k0 </ num 0 then num 0 else k0 in
          let e = r +/ k in e,k in
      let raw_fn acc =
        let _,k = get_ek(acc) in
        let nk2 = power_num (num 2) (acc +/ k) in
        ndiv nk2 (raw_eval rfn k) in
      let thm_fn acc =
        let e,k = get_ek(acc) in
        let nk2 = power_num (num 2) (acc +/ k) in
        let th1 = thm_eval tfn k in
        let atm = lhand(rand(lhand(concl th1))) in
        let a = dest_realintconst atm in
        let b = ndiv nk2 a in
        let btm = mk_realintconst b in
        let etm = mk_numeral e in
        let ntm = mk_numeral acc in
        let th2 = MATCH_MP REALCALC_INV th1 in
        let th3 = INST [btm,b_tm; etm,e_tm; ntm,n_tm] th2 in
        let th4 = MP th3 (INTEGER_PROVE(lhand(concl th3))) in
        let th5 = MP th4 (INTEGER_PROVE(lhand(concl th4))) in
        let th6 = MP th5 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th5)))) in
        let th7 = MP th6 (EQT_ELIM(REAL_INT_REDUCE_CONV(lhand(concl th6)))) in
        MP th7
         (EQT_ELIM(((LAND_CONV (funpow 4 RAND_CONV NUM_ADD_CONV) THENC
                    REAL_INT_REDUCE_CONV) (lhand(concl th7))))) in
      raw_wrap raw_fn,thm_wrap thm_fn
    else if lop = exp_tm then
      let rfn,tfn = REALCALC_CONV r in
      REALCALC_EXP_CONV (rfn,tfn)
    else if lop = ln_tm then
      let r1,r2 = dest_comb r in
      if r1 = add1_tm then
        let rfn,tfn = REALCALC_CONV r2 in
        REALCALC_LN_CONV (rfn,tfn)
      else
        failwith "Can only do logs like ln(&1 + x) for small rational x" else
    let op,l = dest_comb lop in
    if op = add_tm then
      let rfn1,tfn1 = REALCALC_CONV l
      and rfn2,tfn2 = REALCALC_CONV r in
      let raw_fn acc =
        let acc' = acc +/ num 2 in
        ndiv (raw_eval rfn1 acc' +/ raw_eval rfn2 acc') (num 4)
      and thm_fn acc =
        let acc' = acc +/ num 2 in
        let th1 = INST [mk_numeral acc,n_tm] REALCALC_ADD in
        let th2 = MATCH_MP th1 (NUM_ADD_CONV (lhand(lhand(concl th1)))) in
        let th3 = thm_eval tfn1 acc' in
        let th4 = MATCH_MP th2 th3 in
        let th5 = thm_eval tfn2 acc' in
        let th6 = MATCH_MP th4 th5 in
        let n1 = dest_realintconst(lhand(rand(lhand(concl th3))))
        and n2 = dest_realintconst(lhand(rand(lhand(concl th5)))) in
        let ci = mk_realintconst(ndiv (n1 +/ n2) (num 4)) in
        let th7 = INST [ci,c_tm] th6 in
        let th8 = EQT_ELIM(REAL_INT_REDUCE_CONV(lhand(concl th7))) in
        MP th7 th8 in
      raw_wrap raw_fn,thm_wrap thm_fn
    else if op = mul_tm then
      let rfn1,tfn1 = REALCALC_CONV l
      and rfn2,tfn2 = REALCALC_CONV r in
      let get_kl(acc) =
        let n' = acc +/ num 2 in
        let r = quo_num n' (num 2) in
        let s = n' -/ r in
        let p = log2(abs_num(raw_eval rfn1 r))
        and q = log2(abs_num(raw_eval rfn2 s)) in
        let k = q +/ r +/ num 1
        and l = p +/ s +/ num 1 in
        if p =/ num 0 && q =/ num 0 then
          if k </ l then k +/ num 1,l else k,l +/ num 1
        else k,l in
      let raw_fn acc =
        let k,l = get_kl acc in
        let m = (k +/ l) -/ acc in
        ndiv (raw_eval rfn1 k */ raw_eval rfn2 l) (power_num (num 2) m) in
      let thm_fn acc =
        let k,l = get_kl acc in
        let m = (k +/ l) -/ acc in
        let th1a = thm_eval tfn1 k
        and th1b = thm_eval tfn2 l in
        let a = dest_realintconst(lhand(rand(lhand(concl th1a))))
        and b = dest_realintconst(lhand(rand(lhand(concl th1b)))) in
        let c = ndiv (a */ b) (power_num (num 2) m) in
        let ntm = mk_numeral acc
        and mtm = mk_numeral m
        and ctm = mk_realintconst c in
        let th1 = MATCH_MP REALCALC_MUL th1a in
        let th2 = MATCH_MP th1 th1b in
        let th3 = INST [ntm,n_tm; mtm,m_tm; ctm,c_tm] th2 in
        let th4 = MP th3 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th3)))) in
        let th5 = MP th4 (EQT_ELIM(REAL_INT_REDUCE_CONV(lhand(concl th4)))) in
        MP th5 (EQT_ELIM(REAL_INT_REDUCE_CONV(lhand(concl th5)))) in
      raw_wrap raw_fn,thm_wrap thm_fn
    else failwith "No other operators work yet, sorry!" in
  REALCALC_CONV,thm_eval,raw_eval,thm_wrap;;

(* ------------------------------------------------------------------------- *)
(* Apply some conversion before doing approximation.                         *)
(* ------------------------------------------------------------------------- *)

let REALCALC_PRECONV conv tm =
  let th = conv tm in
  let rfn,tfn = REALCALC_CONV (rand(concl th)) in
  rfn,
  thm_wrap(fun n ->
        let th1 = thm_eval tfn n in
        GEN_REWRITE_RULE (LAND_CONV o funpow 3 RAND_CONV) [SYM th] th1);;

(* ------------------------------------------------------------------------- *)
(* Calculate ordering relation between two expressions.                      *)
(* ------------------------------------------------------------------------- *)

let REALCALC_LT = Miz3_inline.prove
 (`abs(a - &2 pow n * x) < &1 /\ abs(b - &2 pow n * y) < &1
   ==> &2 <= abs(a - b) ==> (x < y <=> a < b)`,
  ("@binding:Library/calc_real.ml:2217:4:REALCALC_LT:0", {miz|parameter n be num;
parameter x y a b be real;
(real_lt:real->real->bool)
((real_abs:real->real)
((real_sub:real->real->real) (a:real)
((real_mul:real->real->real)
 ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
(x:real))))
((real_of_num:num->real)1) /\
(real_lt:real->real->bool)
((real_abs:real->real)
((real_sub:real->real->real) (b:real)
((real_mul:real->real->real)
 ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
(y:real))))
((real_of_num:num->real)1)
==> (real_le:real->real->bool) ((real_of_num:num->real)2)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (a:real) (b:real)))
==> (real_lt:real->real->bool) (x:real) (y:real) =
    (real_lt:real->real->bool) (a:real) (b:real) [1]
proof
  (real_le:real->real->bool) ((real_of_num:num->real)2)
  ((real_abs:real->real)
  ((real_sub:real->real->real) (a:real) (b:real)))
  ==> (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (b:real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      (y:real))))
      ((real_of_num:num->real)1)
  ==> (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (a:real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      (x:real))))
      ((real_of_num:num->real)1)
  ==> (real_lt:real->real->bool) (x:real) (y:real) =
      (real_lt:real->real->bool) (a:real) (b:real) [2]
  proof
    assume (real_le:real->real->bool) ((real_of_num:num->real)2)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (a:real) (b:real))) [3];
    assume (real_lt:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (b:real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (n:num))
           (y:real))))
           ((real_of_num:num->real)1) [4];
    assume (real_lt:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (a:real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (n:num))
           (x:real))))
           ((real_of_num:num->real)1) [5];
    (real_lt:real->real->bool) (x:real) (y:real) =
    (real_lt:real->real->bool)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    (x:real))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    (y:real)) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (SIMP_TAC [REAL_LT_LMUL_EQ; REAL_POW_LT; REAL_OF_NUM_LT; ARITH]),5,4,3;
    (real_le:real->real->bool) ((real_of_num:num->real)2)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (a:real) (b:real))) /\
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (b:real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    (y:real))))
    ((real_of_num:num->real)1) /\
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (a:real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    (x:real))))
    ((real_of_num:num->real)1)
    ==> (real_lt:real->real->bool)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (n:num))
        (x:real))
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (n:num))
        (y:real)) =
        (real_lt:real->real->bool) (a:real) (b:real) [7]
      from REAL_ARITH_TAC;
    (real_lt:real->real->bool)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    (x:real))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    (y:real)) =
    (real_lt:real->real->bool) (a:real) (b:real) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),5,4,3,7;
    (real_lt:real->real->bool) (x:real) (y:real) =
    (real_lt:real->real->bool)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    (x:real))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    (y:real)) /\
    (real_lt:real->real->bool)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    (x:real))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    (y:real)) =
    (real_lt:real->real->bool) (a:real) (b:real) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,4,3,6,8;
    ?(y':bool).
        (real_lt:real->real->bool) (x:real) (y:real) = (y':bool) /\
        (y':bool) = (real_lt:real->real->bool) (a:real) (b:real) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "&2 pow n * x < &2 pow n * y")),5,4,3,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),5,4,3,10;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let REALCALC_LE = Miz3_inline.prove
 (`abs(a - &2 pow n * x) < &1 /\ abs(b - &2 pow n * y) < &1
   ==> &2 <= abs(a - b) ==> (x <= y <=> a <= b)`,
  ("@binding:Library/calc_real.ml:2225:4:REALCALC_LE:0", {miz|parameter n be num;
parameter x y a b be real;
(real_lt:real->real->bool)
((real_abs:real->real)
((real_sub:real->real->real) (a:real)
((real_mul:real->real->real)
 ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
(x:real))))
((real_of_num:num->real)1) /\
(real_lt:real->real->bool)
((real_abs:real->real)
((real_sub:real->real->real) (b:real)
((real_mul:real->real->real)
 ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
(y:real))))
((real_of_num:num->real)1)
==> (real_le:real->real->bool) ((real_of_num:num->real)2)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (a:real) (b:real)))
==> (real_le:real->real->bool) (x:real) (y:real) =
    (real_le:real->real->bool) (a:real) (b:real) [1]
proof
  (real_le:real->real->bool) ((real_of_num:num->real)2)
  ((real_abs:real->real)
  ((real_sub:real->real->real) (a:real) (b:real)))
  ==> (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (b:real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      (y:real))))
      ((real_of_num:num->real)1)
  ==> (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (a:real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
      (x:real))))
      ((real_of_num:num->real)1)
  ==> (real_le:real->real->bool) (x:real) (y:real) =
      (real_le:real->real->bool) (a:real) (b:real) [2]
  proof
    assume (real_le:real->real->bool) ((real_of_num:num->real)2)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (a:real) (b:real))) [3];
    assume (real_lt:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (b:real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (n:num))
           (y:real))))
           ((real_of_num:num->real)1) [4];
    assume (real_lt:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (a:real)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (n:num))
           (x:real))))
           ((real_of_num:num->real)1) [5];
    (real_le:real->real->bool) (x:real) (y:real) =
    (real_le:real->real->bool)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    (x:real))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    (y:real)) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (SIMP_TAC [REAL_LE_LMUL_EQ; REAL_POW_LT; REAL_OF_NUM_LT; ARITH]),5,4,3;
    (real_le:real->real->bool) ((real_of_num:num->real)2)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (a:real) (b:real))) /\
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (b:real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    (y:real))))
    ((real_of_num:num->real)1) /\
    (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (a:real)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    (x:real))))
    ((real_of_num:num->real)1)
    ==> (real_le:real->real->bool)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (n:num))
        (x:real))
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) ((real_of_num:num->real)2)
         (n:num))
        (y:real)) =
        (real_le:real->real->bool) (a:real) (b:real) [7]
      from REAL_ARITH_TAC;
    (real_le:real->real->bool)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    (x:real))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    (y:real)) =
    (real_le:real->real->bool) (a:real) (b:real) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),5,4,3,7;
    (real_le:real->real->bool) (x:real) (y:real) =
    (real_le:real->real->bool)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    (x:real))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    (y:real)) /\
    (real_le:real->real->bool)
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    (x:real))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num))
    (y:real)) =
    (real_le:real->real->bool) (a:real) (b:real) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,4,3,6,8;
    ?(y':bool).
        (real_le:real->real->bool) (x:real) (y:real) = (y':bool) /\
        (y':bool) = (real_le:real->real->bool) (a:real) (b:real) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "&2 pow n * x <= &2 pow n * y")),5,4,3,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),5,4,3,10;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let REALCALC_GT = Miz3_inline.prove
 (`abs(a - &2 pow n * x) < &1 /\ abs(b - &2 pow n * y) < &1
   ==> &2 <= abs(a - b) ==> (x > y <=> a > b)`,
  ("@binding:Library/calc_real.ml:2233:4:REALCALC_GT:0", {miz|parameter n be num;
parameter x y a b be real;
abs (a - &2 pow n * x) < &1 /\ abs (b - &2 pow n * y) < &1
==> &2 <= abs (a - b)
==> (x > y <=> a > b) by (ONCE_REWRITE_TAC [CONJ_SYM; REAL_ABS_SUB] THEN REWRITE_TAC [real_gt; REALCALC_LT]);
|miz}));;

let REALCALC_GE = Miz3_inline.prove
 (`abs(a - &2 pow n * x) < &1 /\ abs(b - &2 pow n * y) < &1
   ==> &2 <= abs(a - b) ==> (x >= y <=> a >= b)`,
  ("@binding:Library/calc_real.ml:2239:4:REALCALC_GE:0", {miz|parameter n be num;
parameter x y a b be real;
abs (a - &2 pow n * x) < &1 /\ abs (b - &2 pow n * y) < &1
==> &2 <= abs (a - b)
==> (x >= y <=> a >= b) by (ONCE_REWRITE_TAC [CONJ_SYM; REAL_ABS_SUB] THEN REWRITE_TAC [real_ge; REALCALC_LE]);
|miz}));;

let REALCALC_EQ = Miz3_inline.prove
 (`abs(a - &2 pow n * x) < &1 /\ abs(b - &2 pow n * y) < &1
   ==> &2 <= abs(a - b) ==> ((x = y) <=> F)`,
  ("@binding:Library/calc_real.ml:2245:4:REALCALC_EQ:0", {miz|parameter n be num;
parameter a b x y be real;
abs (a - &2 pow n * x) < &1 /\ abs (b - &2 pow n * y) < &1
==> &2 <= abs (a - b)
==> (x = y <=> false)
proof
  cases;
  suppose x = y [case_hyp];
  qed by (ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC), case_hyp;
  suppose ~(x = y) [case_hyp2];
  qed by ASM_REWRITE_TAC [], case_hyp2;
end;
|miz}));;

let realcalc_rel_conv =
  let pops =
   [`(<)`,(</); `(<=)`,(<=/);
    `(>)`,(>/); `(>=)`,(>=/);
    `(=):real->real->bool`,(=/)] in
  let rec find_n rfn1 rfn2 n =
    if n >/ num 1000 then
       failwith "realcalc_rel_conv: too close to discriminate" else
    if abs_num(raw_eval rfn1 n -/ raw_eval rfn2 n) >=/ num 4 then n
    else find_n rfn1 rfn2 (n +/ num 1) in
  fun tm ->
    let lop,r = dest_comb tm in
    let op,l = dest_comb lop in
    let pop =
      try assoc op pops
      with Failure _ -> failwith "realcalc_rel_conv: unknown operator" in
    let rfn1,tfn1 = REALCALC_CONV l
    and rfn2,tfn2 = REALCALC_CONV r in
    let n = find_n rfn1 rfn2 (num 1) in
    pop (raw_eval rfn1 n) (raw_eval rfn2 n);;

let REALCALC_REL_CONV =
  let pths =
   [`(<)`,REALCALC_LT; `(<=)`,REALCALC_LE;
    `(>)`,REALCALC_GT; `(>=)`,REALCALC_GE;
    `(=):real->real->bool`,REALCALC_EQ] in
  let rec find_n rfn1 rfn2 n =
    if n >/ num 1000 then
       failwith "realcalc_rel_conv: too close to discriminate" else
    if abs_num(raw_eval rfn1 n -/ raw_eval rfn2 n) >=/ num 4 then n
    else find_n rfn1 rfn2 (n +/ num 1) in
  fun tm ->
    let lop,r = dest_comb tm in
    let op,l = dest_comb lop in
    let pth = try assoc op pths
    with Failure _ -> failwith "realcalc_rel_conv: unknown operator" in
    let rfn1,tfn1 = REALCALC_CONV l
    and rfn2,tfn2 = REALCALC_CONV r in
    let n = find_n rfn1 rfn2 (num 1) in
    let th1 = thm_eval tfn1 n
    and th2 = thm_eval tfn2 n in
    let th3 = MATCH_MP pth (CONJ th1 th2) in
    let th4 = MP th3 (EQT_ELIM(REAL_INT_REDUCE_CONV(lhand(concl th3)))) in
    CONV_RULE(RAND_CONV REAL_RAT_REDUCE_CONV) th4;;

(* ========================================================================= *)
(* Sum of reciprocals of triangular numbers.                                 *)
(* ========================================================================= *)

needs "Multivariate/misc.ml";;  (*** Just for REAL_ARCH_INV! ***)

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Definition of triangular numbers.                                         *)
(* ------------------------------------------------------------------------- *)

let triangle = new_definition
 `triangle n = (n * (n + 1)) DIV 2`;;

(* ------------------------------------------------------------------------- *)
(* Mapping them into the reals: division is exact.                           *)
(* ------------------------------------------------------------------------- *)

let REAL_TRIANGLE = Miz3_inline.prove
 (`&(triangle n) = (&n * (&n + &1)) / &2`,
  ("@binding:100/triangular.ml:20:4:REAL_TRIANGLE:0", {miz|parameter n be num;
&(triangle n) = (&n * (&n + &1)) / &2
proof
  EVEN (n * (n + 1)) [first] by (REWRITE_TAC [EVEN_MULT; EVEN_ADD; ARITH] THEN CONV_TAC TAUT);
  EVEN (n * (n + 1)) ==> 2 * (n * (n + 1)) DIV 2 = n * (n + 1) [second]
  proof
    (exists m. n * (n + 1) = 2 * m)
    ==> 2 * (n * (n + 1)) DIV 2 = n * (n + 1) [sufficient3]
    proof
      assume exists m. n * (n + 1) = 2 * m [given];
      consider m such that n * (n + 1) = 2 * m [given_fact] by MESON_TAC, given;
      ~(2 = 0) [sufficient6] by REWRITE_TAC [ARITH];
      (2 * m) DIV 2 = m [sufficient5] by MATCH_MP_TAC DIV_MULT, sufficient6;
      2 * (2 * m) DIV 2 = 2 * m [sufficient4] by AP_TERM_TAC, sufficient5;
    qed by ASM_REWRITE_TAC [], given_fact, sufficient4;
  qed by REWRITE_TAC [EVEN_EXISTS], sufficient3;
  2 * (n * (n + 1)) DIV 2 = n * (n + 1) [sufficient2] by SUBGOAL_THEN `EVEN(n * (n + 1))` MP_TAC, first, second;
  &2 * &(triangle n) = &n * (&n + &1) [sufficient] by REWRITE_TAC [triangle; REAL_OF_NUM_MUL; REAL_OF_NUM_ADD; REAL_OF_NUM_EQ], sufficient2;
qed by MATCH_MP_TAC (REAL_ARITH `&2 * x = y ==> x = y / &2`), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Sum of a finite number of terms.                                          *)
(* ------------------------------------------------------------------------- *)

let TRIANGLE_FINITE_SUM = Miz3_inline.prove
 (`!n. sum(1..n) (\k. &1 / &(triangle k)) = &2 - &2 / (&n + &1)`,
  ("@binding:100/triangular.ml:33:4:TRIANGLE_FINITE_SUM:0", {miz|forall n. sum (1..n) (\k. &1 / &(triangle k)) = &2 - &2 / (&n + &1)
proof
  sum (1..0) (\k. &1 / &(triangle k)) = &2 - &2 / (&0 + &1) [base] by (ASM_REWRITE_TAC
    [SUM_CLAUSES_NUMSEG; ARITH_EQ; ARITH_RULE `1 <= SUC n`] THEN CONV_TAC REAL_RAT_REDUCE_CONV);
  now [step]
    let n be num;
    assume sum (1..n) (\k. &1 / &(triangle k)) = &2 - &2 / (&n + &1) [hyp];
    thus sum (1..SUC n) (\k. &1 / &(triangle k)) = &2 - &2 / (&(SUC n) + &1)
    proof
      &2 - &2 / (&n + &1) + &1 / &(triangle (SUC n)) =
      &2 - &2 / (&(SUC n) + &1) [sufficient] by (REWRITE_TAC [REAL_TRIANGLE; GSYM REAL_OF_NUM_SUC] THEN CONV_TAC REAL_FIELD), hyp;
    qed by ASM_REWRITE_TAC
      [SUM_CLAUSES_NUMSEG; ARITH_EQ; ARITH_RULE `1 <= SUC n`], hyp, sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence limit.                                                              *)
(* ------------------------------------------------------------------------- *)

let TRIANGLE_CONVERGES = Miz3_inline.prove
 (`!e. &0 < e
       ==> ?N. !n. n >= N
                   ==> abs(sum(1..n) (\k. &1 / &(triangle k)) - &2) < e`,
  ("@binding:100/triangular.ml:44:4:TRIANGLE_CONVERGES:0", {miz|!(e:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
    ==> (?(N:num).
             !(n:num).
                 (n:num) >= (N:num)
                 ==> (real_lt:real->real->bool)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real)
                      ((sum:(num->bool)->(num->real)->real)
                       (1..(n:num))
                      (\(k:num).
                           (real_div:real->real->real)
                           ((real_of_num:num->real)1)
                           ((real_of_num:num->real)((triangle:num->num)
                                                   (k:num)))))
                     ((real_of_num:num->real)2)))
                     (e:real)) [1]
proof
  let e be real;
  !(N:num).
      (real_lt:real->real->bool)
      ((real_inv:real->real) ((real_of_num:num->real)(N:num)))
      (e:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_inv:real->real) ((real_of_num:num->real)(N:num)))
      ==> ~((N:num) = 0)
      ==> (?(N:num).
               !(n:num).
                   (n:num) >= (N:num)
                   ==> (real_lt:real->real->bool)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real)
                        ((sum:(num->bool)->(num->real)->real)
                         (1..(n:num))
                        (\(k:num).
                             (real_div:real->real->real)
                             ((real_of_num:num->real)1)
                             ((real_of_num:num->real)((triangle:num->num)
                                                     (k:num)))))
                       ((real_of_num:num->real)2)))
                       (e:real)) [2]
  proof
    let N be num;
    assume (real_lt:real->real->bool)
           ((real_inv:real->real) ((real_of_num:num->real)(N:num)))
           (e:real) [3];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((real_inv:real->real) ((real_of_num:num->real)(N:num))) [4];
    assume ~((N:num) = 0) [5];
    !(n:num).
    2 * (N:num) + 1 <= (n:num)
    ==> (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
    ((sum:(num->bool)->(num->real)->real) (1..(n:num))
    (\(k:num).
        (real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)((triangle:num->num) (k:num)))))
    ((real_of_num:num->real)2)))
    (e:real) [6]
    proof
      let n be num;
      assume 2 * (N:num) + 1 <= (n:num) [7];
      2 * (N:num) + 1 <= (n:num) /\
      (real_lt:real->real->bool)
      ((real_inv:real->real) ((real_of_num:num->real)(N:num)))
      (e:real) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_inv:real->real) ((real_of_num:num->real)(N:num))) /\
      ~((N:num) = 0)
      ==> 0 < (N:num) /\ (N:num) * 2 <= (n:num) + 1 [8] from ARITH_TAC;
      0 < (N:num) /\ (N:num) * 2 <= (n:num) + 1 [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),5,4,3,7,8;
      0 < (N:num) /\
      (real_le:real->real->bool)
      ((real_mul:real->real->real) ((real_of_num:num->real)(N:num))
      ((real_of_num:num->real)2))
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)1)) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_MUL; REAL_OF_NUM_LE]),5,4,3,7,9;
      0 < (N:num) /\
      (real_le:real->real->bool)
      ((real_mul:real->real->real) ((real_of_num:num->real)(N:num))
      ((real_of_num:num->real)2))
      ((real_abs:real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)1))) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "abs(&n + &1) = &n + &1")]),5,4,3,7,10;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_of_num:num->real)(N:num)) /\
      (real_le:real->real->bool) ((real_of_num:num->real)(N:num))
      ((real_div:real->real->real)
       ((real_abs:real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_of_num:num->real)1)))
      ((real_of_num:num->real)2)) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; ARITH]),5,4,3,7,11;
      (real_le:real->real->bool)
      ((real_inv:real->real)
      ((real_div:real->real->real)
       ((real_abs:real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_of_num:num->real)1)))
      ((real_of_num:num->real)2)))
      ((real_inv:real->real) ((real_of_num:num->real)(N:num))) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),5,4,3,7,12;
      (real_le:real->real->bool)
      ((real_div:real->real->real) ((real_of_num:num->real)2)
      ((real_abs:real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)1))))
      ((real_inv:real->real) ((real_of_num:num->real)(N:num))) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM REAL_INV_DIV]),5,4,3,7,13;
      (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)2)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)1))))
      ((real_inv:real->real) ((real_of_num:num->real)(N:num))) /\
      (real_lt:real->real->bool)
      ((real_inv:real->real) ((real_of_num:num->real)(N:num)))
      (e:real) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_ABS_DIV; REAL_ABS_NUM]),5,4,3,7,14;
      ?(y:real).
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_div:real->real->real) ((real_of_num:num->real)2)
          ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_of_num:num->real)1))))
          (y:real) /\
          (real_lt:real->real->bool) (y:real) (e:real) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "inv(&N)")),5,4,3,7,15;
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_div:real->real->real) ((real_of_num:num->real)2)
      ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)1))))
      (e:real) [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LET_TRANS),5,4,3,7,16;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [TRIANGLE_FINITE_SUM; REAL_ARITH (parse_term "abs(x - y - x) = abs y")]),5,4,3,7,17;
    !(n:num).
    (n:num) >= 2 * (N:num) + 1
    ==> (real_lt:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real)
    ((sum:(num->bool)->(num->real)->real) (1..(n:num))
    (\(k:num).
        (real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)((triangle:num->num) (k:num)))))
    ((real_of_num:num->real)2)))
    (e:real) [18]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GE]),5,4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "2 * N + 1")),5,4,3,18;
  (?(n:num).
       ~((n:num) = 0) /\
       (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_inv:real->real) ((real_of_num:num->real)(n:num))) /\
       (real_lt:real->real->bool)
       ((real_inv:real->real) ((real_of_num:num->real)(n:num)))
       (e:real))
  ==> (?(N:num).
           !(n:num).
               (n:num) >= (N:num)
               ==> (real_lt:real->real->bool)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real)
                    ((sum:(num->bool)->(num->real)->real) (1..(n:num))
                    (\(k:num).
                         (real_div:real->real->real)
                         ((real_of_num:num->real)1)
                         ((real_of_num:num->real)((triangle:num->num)
                                                 (k:num)))))
                   ((real_of_num:num->real)2)))
                   (e:real)) [19]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "N:num") STRIP_ASSUME_TAC)),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [REAL_ARCH_INV]),19;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* In terms of limits.                                                       *)
(* ------------------------------------------------------------------------- *)

needs "Library/analysis.ml";;

override_interface ("-->",`(tends_num_real)`);;

let TRIANGLE_CONVERGES' = Miz3_inline.prove
 (`(\n. sum(1..n) (\k. &1 / &(triangle k))) --> &2`,
  ("@binding:100/triangular.ml:68:4:TRIANGLE_CONVERGES':0", {miz|(\n. sum (1..n) (\k. &1 / &(triangle k))) --> &2 by REWRITE_TAC [SEQ; TRIANGLE_CONVERGES];
|miz}));;
